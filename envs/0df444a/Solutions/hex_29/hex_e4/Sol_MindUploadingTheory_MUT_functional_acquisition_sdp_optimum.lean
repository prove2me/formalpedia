-- Prove2me | solution 1 for MindUploadingTheory.MUT_functional_acquisition_sdp_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T14:09:10.049305+00:00
-- url     : https://prove2.me/submissions/cf6c94f7-3d13-428a-b8c6-271b7f69ca25

import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_c9.hex_f1.Def_MUT_FunctionalAcquisition
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Fintype.BigOperators

open MindUploadingTheory
open scoped BigOperators Matrix ComplexOrder MatrixOrder
set_option maxHeartbeats 500000

private def p2mGram {I R κ : Type} [Fintype κ]
    (K : κ → Matrix (R × I) I ℂ) (r : R) :
    Matrix (I × I) (I × I) ℂ :=
  let V : Matrix (I × I) κ ℂ := fun ia k => K k (r,ia.2) ia.1
  V * Vᴴ

private theorem p2mGram_entry {I R κ : Type} [Fintype κ]
    (K : κ → Matrix (R × I) I ℂ) (r : R) (i a j b : I) :
    p2mGram K r (i,a) (j,b) = ∑ k, K k (r,a) i * star (K k (r,b) j) := by
  rfl

private theorem p2mGram_trace {I R κ : Type} [Fintype R] [Fintype I] [Fintype κ]
    (K : κ → Matrix (R × I) I ℂ) (i j : I) :
    (∑ r, WildeQIT.partialTraceRight (p2mGram K r)) j i =
      (∑ k, (K k)ᴴ * K k) i j := by
  classical
  simp only [Matrix.sum_apply, WildeQIT.partialTraceRight, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  change (∑ r : R, ∑ a : I, p2mGram K r (j,a) (i,a)) = _
  simp_rw [p2mGram_entry]
  rw [Finset.sum_comm]
  calc
    _ = ∑ a : I, ∑ k : κ, ∑ r : R, K k (r,a) j * star (K k (r,a) i) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      simp only [mul_comm]

private theorem p2mGram_action {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (N : WildeQIT.QChannel I (R × I)) (r : R) (X : Matrix I I ℂ) :
    MUT_recordBranch N r X = MUT_choiAction (p2mGram N.K r) X := by
  classical
  ext a b
  change (∑ k, N.K k * X * (N.K k)ᴴ) (r,a) (r,b) =
    ∑ i, ∑ j, X i j * p2mGram N.K r (i,a) (j,b)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    p2mGram_entry, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : I, ∑ i : I, ∑ k : N.ι,
        (N.K k (r,a) i * X i j) * star (N.K k (r,b) j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      congr 1
      ext i
      congr 1
      ext j
      apply Finset.sum_congr rfl
      intro k _
      ac_rfl

private theorem p2mChoi_unit {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix (I × I) (I × I) ℂ) (i j a b : I) :
    MUT_choiAction A (Matrix.single i j 1) a b = A (i,a) (j,b) := by
  change (∑ x, ∑ y, Matrix.single i j (1 : ℂ) x y * A (x,a) (y,b)) = _
  simp only [Matrix.single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro x _ hn
    simp [Ne.symm hn]
  · simp

private theorem p2m_repr {I R : Type}
    [Fintype I] [Fintype R] [DecidableEq I] [Nonempty I] [Nonempty R]
    (J : R → Matrix (I × I) (I × I) ℂ) :
    MUT_choiInstrument J ↔
      ∃ N : WildeQIT.QChannel I (R × I), ∀ r X,
        MUT_recordBranch N r X = MUT_choiAction (J r) X := by
  classical
  constructor
  · rintro ⟨hPSD, hTrace⟩
    have hfactor (r : R) : ∃ V : Matrix (I × I) (I × I) ℂ, V * Vᴴ = J r := by
      obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hPSD r).nonneg
      exact ⟨Bᴴ, by simpa only [Matrix.conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose] using hB.symm⟩
    choose V hV using hfactor
    let κ := R × (I × I)
    let K (rk : κ) : Matrix (R × I) I ℂ :=
      fun ra i => if rk.1 = ra.1 then V rk.1 (i,ra.2) rk.2 else 0
    have hG (r : R) : p2mGram K r = J r := by
      ext ⟨i,a⟩ ⟨j,b⟩
      rw [p2mGram_entry, Fintype.sum_prod_type, ← hV r, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      calc
        _ = ∑ s : R, if s = r then
            ∑ k : I × I, V r (i,a) k * star (V r (j,b) k) else 0 := by
          apply Finset.sum_congr rfl
          intro s _
          by_cases h : s = r <;> simp [h, K]
        _ = _ := by simp
    let N : WildeQIT.QChannel I (R × I) :=
      { ι := κ
        K := K
        complete := by
          ext i j
          rw [← p2mGram_trace]
          simp_rw [hG]
          rw [hTrace]
          simp [Matrix.one_apply, eq_comm] }
    exact ⟨N, fun r X => (p2mGram_action N r X).trans (congrArg (fun A => MUT_choiAction A X) (hG r))⟩
  · rintro ⟨N, hN⟩
    have hG (r : R) : p2mGram N.K r = J r := by
      ext ⟨i,a⟩ ⟨j,b⟩
      have h := (p2mGram_action N r (Matrix.single i j 1)).symm.trans (hN r _)
      have he := congrArg (fun A : Matrix I I ℂ => A a b) h
      simpa only [p2mChoi_unit] using he
    constructor
    · intro r
      rw [← hG]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    · ext i j
      simp_rw [← hG]
      rw [p2mGram_trace, N.complete]
      simp [Matrix.one_apply, eq_comm]

private theorem p2m_branch_trace_nonneg {I R : Type} [Fintype I] [Fintype R]
    [DecidableEq I] (N : WildeQIT.QChannel I (R × I)) (r : R) (X : Matrix I I ℂ)
    (hX : X.PosSemidef) : 0 ≤ (Matrix.trace (MUT_recordBranch N r X)).re := by
  classical
  let B (k : N.ι) : Matrix I I ℂ := fun a i => N.K k (r,a) i
  have hB : MUT_recordBranch N r X = ∑ k, B k * X * (B k)ᴴ := by
    ext a b
    change (∑ k, N.K k * X * (N.K k)ᴴ) (r,a) (r,b) = _
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] <;> rfl
  rw [hB, Matrix.trace_sum]
  change 0 ≤ Complex.reAddGroupHom (∑ k, Matrix.trace (B k * X * (B k)ᴴ))
  rw [map_sum]
  exact Finset.sum_nonneg (fun k _ => ((Complex.nonneg_iff.mp
    (hX.mul_mul_conjTranspose_same (B k)).trace_nonneg).1))


private theorem p2m_gram_instrument {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (N : WildeQIT.QChannel I (R × I)) : MUT_choiInstrument (p2mGram N.K) := by
  constructor
  · intro r
    exact Matrix.posSemidef_self_mul_conjTranspose _
  · ext i j
    rw [p2mGram_trace, N.complete]
    simp [Matrix.one_apply, eq_comm]

private theorem p2m_pt_add_smul {I : Type} [Fintype I]
    (A B : Matrix (I × I) (I × I) ℂ) (a b : ℝ) :
    WildeQIT.partialTraceRight (a • A + b • B) =
       a • WildeQIT.partialTraceRight A + b • WildeQIT.partialTraceRight B := by
  ext i j
  change (∑ k : I, (a • A + b • B) (i,k) (j,k)) =
     (a • WildeQIT.partialTraceRight A + b • WildeQIT.partialTraceRight B) i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
  rfl

private theorem p2m_action_mix {I : Type} [Fintype I]
    (A B : Matrix (I × I) (I × I) ℂ) (X : Matrix I I ℂ) (a b : ℝ) :
    MUT_choiAction (a • A + b • B) X =
      a • MUT_choiAction A X + b • MUT_choiAction B X := by
  ext i j
  change (∑ k, ∑ l, X k l * (a • A + b • B) (k,i) (l,j)) =
     (a • MUT_choiAction A X + b • MUT_choiAction B X) i j
  simp only [Matrix.add_apply, Matrix.smul_apply, mul_add, mul_smul_comm,
    Finset.sum_add_distrib, ← Finset.smul_sum]
  rfl

private theorem p2m_identity_record {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
    [Nonempty R] :
    ∃ N : WildeQIT.QChannel I (R × I), ∀ X, MUT_recordOutput N X = X := by
  classical
  let r₀ : R := Classical.choice inferInstance
  let K : Matrix (R × I) I ℂ := fun ri j => if ri.1 = r₀ then (1 : Matrix I I ℂ) ri.2 j else 0
  have hc : Kᴴ * K = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply]
    have h (r : R) : (∑ a : I, star (K (r,a) i) * K (r,a) j) =
        if r = r₀ then ((1 : Matrix I I ℂ)ᴴ * (1 : Matrix I I ℂ)) i j else 0 := by
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      by_cases hr : r = r₀ <;> simp [K, hr]
    simp_rw [h]
    simp
  let N : WildeQIT.QChannel I (R × I) :=
    { ι := Unit
      K := fun _ => K
      complete := by simpa using hc }
  refine ⟨N, fun X => ?_⟩
  have h (r : R) : MUT_recordBranch N r X = if r = r₀ then X else 0 := by
    ext i j
    change (∑ _ : Unit, K * X * Kᴴ) (r,i) (r,j) = _
    rw [Fintype.sum_unique]
    have he : (K * X * Kᴴ) (r,i) (r,j) =
        if r = r₀ then ((1 : Matrix I I ℂ) * X * (1 : Matrix I I ℂ)ᴴ) i j else 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      by_cases hr : r = r₀ <;> simp [K, hr]
    rw [he]
    by_cases hr : r = r₀ <;> simp [hr]
  unfold MUT_recordOutput
  simp_rw [h]
  simp


private theorem p2m_all_closed {A B : Type} [TopologicalSpace A] {p : B → A → Prop}
    (h : ∀ b, IsClosed {a | p b a}) : IsClosed {a | ∀ b, p b a} := by
  convert isClosed_iInter h using 1
  ext a
  simp

private theorem p2m_psd_closed {I : Type} [Fintype I] :
    IsClosed {A : Matrix I I ℂ | A.PosSemidef} := by
  classical
  have herm : IsClosed {A : Matrix I I ℂ | A.IsHermitian} :=
    isClosed_eq (by fun_prop) continuous_id
  have qform (x : I → ℂ) : Continuous (fun A : Matrix I I ℂ => star x ⬝ᵥ (A *ᵥ x)) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  have qclosed (x : I → ℂ) : IsClosed {A : Matrix I I ℂ | 0 ≤ star x ⬝ᵥ (A *ᵥ x)} := by
    simpa only [Complex.nonneg_iff, Set.ofPred_and, Function.comp_apply] using
      (isClosed_le continuous_const (Complex.continuous_re.comp (qform x))).inter
        (isClosed_eq continuous_const (Complex.continuous_im.comp (qform x)))
  simpa only [Matrix.posSemidef_iff_dotProduct_mulVec, Set.ofPred_and] using
    herm.inter (p2m_all_closed qclosed)

private theorem p2m_instrument_entry {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (J : R → Matrix (I × I) (I × I) ℂ) (h : MUT_choiInstrument J) (r : R) (i j : I × I) :
    ‖J r i j‖ ≤ 1 := by
  classical
  have diagBound (p : I × I) : (J r p p).re ≤ 1 := by
    have hh := congrArg (fun A : Matrix I I ℂ => Complex.reAddGroupHom (A p.1 p.1)) h.2
    simp only [Matrix.sum_apply, WildeQIT.partialTraceRight, Matrix.of_apply,
      map_sum, Matrix.one_apply_eq] at hh
    change (∑ q : R, ∑ a : I, (J q (p.1,a) (p.1,a)).re) = 1 at hh
    calc
      _ ≤ ∑ a : I, (J r (p.1,a) (p.1,a)).re :=
        Finset.single_le_sum (fun a _ => (Complex.nonneg_iff.mp ((h.1 r).diag_nonneg (i := (p.1,a)))).1)
          (Finset.mem_univ p.2)
      _ ≤ ∑ q : R, ∑ a : I, (J q (p.1,a) (p.1,a)).re :=
        Finset.single_le_sum (fun q _ => Finset.sum_nonneg fun a _ =>
          (Complex.nonneg_iff.mp ((h.1 q).diag_nonneg (i := (p.1,a)))).1) (Finset.mem_univ r)
      _ = 1 := hh
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h.1 r).nonneg
  let V := Bᴴ
  have hv : J r = V * Vᴴ := by
    simpa only [V, Matrix.conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose] using hB
  have hdiag (p : I × I) : (J r p p).re = ∑ k, Complex.normSq (V p k) := by
    rw [hv, Matrix.mul_apply]
    change Complex.reAddGroupHom (∑ k, _) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.conjTranspose_apply, mul_comm]
    change (star (V p k) * V p k).re = _
    exact congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := V p k)).symm
  calc
    ‖J r i j‖ = ‖∑ k, V i k * star (V j k)‖ := by
      rw [hv, Matrix.mul_apply]
      rfl
    _ ≤ ∑ k, ‖V i k * star (V j k)‖ := norm_sum_le _ _
    _ ≤ ∑ k, (Complex.normSq (V i k) + Complex.normSq (V j k)) / 2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul, norm_star, ← Complex.sq_norm, ← Complex.sq_norm]
      nlinarith only [sq_nonneg (‖V i k‖ - ‖V j k‖)]
    _ = ((J r i i).re + (J r j j).re) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, hdiag, hdiag]
    _ ≤ 1 := by linarith only [diagBound i, diagBound j]

private theorem p2m_feasible_compact {I S R Q : Type}
    [Fintype I] [Fintype R] [DecidableEq I] (rho : S → Matrix I I ℂ)
    (M : Q → Matrix I I ℂ) (d : ℝ) :
    IsCompact {J : R → Matrix (I × I) (I × I) ℂ | MUT_choiFeasible rho M d J} := by
  let Ω := R → Matrix (I × I) (I × I) ℂ
  have ps : IsClosed {J : Ω | ∀ r, (J r).PosSemidef} :=
    p2m_all_closed fun r => by
      change IsClosed ((fun J : Ω => J r) ⁻¹' {A : Matrix (I × I) (I × I) ℂ | A.PosSemidef})
      exact IsClosed.preimage (continuous_apply r) (p2m_psd_closed (I := I × I))
  have ht : IsClosed {J : Ω | (∑ r, WildeQIT.partialTraceRight (J r)) = 1} := by
    apply isClosed_eq _ continuous_const
    unfold WildeQIT.partialTraceRight
    fun_prop
  have ha : IsClosed {J : Ω | ∀ s q,
    |MUT_expectation (M q) ((∑ r, MUT_choiAction (J r) (rho s)) - rho s)| ≤ d} := by
    apply p2m_all_closed
    intro s
    apply p2m_all_closed
    intro q
    apply isClosed_le _ continuous_const
    unfold MUT_expectation MUT_choiAction Matrix.trace
    fun_prop
  have hclosed : IsClosed {J : Ω | MUT_choiFeasible rho M d J} := by
    simpa only [MUT_choiFeasible, MUT_choiInstrument, Set.ofPred_and] using (ps.inter ht).inter ha
  have hbox : IsCompact {J : Ω | ∀ r i j, J r i j ∈ Metric.closedBall 0 1} := by
    exact isCompact_pi_infinite (fun _ => isCompact_pi_infinite
      (fun _ => isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)))
  exact hbox.of_isClosed_subset hclosed (fun J hJ r i j => by
    simpa [Metric.mem_closedBall, dist_zero_right] using p2m_instrument_entry J hJ.1 r i j)

theorem solution {I S R Q : Type}
    [Fintype I] [Fintype S] [Fintype R] [Fintype Q]
    [DecidableEq I] [Nonempty I] [Nonempty S] [Nonempty R] [Nonempty Q]
    (p : S → ℝ) (_hp : ∀ s, 0 ≤ p s) (_hn : ∑ s, p s = 1)
    (rho : S → Matrix I I ℂ) (_hrho : ∀ s, WildeQIT.IsDensityOperator (rho s))
    (loss : S → R → ℝ) (_hloss : ∀ s r, 0 ≤ loss s r)
    (M : Q → Matrix I I ℂ)
    (_hM : ∀ q, (M q).PosSemidef ∧ ((1 : Matrix I I ℂ) - M q).PosSemidef)
    (delta : ℝ) (hdelta : 0 ≤ delta) :
    ∃ J : R → Matrix (I × I) (I × I) ℂ,
      MUT_choiFeasible rho M delta J ∧
      MUT_acquisitionValue p rho loss M delta = MUT_choiRisk p rho loss J ∧
      (∀ J', MUT_choiFeasible rho M delta J' →
        MUT_choiRisk p rho loss J ≤ MUT_choiRisk p rho loss J') ∧
      (∃ N : WildeQIT.QChannel I (R × I),
        MUT_recordAdmissible rho M delta N ∧
        MUT_recordRisk p rho loss N = MUT_acquisitionValue p rho loss M delta) := by
  classical
  let F := {J : R → Matrix (I × I) (I × I) ℂ | MUT_choiFeasible rho M delta J}
  have corr (N : WildeQIT.QChannel I (R × I)) (K : R → Matrix (I × I) (I × I) ℂ)
      (hK : MUT_choiInstrument K) (he : ∀ r X, MUT_recordBranch N r X = MUT_choiAction (K r) X) :
      (MUT_recordAdmissible rho M delta N ↔ K ∈ F) ∧
      MUT_recordRisk p rho loss N = MUT_choiRisk p rho loss K := by
    constructor
    · unfold MUT_recordAdmissible MUT_recordOutput
      change _ ↔ MUT_choiFeasible rho M delta K
      simp only [MUT_choiFeasible, hK, true_and, he]
    · unfold MUT_recordRisk MUT_choiRisk
      simp only [he]
  have hne : F.Nonempty := by
    obtain ⟨N, hN⟩ := p2m_identity_record (I := I) (R := R)
    refine ⟨p2mGram N.K, ((corr N _ (p2m_gram_instrument N) (p2mGram_action N)).1).mp ?_⟩
    intro s q
    simpa [hN, MUT_expectation] using hdelta
  have hcont : Continuous (MUT_choiRisk p rho loss) := by
    unfold MUT_choiRisk MUT_choiAction Matrix.trace
    fun_prop
  obtain ⟨J, hJ, hmin⟩ := (p2m_feasible_compact rho M delta).exists_isMinOn hne hcont.continuousOn
  obtain ⟨N, hN⟩ := (p2m_repr J).mp hJ.1
  have hc := corr N J hJ.1 hN
  have hadm := hc.1.mpr hJ
  let V := {z : ℝ | ∃ C : WildeQIT.QChannel I (R × I),
      MUT_recordAdmissible rho M delta C ∧ z = MUT_recordRisk p rho loss C}
  have hmem : MUT_choiRisk p rho loss J ∈ V := ⟨N, hadm, hc.2.symm⟩
  have hlow : ∀ z ∈ V, MUT_choiRisk p rho loss J ≤ z := by
    rintro z ⟨C, hC, rfl⟩
    have hr := corr C _ (p2m_gram_instrument C) (p2mGram_action C)
    rw [hr.2]
    exact hmin (hr.1.mp hC)
  have hv : MUT_acquisitionValue p rho loss M delta = MUT_choiRisk p rho loss J :=
    le_antisymm (csInf_le ⟨_, hlow⟩ hmem) (le_csInf ⟨_, hmem⟩ hlow)
  exact ⟨J, hJ, hv, fun _ h => hmin h, N, hadm, hc.2.trans hv.symm⟩
