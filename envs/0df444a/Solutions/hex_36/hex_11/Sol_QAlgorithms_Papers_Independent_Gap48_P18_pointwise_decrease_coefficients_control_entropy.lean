-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P18.pointwise_decrease_coefficients_control_entropy
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T02:40:16.505583+00:00
-- url     : https://prove2.me/submissions/e8267b55-6c8d-49a4-b053-43a8cac117bb

import Definitions.hex_7a.hex_57.Def_QAlgorithms_Papers_Independent_Gap48_P18
import Theorems.hex_b1.hex_e8.Thm_QAlgorithms_Papers_Independent_Claimed50_P18_finiteEntropy_tendsto
import Theorems.hex_8a.hex_39.Thm_QAlgorithms_Papers_Independent_Claimed50_P18_finiteEntropy_mono_of_posSemidef
import Theorems.hex_7c.hex_9e.Thm_QAlgorithms_Papers_Independent_Claimed50_P18_finiteEntropy_mul_conjTranspose_eq_transpose

import Theorems.hex_61.hex_5e.Thm_QAlgorithms_Papers_Independent_Gap48_P18_invariant_information_radius
import Theorems.hex_a2.hex_d8.Thm_QAlgorithms_Papers_Independent_Gap48_P18_increasing_union_relatively_compact

/-!
# Pointwise decrease coefficients and entropy

The finite-dimensional estimates adapt the compression lemmas from the proof of
`entropy_continuous_closed_hull`. The regularized finite relative entropy below follows
the proof of `extendedRelativeEntropy_monotone_of_finite_ssa`.
-/
set_option maxHeartbeats 300000
set_option maxRecDepth 600

section FiniteRelativeEntropy

set_option autoImplicit false

noncomputable section

open Filter
open scoped BigOperators ENNReal ComplexOrder Topology Matrix

namespace DecreaseFiniteLsc

open QAlgorithms.Papers.Independent.Frontier18.P07 (finiteRelativeEntropy)

variable {F : Type} [Fintype F] [DecidableEq F]

/-- Coefficients of `A` in the eigenbasis of `B`. -/
def W (A B : Matrix F F ℂ) (hB : B.IsHermitian) : Matrix F F ℂ :=
  star (hB.eigenvectorUnitary : Matrix F F ℂ) * A * (hB.eigenvectorUnitary : Matrix F F ℂ)

lemma tr_mul_cfc (A B : Matrix F F ℂ) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    (A * cfc f B).trace = ∑ k, W A B hB k k * (f (hB.eigenvalues k) : ℂ) := by
  rw [hB.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [show A * ((hB.eigenvectorUnitary : Matrix F F ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ f ∘ hB.eigenvalues) * star (hB.eigenvectorUnitary : Matrix F F ℂ))
      = (A * (hB.eigenvectorUnitary : Matrix F F ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ f ∘ hB.eigenvalues)) * star (hB.eigenvectorUnitary : Matrix F F ℂ)
      by simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, W, Function.comp_apply]
  rfl

lemma re_tr_mul_cfc (A B : Matrix F F ℂ) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    (A * cfc f B).trace.re = ∑ k, (W A B hB k k).re * f (hB.eigenvalues k) := by
  rw [tr_mul_cfc A B hB f, Complex.re_sum]
  simp [Complex.mul_re]

lemma W_diag_nonneg (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) (k : F) :
    0 ≤ W A B hB k k := by
  have h := hA.conjTranspose_mul_mul_same (hB.eigenvectorUnitary : Matrix F F ℂ)
  have := h.diag_nonneg (i := k)
  simpa [W, Matrix.star_eq_conjTranspose] using this

lemma W_re_nonneg (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) (k : F) :
    0 ≤ (W A B hB k k).re :=
  (Complex.nonneg_iff.mp (W_diag_nonneg A B hA hB k)).1

lemma W_eq_re (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) (k : F) :
    W A B hB k k = ((W A B hB k k).re : ℂ) := by
  have h := Complex.nonneg_iff.mp (W_diag_nonneg A B hA hB k)
  apply Complex.ext <;> simp [h.2]

lemma W_as_dot (A B : Matrix F F ℂ) (hB : B.IsHermitian) (k : F) :
    W A B hB k k = star (fun j => (hB.eigenvectorUnitary : Matrix F F ℂ) j k) ⬝ᵥ
      (A *ᵥ fun j => (hB.eigenvectorUnitary : Matrix F F ℂ) j k) := by
  simp only [W, Matrix.mul_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum, Matrix.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Ustar_B_U (B : Matrix F F ℂ) (hB : B.IsHermitian) :
    star (hB.eigenvectorUnitary : Matrix F F ℂ) * B * (hB.eigenvectorUnitary : Matrix F F ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
  have := hB.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at this
  simpa using this

lemma U_mul_star (B : Matrix F F ℂ) (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : Matrix F F ℂ) * star (hB.eigenvectorUnitary : Matrix F F ℂ) = 1 :=
  Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.2

lemma B_mul_U (B : Matrix F F ℂ) (hB : B.IsHermitian) :
    B * (hB.eigenvectorUnitary : Matrix F F ℂ) =
      (hB.eigenvectorUnitary : Matrix F F ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
  rw [← Ustar_B_U B hB]
  calc B * (hB.eigenvectorUnitary : Matrix F F ℂ)
      = ((hB.eigenvectorUnitary : Matrix F F ℂ) * star (hB.eigenvectorUnitary : Matrix F F ℂ)) * B *
          (hB.eigenvectorUnitary : Matrix F F ℂ) := by rw [U_mul_star, Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

lemma ker_iff (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin ↔
      ∀ k, hB.eigenvalues k = 0 → W A B hB k k = 0 := by
  set U : Matrix F F ℂ := (hB.eigenvectorUnitary : Matrix F F ℂ) with hU
  constructor
  · intro h k hk
    have hv : B *ᵥ (fun j => U j k) = 0 := by
      funext j
      have := congrFun (congrFun (B_mul_U B hB) j) k
      rw [Matrix.mul_diagonal] at this
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hU, hk] using this
    have hAv : A *ᵥ (fun j => U j k) = 0 := by
      have := h (show (fun j => U j k) ∈ LinearMap.ker B.mulVecLin by simpa using hv)
      simpa using this
    rw [W_as_dot, ← hU, hAv, dotProduct_zero]
  · intro h x hx
    have hx' : B *ᵥ x = 0 := by simpa using hx
    set w := star U *ᵥ x with hw
    have hxw : x = U *ᵥ w := by
      rw [hw, Matrix.mulVec_mulVec, hU, U_mul_star, Matrix.one_mulVec]
    have hbw : ∀ k, hB.eigenvalues k ≠ 0 → w k = 0 := by
      intro k hk
      have h0 : (star U * B * U) *ᵥ w = 0 := by
        rw [← Matrix.mulVec_mulVec, ← hxw, ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_zero]
      rw [hU, Ustar_B_U] at h0
      have := congrFun h0 k
      rw [Matrix.mulVec_diagonal] at this
      simp only [Function.comp_apply, Pi.zero_apply, mul_eq_zero] at this
      rcases this with h1 | h1
      · exact absurd (by simpa using h1) hk
      · exact h1
    have hAk : ∀ k, hB.eigenvalues k = 0 → A *ᵥ (fun j => U j k) = 0 := by
      intro k hk
      rw [← Matrix.PosSemidef.dotProduct_mulVec_zero_iff hA]
      rw [← W_as_dot]
      exact h k hk
    show A *ᵥ x = 0
    rw [hxw, Matrix.mulVec_mulVec]
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : hB.eigenvalues k = 0
    · have := congrFun (hAk k hk) i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [Matrix.mul_apply, this, zero_mul]
    · rw [hbw k hk, mul_zero]

/-- The `ε`-regularised Lindblad expression. -/
def gε (A B : Matrix F F ℂ) (ε : ℝ) : ℝ :=
  (A * cfc Real.log A).trace.re - (A * cfc (fun x => Real.log (x + ε)) B).trace.re +
    B.trace.re - A.trace.re

lemma fre_val (A B : Matrix F F ℂ) :
    (A * cfc Real.log A - A * cfc Real.log B + B - A).trace.re =
      (A * cfc Real.log A).trace.re - (A * cfc Real.log B).trace.re + B.trace.re - A.trace.re := by
  simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]

/-- Lindblad's finite relative entropy is the increasing limit of its `ε`-regularisations. -/
theorem fre_iSup (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    finiteRelativeEntropy A B = ⨆ n : ℕ, ENNReal.ofReal (gε A B (1 / ((n:ℝ) + 1))) := by
  have hH := hB.isHermitian
  have hg : ∀ ε, gε A B ε = ((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
      ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k + ε) := by
    intro ε; rw [gε, re_tr_mul_cfc A B hH]; ring
  have hc0 : ∀ k, 0 ≤ (W A B hH k k).re := fun k => W_re_nonneg A B hA hH k
  have hb0 : ∀ k, 0 ≤ hH.eigenvalues k := fun k => hB.eigenvalues_nonneg k
  have hεpos : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 1) := fun n => by positivity
  have hmono : Monotone (fun n : ℕ => ENNReal.ofReal (gε A B (1 / ((n:ℝ) + 1)))) := by
    refine monotone_nat_of_le_succ fun n => ENNReal.ofReal_le_ofReal ?_
    rw [hg, hg]
    have : ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1 / (((n+1:ℕ):ℝ) + 1)) ≤
        ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1 / ((n:ℝ) + 1)) := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hc0 k)
      have h1 : 1 / (((n+1:ℕ):ℝ) + 1) ≤ 1 / ((n:ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
      exact Real.log_le_log (by have := hεpos (n+1); linarith [hb0 k]) (by linarith)
    linarith
  have hε0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  unfold finiteRelativeEntropy
  split_ifs with hker
  · have hz := (ker_iff A B hA hH).mp hker
    have hcz : ∀ k, hH.eigenvalues k = 0 → (W A B hH k k).re = 0 := fun k hk => by simp [hz k hk]
    have hval : (A * cfc Real.log A - A * cfc Real.log B + B - A).trace.re =
        ((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
          ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k) := by
      rw [fre_val, re_tr_mul_cfc A B hH]; ring
    have hlim : Tendsto (fun n : ℕ => gε A B (1 / ((n:ℝ) + 1))) atTop
        (𝓝 (((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
          ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k))) := by
      simp_rw [hg]
      refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun k _ => ?_)
      by_cases hk : hH.eigenvalues k = 0
      · simp [hcz k hk]
      · refine Tendsto.const_mul _ ?_
        have hpos : 0 < hH.eigenvalues k := lt_of_le_of_ne (hb0 k) (Ne.symm hk)
        have h2 : Tendsto (fun n : ℕ => hH.eigenvalues k + 1 / ((n:ℝ) + 1)) atTop
            (𝓝 (hH.eigenvalues k)) := by
          simpa using (tendsto_const_nhds (x := hH.eigenvalues k)).add hε0
        exact ((Real.continuousAt_log hpos.ne').tendsto).comp h2
    rw [hval]
    exact (tendsto_nhds_unique (tendsto_atTop_iSup hmono) (ENNReal.tendsto_ofReal hlim)).symm
  · have hz : ¬ ∀ k, hH.eigenvalues k = 0 → W A B hH k k = 0 :=
      fun h => hker ((ker_iff A B hA hH).mpr h)
    push Not at hz
    obtain ⟨k0, hk0, hW⟩ := hz
    have hc0pos : 0 < (W A B hH k0 k0).re := by
      rcases (hc0 k0).lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [W_eq_re A B hA hH k0, ← h]; simp) hW
    symm
    rw [iSup_eq_top]
    intro r hr
    have hlow : ∀ n : ℕ, ((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
        (∑ k ∈ Finset.univ.erase k0, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1)) +
        (W A B hH k0 k0).re * Real.log ((n:ℝ) + 1) ≤ gε A B (1 / ((n:ℝ) + 1)) := by
      intro n
      rw [hg, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0), hk0, zero_add, one_div, Real.log_inv]
      have : ∑ k ∈ Finset.univ.erase k0, (W A B hH k k).re * Real.log (hH.eigenvalues k + ((n:ℝ) + 1)⁻¹)
          ≤ ∑ k ∈ Finset.univ.erase k0, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hc0 k)
        have h1 : ((n:ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
        have h2 : 0 < ((n:ℝ) + 1)⁻¹ := by positivity
        exact Real.log_le_log (by linarith [hb0 k]) (by linarith)
      linarith
    have htend : Tendsto (fun n : ℕ => ((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
        (∑ k ∈ Finset.univ.erase k0, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1)) +
        (W A B hH k0 k0).re * Real.log ((n:ℝ) + 1)) atTop atTop := by
      refine tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop hc0pos ?_)
      exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop r.toReal).exists
    refine ⟨n, ?_⟩
    calc r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hr.ne).symm
      _ < ENNReal.ofReal (gε A B (1 / ((n:ℝ) + 1))) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (by linarith [hlow n])

/-! ## Continuity of the regularised expression and lower semicontinuity -/

lemma spec_nonneg (M : Matrix F F ℂ) (hM : M.PosSemidef) : spectrum ℝ M ⊆ Set.Ici 0 := by
  intro x hx
  rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨k, rfl⟩ := hx
  exact hM.eigenvalues_nonneg k

open scoped Matrix.Norms.L2Operator in
lemma cfc_contOn_psd (f : ℝ → ℝ) (s : Set ℝ) (hs : IsOpen s) (hsub : Set.Ici (0:ℝ) ⊆ s)
    (hf : ContinuousOn f s) :
    ContinuousOn (fun M : Matrix F F ℂ => cfc f M) {M | M.PosSemidef} := by
  refine ContinuousOn.cfc_of_mem_nhdsSet (𝕜 := ℝ) (s := s) f (a := fun M => M) ?_ continuousOn_id
    (fun M hM => hM.isHermitian.isSelfAdjoint) hf
  refine hs.mem_nhdsSet.mpr (Set.iUnion₂_subset fun M hM => (spec_nonneg M hM).trans hsub)

lemma tendsto_cfc_psd (f : ℝ → ℝ) (s : Set ℝ) (hs : IsOpen s) (hsub : Set.Ici (0:ℝ) ⊆ s)
    (hf : ContinuousOn f s) {a : ℕ → Matrix F F ℂ} {A : Matrix F F ℂ}
    (ha : ∀ n, (a n).PosSemidef) (hA : A.PosSemidef) (h : Tendsto a atTop (𝓝 A)) :
    Tendsto (fun n => cfc f (a n)) atTop (𝓝 (cfc f A)) := by
  have hc := (cfc_contOn_psd (F := F) f s hs hsub hf) A hA
  exact hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall ha⟩)

lemma mul_cfc_log (A : Matrix F F ℂ) (hA : A.IsHermitian) :
    A * cfc Real.log A = cfc (fun x => x * Real.log x) A := by
  have hfin : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
  rw [cfc_mul (fun x => x) Real.log A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_id' ℝ A hA.isSelfAdjoint]

lemma tr_re_tendsto {M : ℕ → Matrix F F ℂ} {M0 : Matrix F F ℂ} (h : Tendsto M atTop (𝓝 M0)) :
    Tendsto (fun n => (M n).trace.re) atTop (𝓝 M0.trace.re) :=
  ((Complex.continuous_re.comp (continuous_id.matrix_trace)).tendsto M0).comp h

lemma gε_tendsto (ε : ℝ) (hε : 0 < ε) {a b : ℕ → Matrix F F ℂ} {A B : Matrix F F ℂ}
    (ha : ∀ n, (a n).PosSemidef) (hb : ∀ n, (b n).PosSemidef) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hta : Tendsto a atTop (𝓝 A)) (htb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun n => gε (a n) (b n) ε) atTop (𝓝 (gε A B ε)) := by
  have h1 : Tendsto (fun n => cfc (fun x => x * Real.log x) (a n)) atTop
      (𝓝 (cfc (fun x => x * Real.log x) A)) :=
    tendsto_cfc_psd _ Set.univ isOpen_univ (Set.subset_univ _)
      (Real.continuous_mul_log.continuousOn) ha hA hta
  have h2 : Tendsto (fun n => cfc (fun x => Real.log (x + ε)) (b n)) atTop
      (𝓝 (cfc (fun x => Real.log (x + ε)) B)) := by
    refine tendsto_cfc_psd _ (Set.Ioi (-ε)) isOpen_Ioi
      (fun x hx => by simp only [Set.mem_Ici] at hx; simp only [Set.mem_Ioi]; linarith) ?_ hb hB htb
    refine ContinuousOn.log (by fun_prop) fun x hx => ?_
    simp only [Set.mem_Ioi] at hx; linarith
  have h3 := tr_re_tendsto (hta.mul h2)
  have h4 := tr_re_tendsto h1
  have h5 := tr_re_tendsto hta
  have h6 := tr_re_tendsto htb
  have e : ∀ n, gε (a n) (b n) ε = (cfc (fun x => x * Real.log x) (a n)).trace.re -
      (a n * cfc (fun x => Real.log (x + ε)) (b n)).trace.re + (b n).trace.re - (a n).trace.re :=
    fun n => by rw [gε, mul_cfc_log _ (ha n).isHermitian]
  rw [show gε A B ε = (cfc (fun x => x * Real.log x) A).trace.re -
      (A * cfc (fun x => Real.log (x + ε)) B).trace.re + B.trace.re - A.trace.re by
    rw [gε, mul_cfc_log _ hA.isHermitian]]
  simp_rw [e]
  exact ((h4.sub h3).add h6).sub h5

/-- Lower semicontinuity of Lindblad's finite relative entropy on positive matrices. -/
theorem fre_lsc {a b : ℕ → Matrix F F ℂ} {A B : Matrix F F ℂ}
    (ha : ∀ n, (a n).PosSemidef) (hb : ∀ n, (b n).PosSemidef) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hta : Tendsto a atTop (𝓝 A)) (htb : Tendsto b atTop (𝓝 B)) :
    finiteRelativeEntropy A B ≤ liminf (fun n => finiteRelativeEntropy (a n) (b n)) atTop := by
  rw [fre_iSup A B hA hB]
  refine iSup_le fun m => ?_
  have hε : (0:ℝ) < 1 / ((m:ℝ) + 1) := by positivity
  have ht := ENNReal.tendsto_ofReal (gε_tendsto _ hε ha hb hA hB hta htb)
  rw [← ht.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  rw [fre_iSup _ _ (ha n) (hb n)]
  exact le_iSup (fun m : ℕ => ENNReal.ofReal (gε (a n) (b n) (1 / ((m:ℝ) + 1)))) m



end DecreaseFiniteLsc
end
end FiniteRelativeEntropy

noncomputable section

open Filter Matrix MeasureTheory
open scoped Matrix ComplexOrder ENNReal Topology ComplexConjugate Matrix.Norms.L2Operator
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (State NuclearExpansion traceSize traceClosure)

namespace DecreaseEntropy

private abbrev compress {I : Type} (s : Finset I) (X : Matrix I I ℂ) : Matrix s s ℂ :=
  X.submatrix Subtype.val Subtype.val

private theorem compression_pos {I : Type} {X : Matrix I I ℂ}
    (hX : ∀ (s : Finset I) (z : I → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).re)
    (s : Finset I) : (compress s X).PosSemidef := by
  classical
  have hquad (z : s → ℂ) : 0 ≤ star z ⬝ᵥ (compress s X *ᵥ z) := by
    let w : I → ℂ := fun i => if hi : i ∈ s then z ⟨i, hi⟩ else 0
    have hh := hX s w
    have heq : (star z ⬝ᵥ (compress s X *ᵥ z)) =
        ∑ i ∈ s, ∑ j ∈ s, star (w i) * X i j * w j := by
      simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc, Pi.star_apply, compress,
        Matrix.submatrix_apply]
      calc
        _ = ∑ i : s, ∑ j : s, star (w i.val) * (X i.val j.val * w j.val) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          simp only [w, dif_pos i.property, dif_pos j.property]
        _ = _ := by
          have h₁ (i : I) :
              (∑ j : s, star (w i) * (X i j.val * w j.val)) =
              ∑ j ∈ s, star (w i) * (X i j * w j) :=
            Finset.sum_attach s (fun j => star (w i) * (X i j * w j))
          simp_rw [h₁]
          exact Finset.sum_attach s (fun i => ∑ j ∈ s, star (w i) * (X i j * w j))
    rw [heq]
    exact Complex.nonneg_iff.mpr ⟨hh.2, hh.1.symm⟩
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ hquad
  rw [isSymmetric_toEuclideanLin_iff.symm, LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  have hh := (Complex.nonneg_iff.mp (hquad (WithLp.ofLp v))).2
  have hreal : conj (star (WithLp.ofLp v) ⬝ᵥ (compress s X *ᵥ WithLp.ofLp v)) =
      star (WithLp.ofLp v) ⬝ᵥ (compress s X *ᵥ WithLp.ofLp v) := by
    exact Complex.conj_eq_iff_im.mpr hh.symm
  have hv : inner ℂ v ((compress s X).toEuclideanLin v) =
      star (WithLp.ofLp v) ⬝ᵥ (compress s X *ᵥ WithLp.ofLp v) := by
    change inner ℂ (WithLp.toLp 2 (WithLp.ofLp v))
      (WithLp.toLp 2 (compress s X *ᵥ WithLp.ofLp v)) = _
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [← inner_conj_symm ((compress s X).toEuclideanLin v) v, hv, hreal]
  exact hreal

private theorem norm_pair_le {I : Type} (x y : Hilbert I) (i j : I) :
    ‖x i * star (y j)‖ ≤ ‖x‖ * ‖y‖ := by
  rw [norm_mul, norm_star]
  exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) x i)
    (lp.norm_apply_le_norm (by norm_num) y j) (norm_nonneg _) (norm_nonneg _)

/-- Discard zero-cost summands and enumerate the remaining support. -/

private theorem nuclear_coeff_norm_summable {I : Type} {X : Matrix I I ℂ}
    (e : NuclearExpansion X) (i j : I) :
    Summable (fun k => ‖e.left k i * star (e.right k j)‖) :=
  e.summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => norm_pair_le (e.left k) (e.right k) i j)

private theorem entry_le_traceSize {I : Type} (X : Matrix I I ℂ) (i j : I) :
    ENNReal.ofReal ‖X i j‖ ≤ traceSize X := by
  apply le_iInf
  intro e
  rw [e.coefficients i j]
  apply ENNReal.ofReal_le_ofReal
  have h := nuclear_coeff_norm_summable e i j
  exact (norm_tsum_le_tsum_norm h).trans
    (h.tsum_le_tsum (fun _ => norm_pair_le _ _ _ _) e.summable)

private theorem traceSize_zero {I : Type} : traceSize (0 : Matrix I I ℂ) = 0 := by
  let e : NuclearExpansion (0 : Matrix I I ℂ) := ⟨fun _ => 0, fun _ => 0, by simp, by simp⟩
  refine le_antisymm ((iInf_le _ e).trans ?_) bot_le
  simp [e]

private theorem stateCoefficients_continuous {I : Type} (i j : I) :
    Continuous (fun X : State I => X.coefficients i j) := by
  rw [continuous_iff_continuousAt]
  intro X
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let U : Set (State I) := {Y | traceSize (Y.coefficients - X.coefficients) < ENNReal.ofReal ε}
  have ho : IsOpen U := TopologicalSpace.isOpen_generateFrom_of_mem ⟨X, ε, hε, rfl⟩
  have hm : X ∈ U := by
    change traceSize (X.coefficients - X.coefficients) < _
    simpa [traceSize_zero] using ENNReal.ofReal_pos.mpr hε
  filter_upwards [ho.mem_nhds hm] with Y hY
  rw [dist_eq_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp ((entry_le_traceSize _ i j).trans_lt hY)

private def mass {I : Type} (s : Finset I) (X : Matrix I I ℂ) : ℝ := ∑ i ∈ s, (X i i).re

private theorem trace_compress {I : Type} (s : Finset I) (X : Matrix I I ℂ) :
    (compress s X).trace.re = mass s X := by
  simpa [Matrix.trace, Complex.re_sum, mass] using
    (Finset.sum_attach s (fun i => (X i i).re))

open QAlgorithms.Papers.Independent.Frontier18.P07
  (finiteEntropy finiteRelativeEntropy extendedEntropyNats extendedRelativeEntropyNats)
open QAlgorithms.Papers.Independent.Gap48.P18

private abbrev IsSupported {n : Type} [Fintype n] (A B : Matrix n n ℂ) : Prop :=
  LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin
open QAlgorithms.Papers.Independent.Claimed50.P18
  (finiteEntropy_tendsto finiteEntropy_mono_of_posSemidef finiteEntropy_mul_conjTranspose_eq_transpose)


section FiniteEntropy

-- The spectral trace identities follow the finite-matrix calculation in the
-- workspace proof of `Intakethird100.P81.quantum_pinsker`.

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem spectral_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hA.cfc_eq]
  rfl

private theorem trace_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ))
    (X : Matrix n n ℂ) : (U * X * star U).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, (Unitary.mem_iff.mp hU).1, one_mul]

private theorem trace_diag_mul (X : Matrix n n ℂ) (a : n → ℝ) :
    (X * diagonal (fun i => (a i : ℂ))).trace.re = ∑ i, (X i i).re * a i := by
  simp [Matrix.trace, Matrix.mul_diagonal, Complex.mul_re]

private theorem col_normSq {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (j : n) :
    ∑ i, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun M : Matrix n n ℂ => (M j j).re) (Unitary.mem_iff.mp hU).1
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, mul_comm, Complex.mul_conj] using h

private theorem row_normSq {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (i : n) :
    ∑ j, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun M : Matrix n n ℂ => (M i i).re) (Unitary.mem_iff.mp hU).2
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Complex.mul_conj] using h

private theorem diag_in_basis {U V : Matrix n n ℂ} {A : Matrix n n ℂ} {r : n → ℝ}
    (hA : A = U * diagonal (fun i => (r i : ℂ)) * star U) (j : n) :
    ((star V * A * V) j j).re = ∑ i, r i * Complex.normSq ((star U * V) i j) := by
  let C := star U * V
  have h : star V * A * V = star C * diagonal (fun i => (r i : ℂ)) * C := by
    rw [hA]
    simp only [C, star_mul, star_star, mul_assoc]
  rw [h, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.star_apply]
  change ((starRingEnd ℂ (C i j) * (r i : ℂ)) * C i j).re = _
  rw [mul_comm _ (r i : ℂ), mul_assoc, mul_comm _ (C i j), Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re]

omit [DecidableEq n] in
private theorem trace_rotate (U X Y : Matrix n n ℂ) :
    (star U * X * U * Y).trace = (X * (U * Y * star U)).trace := by
  calc
    _ = (star U * (X * (U * Y))).trace := by simp only [mul_assoc]
    _ = ((X * (U * Y)) * star U).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [mul_assoc]

omit [DecidableEq n] in
private theorem sum_row_weight {k : Type*} [Fintype k] (f : n → ℝ) (w : n × k → ℝ)
    (hw : ∀ i, ∑ j, w (i, j) = 1) : ∑ p, f p.1 * w p = ∑ i, f i := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hw, mul_one]

omit [DecidableEq n] in
private theorem sum_col_weight {k : Type*} [Fintype k] (f : k → ℝ) (w : n × k → ℝ)
    (hw : ∀ j, ∑ i, w (i, j) = 1) : ∑ p, f p.2 * w p = ∑ j, f j := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hw, mul_one]

private theorem scaledLogLower (r s K : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hK : 0 < K) (hzero : s = 0 → r = 0) :
    Real.log K * r - K * s ≤ r * (Real.log r - Real.log s) - r := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa using (mul_nonneg hK.le hs : 0 ≤ K * s)
  have hs : 0 < s := lt_of_le_of_ne hs (fun h => hr.ne' (hzero h.symm))
  have ht := Real.log_le_sub_one_of_pos (div_pos (mul_pos hK hs) hr)
  rw [Real.log_div (mul_ne_zero hK.ne' hs.ne') hr.ne', Real.log_mul hK.ne' hs.ne'] at ht
  have hh := mul_le_mul_of_nonneg_right ht hr.le
  simp only [sub_mul, div_mul_cancel₀ _ hr.ne', one_mul] at hh
  nlinarith only [hh]

/-- A scalar logarithm estimate averaged over the two spectral bases. -/
private theorem relativeEntropy_raw_lower (ρ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (K : ℝ) (hK : 0 < K) (hker : IsSupported ρ σ) :
    Real.log K * ρ.trace.re - K * σ.trace.re ≤
      (ρ * cfc Real.log ρ - ρ * cfc Real.log σ - ρ).trace.re := by
  let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
  let r := hρ.isHermitian.eigenvalues
  let s := hσ.isHermitian.eigenvalues
  have hU : U ∈ unitary (Matrix n n ℂ) := hρ.isHermitian.eigenvectorUnitary.property
  have hV : V ∈ unitary (Matrix n n ℂ) := hσ.isHermitian.eigenvectorUnitary.property
  have hρform : ρ = U * diagonal (fun i => (r i : ℂ)) * star U := hρ.isHermitian.spectral_theorem
  have hσform : σ = V * diagonal (fun j => (s j : ℂ)) * star V := hσ.isHermitian.spectral_theorem
  have hr : ∀ i, 0 ≤ r i := hρ.eigenvalues_nonneg
  have hs : ∀ j, 0 ≤ s j := hσ.eigenvalues_nonneg
  let C := star U * V
  let w (ij : n × n) := Complex.normSq (C ij.1 ij.2)
  have hC : C ∈ unitary (Matrix n n ℂ) := (unitary _).mul_mem (Unitary.star_mem hU) hV
  have hrow (i : n) : ∑ j, w (i, j) = 1 := row_normSq hC i
  have hcol (j : n) : ∑ i, w (i, j) = 1 := col_normSq hC j
  have hsupp (ij : n × n) (hj : s ij.2 = 0) : r ij.1 * w ij = 0 := by
    let v : n → ℂ := ⇑(hσ.isHermitian.eigenvectorBasis ij.2)
    have hv : v ∈ LinearMap.ker σ.mulVecLin := by
      change σ *ᵥ v = 0
      rw [hσ.isHermitian.mulVec_eigenvectorBasis ij.2]
      change s ij.2 • v = 0
      rw [hj, zero_smul]
    have hρv : ρ *ᵥ v = 0 := hker hv
    have hUv : (star U * ρ) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, hρv, Matrix.mulVec_zero]
    have hrot : star U * ρ = diagonal (fun i => (r i : ℂ)) * star U := by
      rw [hρform, ← mul_assoc, ← mul_assoc, (Unitary.mem_iff.mp hU).1, one_mul]
    have hvform : V *ᵥ Pi.single ij.2 (1 : ℂ) = v :=
      hσ.isHermitian.eigenvectorUnitary_mulVec ij.2
    rw [hrot, ← hvform, Matrix.mulVec_mulVec, mul_assoc, Matrix.mulVec_single_one] at hUv
    have hcoord : (r ij.1 : ℂ) * C ij.1 ij.2 = 0 := by
      simpa only [Matrix.col_apply, Matrix.diagonal_mul, Pi.zero_apply] using congrFun hUv ij.1
    rcases mul_eq_zero.mp hcoord with h | h
    · exact mul_eq_zero.mpr (Or.inl (Complex.ofReal_eq_zero.mp h))
    · simp [w, h]
  have hlogρ : (ρ * cfc Real.log ρ).trace.re =
      ∑ i, r i * Real.log (r i) := by
    rw [spectral_cfc hρ.isHermitian]
    change (ρ * (U * diagonal (fun j => (Real.log (r j) : ℂ)) * star U)).trace.re = _
    rw [← trace_rotate, trace_diag_mul]
    have hi : star U * U = 1 := (Unitary.mem_iff.mp hU).1
    have heq : star U * ρ * U = diagonal (fun i => (r i : ℂ)) := by
      calc
        _ = (star U * U) * diagonal (fun i => (r i : ℂ)) * (star U * U) := by
          rw [hρform]
          simp only [mul_assoc]
        _ = _ := by simp [hi]
    simp [heq]
  have hlogσ : (ρ * cfc Real.log σ).trace.re = ∑ ij : n × n, (r ij.1 * Real.log (s ij.2)) * w ij := by
    rw [spectral_cfc hσ.isHermitian]
    change (ρ * (V * diagonal (fun j => (Real.log (s j) : ℂ)) * star V)).trace.re = _
    rw [← trace_rotate, trace_diag_mul, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [diag_in_basis (V := V) hρform, Finset.sum_mul, mul_right_comm]
    rfl
  have hrtrace : ∑ i, r i = ρ.trace.re := by
    simpa [Complex.re_sum] using (congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues).symm
  have hstrace : ∑ i, s i = σ.trace.re := by
    simpa [Complex.re_sum] using (congrArg Complex.re hσ.isHermitian.trace_eq_sum_eigenvalues).symm
  have hsum : (∑ ij : n × n, (Real.log K * r ij.1 - K * s ij.2) * w ij) ≤
      ∑ ij : n × n, (r ij.1 * (Real.log (r ij.1) - Real.log (s ij.2)) - r ij.1) * w ij := by
    apply Finset.sum_le_sum
    intro ij _
    by_cases hzero : w ij = 0
    · simp [hzero]
    · exact mul_le_mul_of_nonneg_right
        (scaledLogLower (r ij.1) (s ij.2) K (hr _) (hs _) hK
          (fun h => (mul_eq_zero.mp (hsupp ij h)).resolve_right hzero))
        (Complex.normSq_nonneg _)
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib] at hsum
  simp only [mul_assoc (Real.log K), mul_assoc K, ← Finset.mul_sum] at hsum
  rw [sum_row_weight r w hrow, sum_col_weight s w hcol,
    sum_row_weight (fun i => r i * Real.log (r i)) w hrow, hrtrace, hstrace] at hsum
  simpa only [Matrix.trace_sub, Complex.sub_re, hlogρ, hlogσ] using hsum

end FiniteEntropy

section FiniteCalculus

attribute [local instance] Classical.decEq

private theorem interpolate_finite (f : ℝ → ℝ) {S : Set ℝ} (hS : S.Finite) :
    ∃ q : Polynomial ℝ, Set.EqOn q.eval f S := by
  refine ⟨Lagrange.interpolate hS.toFinset id f, fun x hx => ?_⟩
  exact Lagrange.eval_interpolate_at_node f (fun _ _ _ _ e => e) (hS.mem_toFinset.mpr hx)

private theorem cfc_xlogx {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    cfc (fun x : ℝ => x * Real.log x) A = A * cfc Real.log A := by
  calc
    _ = cfc (id : ℝ → ℝ) A * cfc Real.log A :=
      cfc_mul id Real.log A continuousOn_id (A.finite_real_spectrum.continuousOn Real.log)
    _ = _ := congrArg (fun B => B * cfc Real.log A) (cfc_id ℝ A hA.isSelfAdjoint)

private def blockHom {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    (Matrix ι ι ℂ × Matrix κ κ ℂ) →ₐ[ℝ] Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ where
  toFun x := fromBlocks x.1 0 0 x.2
  map_zero' := by ext i j; cases i <;> cases j <;> rfl
  map_one' := fromBlocks_one
  map_add' x y := by simp [fromBlocks_add]
  map_mul' x y := by simp [fromBlocks_multiply]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one]
    simpa only [smul_zero, fromBlocks_one] using
      (fromBlocks_smul r (1 : Matrix ι ι ℂ) (0 : Matrix ι κ ℂ) (0 : Matrix κ ι ℂ) 1).symm

private theorem cfc_blocks {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (f : ℝ → ℝ) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    cfc f (fromBlocks A 0 0 B) = fromBlocks (cfc f A) 0 0 (cfc f B) := by
  let φ := blockHom (ι := ι) (κ := κ)
  let C := fromBlocks A 0 0 B
  have hC : C.IsHermitian := by
    simp [C, IsHermitian, fromBlocks_conjTranspose, hA.eq, hB.eq]
  obtain ⟨q, hq⟩ := interpolate_finite f
    ((A.finite_real_spectrum.union B.finite_real_spectrum).union C.finite_real_spectrum)
  have ha : cfc f A = q.aeval A :=
    (cfc_congr fun x hx => (hq (Or.inl (Or.inl hx))).symm).trans (cfc_polynomial q A hA)
  have hb : cfc f B = q.aeval B :=
    (cfc_congr fun x hx => (hq (Or.inl (Or.inr hx))).symm).trans (cfc_polynomial q B hB)
  have hc : cfc f C = q.aeval C :=
    (cfc_congr fun x hx => (hq (Or.inr hx)).symm).trans (cfc_polynomial q C hC)
  change cfc f C = φ (cfc f A, cfc f B)
  rw [ha, hb, hc]
  change q.aeval (φ (A, B)) = φ (q.aeval A, q.aeval B)
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_prod_apply]

open scoped MatrixOrder

private theorem finiteEntropy_eq {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    finiteEntropy A = QAlgorithms.Papers.Independent.Frontier18.P01.finiteEntropy A := by
  unfold finiteEntropy QAlgorithms.Papers.Independent.Frontier18.P01.finiteEntropy
  rw [cfc_xlogx _ hA.isHermitian]
  congr 1
  ring

private theorem sqrt_gram {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) : CFC.sqrt A * (CFC.sqrt A)ᴴ = A := by
  rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq, ← sq, CFC.sq_sqrt A hA.nonneg]

/-- Homogeneous entropy is increasing under compression to a coordinate subspace. -/
private theorem finiteEntropy_compress {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosSemidef)
    (f : m → n) (hf : Function.Injective f) :
    finiteEntropy (A.submatrix f f) ≤ finiteEntropy A := by
  classical
  let R := CFC.sqrt A
  have hR : Rᴴ = R := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have hRA : R * Rᴴ = A := sqrt_gram hA
  let W := R.submatrix f id
  have hW : W * Wᴴ = A.submatrix f f := by
    simp only [W, conjTranspose_submatrix]
    rw [← Matrix.submatrix_mul R Rᴴ f id f Function.bijective_id, hRA]
  let P : Matrix n n ℂ := diagonal fun i => if i ∈ Set.range f then 1 else 0
  have hprod : Wᴴ * W = Rᴴ * P * R := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [W, conjTranspose_submatrix, Matrix.submatrix_apply, id_eq,
      Matrix.mul_diagonal, P, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    let fs : Finset n := Finset.univ.map ⟨f, hf⟩
    have hmem (x : n) : x ∈ fs ↔ x ∈ Set.range f := by simp [fs]
    calc
      _ = ∑ x ∈ fs, (if x ∈ Set.range f then Rᴴ i x else 0) * R x j := by
        rw [Finset.sum_map]
        simp
      _ = ∑ x, (if x ∈ Set.range f then Rᴴ i x else 0) * R x j :=
        Finset.sum_subset (Finset.subset_univ _) (by
          intro x _ hx
          simp [(hmem x).not.mp hx])
      _ = _ := by simp only [ite_mul, zero_mul]
  have hle : (A - Wᴴ * W).PosSemidef := by
    have hp : (1 - P).PosSemidef := by
      dsimp only [P]
      rw [show (1 : Matrix n n ℂ) = diagonal (fun _ : n => (1 : ℂ)) by simp,
        diagonal_sub]
      apply PosSemidef.diagonal
      intro i
      by_cases hi : i ∈ Set.range f <;> simp [hi]
    have heq : A - Wᴴ * W = Rᴴ * (1 - P) * R := by
      rw [hprod, mul_sub, sub_mul, mul_one]
      congr 1
      rw [hR] at hRA ⊢
      exact hRA.symm
    rw [heq]
    exact hp.conjTranspose_mul_mul_same R
  have hgram (X : Matrix m n ℂ) : Xᵀ * Xᵀᴴ = (Xᴴ * X)ᵀ := by
    rw [transpose_mul, transpose_conjTranspose]
    rfl
  have hgramR : Rᵀ * Rᵀᴴ = Aᵀ := by
    rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.transpose.eq, ← transpose_mul]
    simpa only [hR] using congrArg Matrix.transpose hRA
  have hswap := finiteEntropy_mul_conjTranspose_eq_transpose W
  have hswapR := finiteEntropy_mul_conjTranspose_eq_transpose R
  rw [hW, hgram] at hswap
  rw [hRA, hgramR] at hswapR
  rw [finiteEntropy_eq (hA.submatrix f), finiteEntropy_eq hA, hswap, hswapR]
  exact finiteEntropy_mono_of_posSemidef (posSemidef_conjTranspose_mul_self W).transpose
    (by simpa only [transpose_sub] using hle.transpose)

private def entropyRaw {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  A.trace.re * Real.log A.trace.re - (A * cfc Real.log A).trace.re

private def relativeRaw {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) : ℝ :=
  (A * cfc Real.log A - A * cfc Real.log B + B - A).trace.re

private theorem entropyRaw_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : 0 ≤ entropyRaw A := by
  let r : n → ℝ := hA.isHermitian.eigenvalues
  have htr : A.trace.re = ∑ i, r i := by
    simpa [Complex.re_sum] using congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
  have hf : (A * cfc Real.log A).trace.re = ∑ i, r i * Real.log (r i) := by
    rw [← cfc_xlogx _ hA.isHermitian, spectral_cfc hA.isHermitian,
      trace_unitary hA.isHermitian.eigenvectorUnitary.property]
    simp [r, Complex.re_sum]
  have hr : ∀ i, 0 ≤ r i := hA.eigenvalues_nonneg
  unfold entropyRaw
  rw [hf, sub_nonneg]
  conv_rhs => rw [htr, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rcases (hr i).eq_or_lt with hz | hz
  · simp [← hz]
  have hle : r i ≤ ∑ j, r j := Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hz hle) hz.le

private theorem relativeRaw_bound {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hs : IsSupported A B) {K : ℝ} (hK : 0 < K) :
    Real.log K * A.trace.re - K * B.trace.re + B.trace.re ≤ relativeRaw A B := by
  have h := relativeEntropy_raw_lower A B hA hB K hK hs
  simp only [relativeRaw, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re,
    Complex.add_re] at h ⊢
  linarith

private theorem relativeRaw_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hs : IsSupported A B) : 0 ≤ relativeRaw A B := by
  simpa using relativeRaw_bound hA hB hs (K := 1) zero_lt_one

end FiniteCalculus

section RelativeCompression

open scoped MatrixOrder
attribute [local instance] Classical.decEq

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private theorem supported_iff {A B : Matrix n n ℂ} :
    IsSupported A B ↔ ∀ x, B *ᵥ x = 0 → A *ᵥ x = 0 := by
  rfl

private def pinched {k l : Type} (A : Matrix (k ⊕ l) (k ⊕ l) ℂ) : Matrix (k ⊕ l) (k ⊕ l) ℂ :=
  fromBlocks A.toBlocks₁₁ 0 0 A.toBlocks₂₂

private def flipDiag {k l : Type} [DecidableEq k] [DecidableEq l] : Matrix (k ⊕ l) (k ⊕ l) ℂ :=
  diagonal (Sum.elim (fun _ : k => 1) (fun _ : l => -1))

private theorem flipDiag_selfAdjoint {k l : Type} [DecidableEq k] [DecidableEq l] :
    (flipDiag : Matrix (k ⊕ l) (k ⊕ l) ℂ)ᴴ = flipDiag := by
  rw [flipDiag, diagonal_conjTranspose]
  congr 1
  funext i
  cases i <;> simp

private theorem add_flip_eq {k l : Type} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]
    (A : Matrix (k ⊕ l) (k ⊕ l) ℂ) : A + flipDiag * A * flipDiagᴴ = (2 : ℝ) • pinched A := by
  rw [flipDiag_selfAdjoint]
  unfold flipDiag
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Complex.real_smul]
  cases i <;> cases j <;> simp [pinched, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂] <;> ring

end RelativeCompression

attribute [local instance] Classical.decEq

variable {I : Type}

private theorem diag_nonneg_state (ρ : State I) (i : I) : 0 ≤ (ρ.coefficients i i).re := by
  have h := (compression_pos ρ.density.2.1 {i}).diag_nonneg (i := ⟨i, by simp⟩)
  exact (Complex.nonneg_iff.mp h).1

private theorem mass_le_one (ρ : State I) (s : Finset I) : mass s ρ.coefficients ≤ 1 := by
  rw [← ρ.density.2.2.2]
  exact ρ.density.2.2.1.sum_le_tsum s fun i _ => diag_nonneg_state ρ i

private theorem mass_tendsto (ρ : State I) :
    Tendsto (mass · ρ.coefficients) atTop (𝓝 1) :=
  ρ.density.2.2.2 ▸ ρ.density.2.2.1.hasSum

private theorem traceClosure_subset_closure {S : Set (Matrix I I ℂ)} : traceClosure S ⊆ closure S := by
  intro X hX
  have hh (n : ℕ) : ∃ Y ∈ S, traceSize (X - Y) < ENNReal.ofReal (1 / (↑n + 1 : ℝ)) :=
    hX _ (by positivity)
  choose Y hY hnear using hh
  refine mem_closure_of_tendsto (f := Y) (b := atTop) ?_ (Eventually.of_forall hY)
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  have hb (n : ℕ) : ‖Y n i j - X i j‖ ≤ 1 / (↑n + 1 : ℝ) := by
    rw [norm_sub_rev]
    have he := (entry_le_traceSize (X - Y n) i j).trans_lt (hnear n)
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp he).le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hb tendsto_one_div_add_atTop_nhds_zero_nat

private theorem compress_continuous (s : Finset I) :
    Continuous (compress s : Matrix I I ℂ → Matrix s s ℂ) :=
  continuous_matrix fun i j => continuous_id.matrix_elem i.val j.val

private theorem coeff_continuous : Continuous (State.coefficients : State I → Matrix I I ℂ) :=
  continuous_matrix fun i j => stateCoefficients_continuous i j

private def entropyApprox (s : Finset I) (ρ : State I) : ℝ := entropyRaw (compress s ρ.coefficients)
private def relativeApprox (σ : State I) (s : Finset I) (ρ : State I) : ℝ :=
  relativeRaw (compress s ρ.coefficients) (compress s σ.coefficients)

private theorem entropyApprox_eq (s : Finset I) (ρ : State I) :
    ENNReal.ofReal (entropyApprox s ρ) = finiteEntropy (compress s ρ.coefficients) := rfl

private theorem relativeApprox_eq {σ ρ : State I} {s : Finset I}
    (hs : IsSupported (compress s ρ.coefficients) (compress s σ.coefficients)) :
    ENNReal.ofReal (relativeApprox σ s ρ) = finiteRelativeEntropy (compress s ρ.coefficients)
      (compress s σ.coefficients) := by
  unfold finiteRelativeEntropy
  rw [if_pos (show _ ≤ _ from hs)]
  rfl

private theorem entropyApprox_nonneg (s : Finset I) (ρ : State I) : 0 ≤ entropyApprox s ρ :=
  entropyRaw_nonneg (compression_pos ρ.density.2.1 s)

private theorem entropyApprox_mono (ρ : State I) : Monotone (entropyApprox · ρ) := by
  intro s t h
  let f : s → t := fun i => ⟨i.val, h i.property⟩
  apply (ENNReal.ofReal_le_ofReal_iff (entropyApprox_nonneg t ρ)).mp
  rw [entropyApprox_eq, entropyApprox_eq]
  exact finiteEntropy_compress _ (compression_pos ρ.density.2.1 t) f (fun _ _ h => Subtype.ext (congrArg (fun i : t => i.val) h))

private theorem entropyApprox_tendsto (ρ : State I) : Tendsto
    (fun s => ENNReal.ofReal (entropyApprox s ρ)) atTop (𝓝 (stateEntropyNats ρ)) :=
  tendsto_atTop_iSup fun _ _ h => ENNReal.ofReal_le_ofReal (entropyApprox_mono ρ h)

open scoped MatrixOrder

private def rawEntropy {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : ℝ :=
  -(X * cfc Real.log X).trace.re

private def power {n : Type} [Fintype n] [DecidableEq n] (t : ℝ) (X : Matrix n n ℂ) :
    Matrix n n ℂ := cfc (fun x : ℝ => if x = 0 then 0 else x ^ t) X

private theorem power_spec {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (hX : X.PosSemidef) {t : ℝ} (ht : 0 < t) :
    power t X = (hX.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((hX.isHermitian.eigenvalues i ^ t : ℝ) : ℂ)) *
      star (hX.isHermitian.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [power, spectral_cfc hX.isHermitian]
  have hf : (fun i => ((if hX.isHermitian.eigenvalues i = 0 then 0 else
      hX.isHermitian.eigenvalues i ^ t : ℝ) : ℂ)) =
      fun i => ((hX.isHermitian.eigenvalues i ^ t : ℝ) : ℂ) := by
    funext i
    split_ifs with hz
    · simp [hz, Real.zero_rpow ht.ne']
    · rfl
  rw [hf]

private theorem power_psd {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (hX : X.PosSemidef) {t : ℝ} (ht : 0 < t) : (power t X).PosSemidef := by
  rw [power_spec hX ht, star_eq_conjTranspose]
  have hd : (diagonal (fun i => ((hX.isHermitian.eigenvalues i ^ t : ℝ) : ℂ))).PosSemidef :=
    PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr
      ⟨Real.rpow_nonneg (hX.eigenvalues_nonneg i) _, by simp⟩)
  exact hd.mul_mul_conjTranspose_same _

private theorem trace_power {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (hX : X.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (power t X).trace.re = ∑ i, hX.isHermitian.eigenvalues i ^ t := by
  rw [power_spec hX ht, trace_unitary hX.isHermitian.eigenvectorUnitary.property]
  simp [Matrix.trace, Complex.re_sum]

private theorem energy_power {n : Type} [Fintype n] [DecidableEq n] {X B : Matrix n n ℂ}
    (hB : B.PosSemidef) {t : ℝ} (ht : 0 < t) (hs : IsSupported X B) :
    IsSupported X (power t B) ∧ (X * cfc Real.log (power t B)).trace.re =
      t * (X * cfc Real.log B).trace.re := by
  classical
  let f := fun x : ℝ => if x = 0 then 0 else x ^ t
  have hlog : cfc Real.log (power t B) = t • cfc Real.log B := by
    change cfc Real.log (cfc f B) = _
    rw [← cfc_comp Real.log f B hB.isHermitian.isSelfAdjoint ((B.finite_real_spectrum.image f).continuousOn _)
      (B.finite_real_spectrum.continuousOn f), ← cfc_const_mul t Real.log B (B.finite_real_spectrum.continuousOn _)]
    apply cfc_congr
    intro x hx
    by_cases hz : x = 0
    · simp [hz, f]
    · simp [hz, f, Real.log_rpow (lt_of_le_of_ne (DecreaseFiniteLsc.spec_nonneg B hB hx) (Ne.symm hz))]
  have hker : IsSupported B (power t B) := by
    rw [supported_iff]
    intro v hv
    let U : Matrix n n ℂ := hB.isHermitian.eigenvectorUnitary
    rw [power_spec hB ht, ← mulVec_mulVec, ← mulVec_mulVec] at hv
    change U *ᵥ (diagonal (fun i => ((hB.isHermitian.eigenvalues i ^ t : ℝ) : ℂ)) *ᵥ (star U *ᵥ v)) = 0 at hv
    have hu : star U * U = 1 := (Unitary.mem_iff.mp hB.isHermitian.eigenvectorUnitary.property).1
    have he := congrArg (fun w => star U *ᵥ w) hv
    rw [mulVec_mulVec, hu, one_mulVec, mulVec_zero] at he
    rw [hB.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply, ← mulVec_mulVec, ← mulVec_mulVec]
    change U *ᵥ (diagonal (fun i => (hB.isHermitian.eigenvalues i : ℂ)) *ᵥ (star U *ᵥ v)) = 0
    have hh : diagonal (fun i => (hB.isHermitian.eigenvalues i : ℂ)) *ᵥ (star U *ᵥ v) = 0 := by
      funext i
      have hi := congrFun he i
      simp only [mulVec_diagonal, Pi.zero_apply] at hi ⊢
      rcases mul_eq_zero.mp hi with hz | hz
      · have hz' := (Real.rpow_eq_zero (hB.eigenvalues_nonneg i) ht.ne').mp (Complex.ofReal_eq_zero.mp hz)
        simp [hz']
      · simp [hz]
    rw [hh, mulVec_zero]
  refine ⟨hker.trans hs, ?_⟩
  rw [hlog, mul_smul_comm, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

private theorem rawEntropy_reindex {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {X : Matrix n n ℂ} (hX : X.IsHermitian) (e : m ≃ n) :
    rawEntropy (X.submatrix e e) = rawEntropy X := by
  let φ : Matrix n n ℂ →⋆ₐ[ℝ] Matrix m m ℂ :=
    { (reindexAlgEquiv ℝ ℂ e.symm).toAlgHom with
      map_star' := fun M => (conjTranspose_reindex e.symm e.symm M).symm }
  change -(φ X * cfc Real.log (φ X)).trace.re = _
  rw [← φ.map_cfc _ X (X.finite_real_spectrum.continuousOn _)
      φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional hX.isSelfAdjoint
      (hX.isSelfAdjoint.map φ), ← map_mul]
  congr 2
  exact e.sum_comp fun i => (X * cfc Real.log X) i i

private theorem rawEntropy_blocks {k l : Type} [Fintype k] [Fintype l]
    [DecidableEq k] [DecidableEq l] {X : Matrix (k ⊕ l) (k ⊕ l) ℂ}
    (hX : X.PosSemidef) : rawEntropy X ≤ rawEntropy X.toBlocks₁₁ + rawEntropy X.toBlocks₂₂ := by
  let P := pinched X
  let Y := flipDiag * X * flipDiagᴴ
  have hY : Y.PosSemidef := hX.mul_mul_conjTranspose_same _
  have hXY : X + Y = (2 : ℝ) • P := add_flip_eq X
  have hP : P.PosSemidef := by
    have h := (hX.add hY).smul (show (0 : ℝ) ≤ 1/2 by norm_num)
    rwa [hXY, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h
  have hsup : IsSupported X P := by
    rw [supported_iff]
    intro z hz
    apply (hX.dotProduct_mulVec_zero_iff _).mp
    have h := congrArg (fun M : Matrix (k ⊕ l) (k ⊕ l) ℂ => star z ⬝ᵥ (M *ᵥ z)) hXY
    simp only [add_mulVec, dotProduct_add, smul_mulVec, hz, smul_zero, dotProduct_zero] at h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re] at hr
    apply Complex.ext
    · simp only [Complex.zero_re]
      linarith [(Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg z)).1,
        (Complex.nonneg_iff.mp (hY.dotProduct_mulVec_nonneg z)).1]
    · simpa using (Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg z)).2.symm
  have ht : P.trace = X.trace := by
    simp [P, pinched, trace, Fintype.sum_sum_type, toBlocks₁₁, toBlocks₂₂]
  have hmul (B : Matrix k k ℂ) (D : Matrix l l ℂ) :
      (X * fromBlocks B 0 0 D).trace = (X.toBlocks₁₁ * B).trace + (X.toBlocks₂₂ * D).trace := by
    conv_lhs => rw [← fromBlocks_toBlocks X, fromBlocks_multiply]
    simp [Matrix.trace, Fintype.sum_sum_type]
  have h := relativeRaw_nonneg hX hP hsup
  rw [relativeRaw, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, ht,
    show cfc Real.log P = fromBlocks (cfc Real.log X.toBlocks₁₁) 0 0 (cfc Real.log X.toBlocks₂₂) from
      cfc_blocks _ (hX.submatrix Sum.inl).isHermitian (hX.submatrix Sum.inr).isHermitian,
    hmul] at h
  simp only [Complex.sub_re, Complex.add_re] at h
  unfold rawEntropy
  linarith

private theorem finite_tail_bound {n : Type} [Fintype n] [DecidableEq n] {X B : Matrix n n ℂ}
    (hX : X.PosSemidef) (hB : B.PosSemidef) {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (hs : IsSupported X B) :
    (1 - t) * rawEntropy X ≤ t * relativeRaw X B + (power t B).trace.re := by
  obtain ⟨hk, hlog⟩ := energy_power hB ht hs
  have h := relativeRaw_nonneg hX (power_psd hB ht) hk
  have hb := (Complex.nonneg_iff.mp hB.trace_nonneg).1
  simp only [relativeRaw, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re, hlog] at h ⊢
  unfold rawEntropy
  nlinarith only [h, mul_nonneg ht.le hb,
    mul_nonneg (sub_nonneg.mpr ht1.le) (Complex.nonneg_iff.mp hX.trace_nonneg).1]

private theorem power_tail_bound (σ : State I) {q t : ℝ} (hq : 0 < q) (hqt : q < t)
    (hZ : spectralPowerTrace σ q < ⊤) (s : Finset I) :
    (power t (compress s σ.coefficients)).trace.re ≤
      (spectralPowerTrace σ q).toReal * (mass s σ.coefficients) ^ (t - q) := by
  let B := compress s σ.coefficients
  have hB := compression_pos σ.density.2.1 s
  have hmass : B.trace.re = mass s σ.coefficients := trace_compress s _
  have hmass0 : 0 ≤ mass s σ.coefficients := (Complex.nonneg_iff.mp hB.trace_nonneg).1.trans_eq hmass
  have hZs : (power q B).trace.re ≤ (spectralPowerTrace σ q).toReal := by
    have h := le_iSup (fun u : Finset I => ENNReal.ofReal (power q (compress u σ.coefficients)).trace.re) s
    exact (ENNReal.ofReal_le_iff_le_toReal hZ.ne).mp h
  have htr : B.trace.re = ∑ i, hB.isHermitian.eigenvalues i := by
    simpa [Complex.re_sum] using congrArg Complex.re hB.isHermitian.trace_eq_sum_eigenvalues
  have hleEig (i : s) : hB.isHermitian.eigenvalues i ≤ mass s σ.coefficients := by
    rw [← hmass, htr]
    exact Finset.single_le_sum (fun j _ => hB.eigenvalues_nonneg j) (Finset.mem_univ i)
  change (power t B).trace.re ≤ _
  calc
    _ = ∑ i, hB.isHermitian.eigenvalues i ^ t := trace_power hB (hq.trans hqt)
    _ ≤ ∑ i, hB.isHermitian.eigenvalues i ^ q * (mass s σ.coefficients) ^ (t - q) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = hB.isHermitian.eigenvalues i ^ q * hB.isHermitian.eigenvalues i ^ (t - q) := by
          rw [← Real.rpow_add_of_nonneg (hB.eigenvalues_nonneg i) hq.le (sub_nonneg.mpr hqt.le)]
          ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hB.eigenvalues_nonneg i) (hleEig i) (sub_nonneg.mpr hqt.le))
          (Real.rpow_nonneg (hB.eigenvalues_nonneg i) _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← trace_power hB hq]
      exact mul_le_mul_of_nonneg_right hZs (Real.rpow_nonneg hmass0 _)

private def rawApprox (s : Finset I) (ρ : State I) : ℝ := rawEntropy (compress s ρ.coefficients)

private theorem rawApprox_eq (s : Finset I) (ρ : State I) :
    rawApprox s ρ = entropyApprox s ρ - mass s ρ.coefficients * Real.log (mass s ρ.coefficients) := by
  simp only [rawApprox, rawEntropy, entropyApprox, entropyRaw, trace_compress]
  ring

private theorem entropyApprox_le_raw (s : Finset I) (ρ : State I) : entropyApprox s ρ ≤ rawApprox s ρ := by
  rw [rawApprox_eq]
  have hm := mass_le_one ρ s
  have hm0 : 0 ≤ mass s ρ.coefficients := Finset.sum_nonneg fun i _ => diag_nonneg_state ρ i
  have h := mul_nonpos_of_nonneg_of_nonpos hm0 (Real.log_nonpos hm0 hm)
  linarith

private theorem rawApprox_split (ρ : State I) {s u : Finset I} (hsu : s ⊆ u) :
    rawApprox u ρ ≤ rawApprox s ρ + rawApprox (u \ s) ρ := by
  let left : s → u := fun i => ⟨i, hsu i.property⟩
  let right : (u \ s : Finset I) → u := fun i => ⟨i, (Finset.mem_sdiff.mp i.property).1⟩
  let e : s ⊕ (u \ s : Finset I) ≃ u := Equiv.ofBijective (Sum.elim left right) (by
    constructor
    · intro a b h
      cases a with
      | inl i =>
        cases b with
        | inl j => exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : u => x.val) h))
        | inr j => exact False.elim ((Finset.mem_sdiff.mp j.property).2 (congrArg (fun x : u => x.val) h ▸ i.property))
      | inr i =>
        cases b with
        | inl j => exact False.elim ((Finset.mem_sdiff.mp i.property).2 (congrArg (fun x : u => x.val) h ▸ j.property))
        | inr j => exact congrArg Sum.inr (Subtype.ext (congrArg (fun x : u => x.val) h))
    · intro i
      by_cases h : i.val ∈ s
      · exact ⟨Sum.inl ⟨i, h⟩, rfl⟩
      · exact ⟨Sum.inr ⟨i, Finset.mem_sdiff.mpr ⟨i.property, h⟩⟩, rfl⟩)
  let X := compress u ρ.coefficients
  have hX := compression_pos ρ.density.2.1 u
  have h := rawEntropy_blocks (hX.submatrix e)
  rw [rawEntropy_reindex hX.isHermitian] at h
  exact h

private theorem tail_mass_le (ρ : State I) {s u : Finset I} (hsu : s ⊆ u) :
    mass (u \ s) ρ.coefficients ≤ 1 - mass s ρ.coefficients := by
  rw [le_sub_iff_add_le]
  exact (Finset.sum_sdiff hsu).le.trans (mass_le_one ρ u)

/-- Pinching separates a fixed coordinate block from the entropy tail. -/
private theorem entropy_bound (ρ σ : State I) {q t : ℝ} (hq : 0 < q) (hqt : q < t)
    (ht : t < 1) (hZ : spectralPowerTrace σ q < ⊤)
    (hD : stateRelativeEntropyNats ρ σ < ⊤) (s : Finset I) :
    stateEntropyNats ρ ≤ ENNReal.ofReal (rawApprox s ρ +
      (t * (stateRelativeEntropyNats ρ σ).toReal +
        (spectralPowerTrace σ q).toReal * (1 - mass s σ.coefficients) ^ (t - q)) / (1 - t)) := by
  have ht0 := hq.trans hqt
  have hpos : 0 < 1 - t := sub_pos.mpr ht
  let bound : ℝ := (t * (stateRelativeEntropyNats ρ σ).toReal +
    (spectralPowerTrace σ q).toReal * (1 - mass s σ.coefficients) ^ (t - q)) / (1 - t)
  change (⨆ u : Finset I, ENNReal.ofReal (entropyApprox u ρ)) ≤ ENNReal.ofReal (rawApprox s ρ + bound)
  refine iSup_le fun u => ?_
  let v := s ∪ u
  have hsv : s ⊆ v := Finset.subset_union_left
  have huv : u ⊆ v := Finset.subset_union_right
  let w := v \ s
  have hpρ := compression_pos ρ.density.2.1 w
  have hpσ := compression_pos σ.density.2.1 w
  have hd : finiteRelativeEntropy (compress w ρ.coefficients) (compress w σ.coefficients) ≤
      stateRelativeEntropyNats ρ σ := by
    exact le_iSup (fun k : Finset I => finiteRelativeEntropy (compress k ρ.coefficients)
      (compress k σ.coefficients)) w
  have hsupp : IsSupported (compress w ρ.coefficients) (compress w σ.coefficients) := by
    by_contra h
    have hf := hd.trans_lt hD
    simpa [finiteRelativeEntropy, show ¬ _ ≤ _ from h] using hf
  have hrel : relativeApprox σ w ρ ≤ (stateRelativeEntropyNats ρ σ).toReal := by
    rw [← relativeApprox_eq hsupp] at hd
    exact (ENNReal.ofReal_le_iff_le_toReal hD.ne).mp hd
  have hpow := power_tail_bound σ hq hqt hZ w
  have hle := finite_tail_bound hpρ hpσ ht0 ht hsupp
  change (1 - t) * rawApprox w ρ ≤ t * relativeApprox σ w ρ + _ at hle
  have hm := tail_mass_le σ hsv
  have hm0 : 0 ≤ mass w σ.coefficients := Finset.sum_nonneg fun i _ => diag_nonneg_state σ i
  have hzle := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm0 hm (sub_nonneg.mpr hqt.le))
    (ENNReal.toReal_nonneg (a := spectralPowerTrace σ q))
  have htail : rawApprox w ρ ≤ bound := by
    rw [show bound = _ from rfl, le_div_iff₀ hpos, mul_comm]
    exact hle.trans (add_le_add (mul_le_mul_of_nonneg_left hrel ht0.le) (hpow.trans hzle))
  apply ENNReal.ofReal_le_ofReal
  exact (entropyApprox_mono ρ huv).trans ((entropyApprox_le_raw v ρ).trans
    ((rawApprox_split ρ hsv).trans (add_le_add_right htail _)))

private theorem exponent_below (σ : State I) {b : ℝ} (hb : 0 < b)
    (h : decreaseCoefficient σ < ENNReal.ofReal b) :
    ∃ q : ℝ, 0 < q ∧ q < b ∧ spectralPowerTrace σ q < ⊤ := by
  obtain ⟨q, hq⟩ := iInf_lt_iff.mp h
  exact ⟨q, q.property.1, (ENNReal.ofReal_lt_ofReal_iff hb).mp hq, q.property.2⟩


private theorem extended_lsc {ρ σ : ℕ → State I} {a b : State I}
    (ha : Tendsto (fun n => (ρ n).coefficients) atTop (𝓝 a.coefficients))
    (hb : Tendsto (fun n => (σ n).coefficients) atTop (𝓝 b.coefficients)) :
    stateRelativeEntropyNats a b ≤ liminf (fun n => stateRelativeEntropyNats (ρ n) (σ n)) atTop := by
  apply iSup_le
  intro s
  refine (DecreaseFiniteLsc.fre_lsc (fun n => compression_pos (ρ n).density.2.1 s)
    (fun n => compression_pos (σ n).density.2.1 s) (compression_pos a.density.2.1 s)
    (compression_pos b.density.2.1 s) ((compress_continuous s).continuousAt.tendsto.comp ha)
    ((compress_continuous s).continuousAt.tendsto.comp hb)).trans ?_
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  exact le_iSup (fun u : Finset I => finiteRelativeEntropy (compress u (ρ n).coefficients)
    (compress u (σ n).coefficients)) s

private theorem capacity_compact [Countable I] [Nonempty I] {A : Set (State I)}
    (hc : IsClosed A) (hf : setChiCapacity A < ⊤) : IsCompact A := by
  have he : (⋃ _ : ℕ, A) = A := Set.iUnion_const A
  simpa only [he, hc.closure_eq] using increasing_union_relatively_compact (fun _ => A)
    (fun _ => Set.Subset.rfl) (setChiCapacity A) hf (fun _ => le_rfl)

private theorem hull_eq {A : Set (State I)} (hK : IsCompact A) (hv : CoefficientConvexStates A) :
    stateClosedConvexHull A = A := by
  classical
  have hi := (hK.image coeff_continuous).isClosed
  ext ρ
  constructor
  · intro hρ
    have h := traceClosure_subset_closure hρ
    rw [hv.convexHull_eq, hi.closure_eq] at h
    obtain ⟨τ, hτ, he⟩ := h
    have hh : τ = ρ := by cases τ; cases ρ; cases he; rfl
    rwa [← hh]
  · intro hρ ε he
    exact ⟨ρ.coefficients, subset_convexHull ℝ _ ⟨ρ, hρ, rfl⟩,
      by simpa [traceSize_zero] using ENNReal.ofReal_pos.mpr he⟩

/-- The compact closed convex set attains the information-radius infimum. -/
private theorem center_mem [Countable I] [Nonempty I] {A : Set (State I)}
    (hA : A.Nonempty) (hK : IsCompact A) (hh : stateClosedConvexHull A = A)
    (hC : setChiCapacity A < ⊤) : ∃ σ ∈ A, RadiusCenter A σ := by
  have hs : {s : State I | CommonChannelInvariant (∅ : Set (StateChannel I I)) s ∧
      s ∈ stateClosedConvexHull A} = A := by ext s; simp [CommonChannelInvariant, hh]
  have hrad : setChiCapacity A = ⨅ σ : A, radius A σ.val := by
    have h := (invariant_information_radius A hA (∅ : Set (StateChannel I I)) (Set.empty_subset _)).1
    change setChiCapacity A = (⨅ s : ({s : State I | CommonChannelInvariant ∅ s ∧
      s ∈ stateClosedConvexHull A} : Set (State I)), radius A s.val) at h
    rw [hs] at h
    exact h
  let b (n : ℕ) := ENNReal.ofReal ((setChiCapacity A).toReal + 1 / ((n : ℝ) + 1))
  have hb (n : ℕ) : setChiCapacity A < b n := by
    exact (ENNReal.lt_ofReal_iff_toReal_lt hC.ne).mpr (lt_add_of_pos_right _ (by positivity))
  have hb_lim : Tendsto b atTop (𝓝 (setChiCapacity A)) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (setChiCapacity A).toReal)).add tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa [b, ENNReal.ofReal_toReal hC.ne] using h
  have hseq (n : ℕ) : ∃ σ : A, radius A σ.val < b n := iInf_lt_iff.mp ((hrad ▸ hb n))
  choose u hu using hseq
  have hk := hK.image coeff_continuous
  let : FirstCountableTopology (Matrix I I ℂ) := inferInstanceAs (FirstCountableTopology (I → I → ℂ))
  obtain ⟨X, ⟨σ, hσ, rfl⟩, k, hmono, ht⟩ := hk.tendsto_subseq (x := fun n => (u n).val.coefficients)
    (fun n => ⟨(u n).val, (u n).property, rfl⟩)
  refine ⟨σ, hσ, fun ρ hρ => ?_⟩
  have hlsc := extended_lsc (ρ := fun _ => ρ) (σ := fun n => (u (k n)).val) tendsto_const_nhds ht
  refine hlsc.trans ((liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans_eq
    (hb_lim.comp hmono.tendsto_atTop).liminf_eq)
  exact (le_iSup (fun a : A => stateRelativeEntropyNats a.val (u (k n)).val) ⟨ρ,hρ⟩).trans (hu (k n)).le

private def trD {F : Type} [Fintype F] [DecidableEq F] (X Y : Matrix F F ℂ) := relativeRaw X Y

private theorem trD_nonneg {F : Type} [Fintype F] [DecidableEq F] {X Y : Matrix F F ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (h : IsSupported X Y) : 0 ≤ trD X Y :=
  relativeRaw_nonneg hX hY h

private theorem klein_sc (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : b = 0 → a = 0) :
    0 ≤ a * Real.log a - a * Real.log b + b - a := by
  have h := scaledLogLower a b 1 ha hb zero_lt_one hz
  simp only [Real.log_one, zero_mul, one_mul, zero_sub, mul_sub] at h
  linarith

private theorem klein_strict {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : b = 0 → a = 0)
    (hne : a ≠ b) : 0 < a * Real.log a - a * Real.log b + b - a := by
  have hb' : 0 < b := lt_of_le_of_ne hb (fun h => hne ((h0 h.symm).trans h))
  rcases ha.eq_or_lt with h | ha
  · subst a
    simpa using hb'
  have hd : b / a ≠ 1 := by
    rw [ne_eq, div_eq_iff ha.ne', one_mul]
    exact hne.symm
  have hh := Real.log_lt_sub_one_of_pos (div_pos hb' ha) hd
  rw [Real.log_div hb'.ne' ha.ne'] at hh
  have ht := mul_lt_mul_of_pos_left hh ha
  rw [mul_sub a (b / a) 1, mul_comm a (b / a), div_mul_cancel₀ _ ha.ne', mul_one] at ht
  linarith

private theorem finiteD_eq_zero_imp {F : Type} [Fintype F] [DecidableEq F] {X Y : Matrix F F ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hzero : finiteRelativeEntropy X Y = 0) : X = Y := by
  have hK : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
    by_contra h
    simp [finiteRelativeEntropy, h] at hzero
  have hD : trD X Y = 0 := by
    exact le_antisymm (ENNReal.ofReal_le_ofReal_iff (p := trD X Y) (q := 0) le_rfl |>.mp (by
      simpa only [finiteRelativeEntropy, if_pos hK, trD, relativeRaw, ENNReal.ofReal_zero] using hzero.le)) (trD_nonneg hX hY hK)
  let U : Matrix F F ℂ := hX.isHermitian.eigenvectorUnitary
  let V : Matrix F F ℂ := hY.isHermitian.eigenvectorUnitary
  let x := hX.isHermitian.eigenvalues
  let y := hY.isHermitian.eigenvalues
  let C := star U * V
  let w (i j : F) := Complex.normSq (C i j)
  have hU : U ∈ unitary (Matrix F F ℂ) := hX.isHermitian.eigenvectorUnitary.2
  have hV : V ∈ unitary (Matrix F F ℂ) := hY.isHermitian.eigenvectorUnitary.2
  have hC : C ∈ unitary (Matrix F F ℂ) := (unitary _).mul_mem (Unitary.star_mem hU) hV
  have eqX : X = U * diagonal (RCLike.ofReal ∘ x) * star U := hX.isHermitian.spectral_theorem
  have eqY : Y = V * diagonal (RCLike.ofReal ∘ y) * star V := hY.isHermitian.spectral_theorem
  have hrow i : ∑ j, w i j = 1 := row_normSq hC i
  have hcol j : ∑ i, w i j = 1 := col_normSq hC j
  have rotate : DecreaseFiniteLsc.W X Y hY.isHermitian = star C * diagonal (RCLike.ofReal ∘ x) * C := by
    unfold DecreaseFiniteLsc.W
    change star V * X * V = _
    calc
      star V * X * V = star V * (U * diagonal (RCLike.ofReal ∘ x) * star U) * V := by rw [← eqX]
      _ = _ := by simp only [C, star_mul, star_star, mul_assoc]
  have hdiag j : (DecreaseFiniteLsc.W X Y hY.isHermitian j j).re = ∑ i, x i * w i j := by
    rw [rotate, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    change ((starRingEnd ℂ (C i j) * (x i : ℂ)) * C i j).re = _
    rw [mul_comm _ (x i : ℂ), mul_assoc, mul_comm _ (C i j), Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hek i j (h : w i j ≠ 0) (hj : y j = 0) : x i = 0 := by
    have hz := (DecreaseFiniteLsc.ker_iff X Y hX hY.isHermitian).mp hK j hj
    have hd := hdiag j
    rw [hz, Complex.zero_re] at hd
    have hn k : 0 ≤ x k * w k j := mul_nonneg (hX.eigenvalues_nonneg k) (Complex.normSq_nonneg _)
    have ht := Finset.single_le_sum (f := fun k => x k * w k j) (fun k _ => hn k) (Finset.mem_univ i)
    rw [← hd] at ht
    exact (mul_eq_zero.mp (ht.antisymm (hn i))).resolve_right h
  have trX : X.trace.re = ∑ i, x i := by
    simpa [Complex.re_sum, x, Function.comp_def] using congrArg Complex.re hX.isHermitian.trace_eq_sum_eigenvalues
  have trY : Y.trace.re = ∑ j, y j := by
    simpa [Complex.re_sum, y, Function.comp_def] using congrArg Complex.re hY.isHermitian.trace_eq_sum_eigenvalues
  have hlogX : (X * cfc Real.log X).trace.re = ∑ i, x i * Real.log (x i) := by
    rw [DecreaseFiniteLsc.re_tr_mul_cfc X X hX.isHermitian, DecreaseFiniteLsc.W, DecreaseFiniteLsc.Ustar_B_U X hX.isHermitian]
    simp [x, Function.comp_def]
  let term (i j : F) := (x i * Real.log (x i) - x i * Real.log (y j) + y j - x i) * w i j
  have hterm (i j : F) : 0 ≤ term i j := by
    by_cases hw : w i j = 0
    · simp [term, hw]
    exact mul_nonneg (klein_sc _ _ (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg j) (hek i j hw))
      (Complex.normSq_nonneg _)
  have row (g : F → ℝ) : (∑ j, ∑ i, g i * w i j) = ∑ i, g i := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, mul_one]
  have col (g : F → ℝ) : (∑ j, ∑ i, g j * w i j) = ∑ j, g j := by
    simp_rw [← Finset.mul_sum, hcol, mul_one]
  have hsum : (∑ j, ∑ i, term i j) = 0 := by
    rw [← hD, trD, relativeRaw, DecreaseFiniteLsc.fre_val, hlogX, DecreaseFiniteLsc.re_tr_mul_cfc X Y hY.isHermitian, trX, trY]
    simp only [term, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [row, col, row]
    simp_rw [hdiag, Finset.sum_mul]
    simpa only [mul_right_comm, y]
  have hxy (i j : F) : x i = y j ∨ C i j = 0 := by
    by_cases hw : w i j = 0
    · exact Or.inr (Complex.normSq_eq_zero.mp hw)
    by_contra! h
    have hp := mul_pos (klein_strict (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg j) (hek i j hw) h.1)
      ((Complex.normSq_nonneg _).lt_of_ne (Ne.symm hw))
    have hs₁ := Finset.single_le_sum (f := fun i => term i j) (fun i _ => hterm i j) (Finset.mem_univ i)
    have hs₂ := Finset.single_le_sum (f := fun j => ∑ i, term i j)
      (fun j _ => Finset.sum_nonneg fun i _ => hterm i j) (Finset.mem_univ j)
    exact (lt_irrefl (0 : ℝ)) ((hp.trans_le (hs₁.trans hs₂)).trans_eq hsum)
  have hcomm : diagonal (RCLike.ofReal ∘ x) * C = C * diagonal (RCLike.ofReal ∘ y) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases hxy i j with he | h0
    · simp [Function.comp_def, he, mul_comm]
    · simp [h0]
  have hUV : U * C = V := by
    rw [show C = star U * V from rfl, ← mul_assoc, (Unitary.mem_iff.mp hU).2, one_mul]
  have hVU : C * star V = star U := by
    rw [show C = star U * V from rfl, mul_assoc, (Unitary.mem_iff.mp hV).2, mul_one]
  calc
    X = U * diagonal (RCLike.ofReal ∘ x) * (C * star V) := by rw [hVU]; exact eqX
    _ = U * (diagonal (RCLike.ofReal ∘ x) * C) * star V := by simp only [mul_assoc]
    _ = Y := by rw [hcomm, ← mul_assoc U, hUV]; exact eqY.symm

private theorem rel_zero_imp {ρ σ : State I} (h : stateRelativeEntropyNats ρ σ = 0) :
    ρ.coefficients = σ.coefficients := by
  ext i j
  let s : Finset I := {i,j}
  have h₀ : finiteRelativeEntropy (compress s ρ.coefficients) (compress s σ.coefficients) = 0 := by
    apply le_antisymm _ bot_le
    change _ ≤ (0 : ℝ≥0∞)
    rw [← h]
    exact le_iSup (fun u : Finset I => finiteRelativeEntropy (compress u ρ.coefficients)
      (compress u σ.coefficients)) s
  have hE := finiteD_eq_zero_imp (compression_pos ρ.density.2.1 s) (compression_pos σ.density.2.1 s) h₀
  exact congrFun (congrFun hE ⟨i, by simp [s]⟩) ⟨j, by simp [s]⟩

private theorem relative_tendsto_coeff [Countable I] {A : Set (State I)} (hK : IsCompact A)
    {σ : State I} {u : ℕ → State I} (hu : ∀ n, u n ∈ A) (hD : HConverges u σ) :
    Tendsto (fun n => (u n).coefficients) atTop (𝓝 σ.coefficients) := by
  classical
  let v := fun n => (u n).coefficients
  change Tendsto v atTop _
  rw [tendsto_def]
  intro U hU
  by_contra hmiss
  change ¬ (∀ᶠ n in atTop, v n ∈ U) at hmiss
  obtain ⟨V, hVU, hVo, hV⟩ := mem_nhds_iff.mp hU
  have hfrequent : ∃ᶠ n in atTop, v n ∉ U := by
    simpa only [Filter.Frequently, not_not] using hmiss
  have hV' : ∃ᶠ n in atTop, v n ∈ State.coefficients '' A ∩ Vᶜ := by
    refine (Frequently.and_eventually hfrequent
      (Eventually.of_forall fun n => show v n ∈ State.coefficients '' A from ⟨u n, hu n, rfl⟩)).mono ?_
    exact fun n hn => ⟨hn.2, fun hm => hn.1 (hVU hm)⟩
  have hk := (hK.image coeff_continuous).inter_right hVo.isClosed_compl
  let : FirstCountableTopology (Matrix I I ℂ) := inferInstanceAs (FirstCountableTopology (I → I → ℂ))
  obtain ⟨_, ⟨⟨ρ, _, rfl⟩, hρV⟩, k, hmono, hlim⟩ := hk.tendsto_subseq' hV'
  have hlsc := extended_lsc (ρ := u ∘ k) (σ := fun _ => σ) hlim tendsto_const_nhds
  have hD' : Tendsto (fun n => stateRelativeEntropyNats (u (k n)) σ) atTop (𝓝 0) :=
    hD.comp hmono.tendsto_atTop
  have hρ : stateRelativeEntropyNats ρ σ = 0 := le_antisymm (hlsc.trans_eq hD'.liminf_eq) bot_le
  exact hρV ((rel_zero_imp hρ).symm ▸ hV)


private theorem entropy_approx_at {J : Type} {l : Filter J} {u : J → State I} {ρ : State I}
    (hu : Tendsto (fun n => (u n).coefficients) l (𝓝 ρ.coefficients)) (s : Finset I) :
    Tendsto (fun n => entropyApprox s (u n)) l (𝓝 (entropyApprox s ρ)) ∧
      Tendsto (fun n => rawApprox s (u n)) l (𝓝 (rawApprox s ρ)) := by
  have hp (τ : State I) := compression_pos τ.density.2.1 s
  have ht := finiteEntropy_tendsto (.of_forall fun n => hp (u n))
    ((compress_continuous s).continuousAt.tendsto.comp hu)
  have he (τ : State I) : QAlgorithms.Papers.Independent.Frontier18.P01.finiteEntropy
      (compress s τ.coefficients) = ENNReal.ofReal (entropyApprox s τ) :=
    (finiteEntropy_eq (hp τ)).symm
  simp_rw [he] at ht
  have h₁ : Tendsto (fun n => entropyApprox s (u n)) l (𝓝 (entropyApprox s ρ)) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (entropyApprox_nonneg s _)] using
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp ht
  have hm : Tendsto (fun n => mass s (u n).coefficients) l (𝓝 (mass s ρ.coefficients)) := by
    have ht' := (Complex.continuous_re.comp (compress_continuous s).matrix_trace).continuousAt.tendsto.comp hu
    simpa only [Function.comp_def, trace_compress] using ht'
  refine ⟨h₁, ?_⟩
  simpa only [rawApprox_eq, Function.comp_apply] using h₁.sub (Real.continuous_mul_log.continuousAt.tendsto.comp hm)

private theorem approximants_atTop (ρ : State I) (hH : stateEntropyNats ρ < ⊤) :
    Tendsto (entropyApprox · ρ) atTop (𝓝 (stateEntropyNats ρ).toReal) ∧
      Tendsto (rawApprox · ρ) atTop (𝓝 (stateEntropyNats ρ).toReal) := by
  have h := (ENNReal.tendsto_toReal hH.ne).comp (entropyApprox_tendsto ρ)
  have h₁ : Tendsto (entropyApprox · ρ) atTop (𝓝 (stateEntropyNats ρ).toReal) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (entropyApprox_nonneg _ ρ)] using h
  refine ⟨h₁, ?_⟩
  simpa only [Function.comp_def, Real.log_one, mul_zero, sub_zero, rawApprox_eq] using
    h₁.sub (Real.continuous_mul_log.continuousAt.tendsto.comp (mass_tendsto ρ))

private theorem partition_tail_tendsto (σ : State I) (q t : ℝ) (hqt : q < t) :
    Tendsto (fun s : Finset I => (spectralPowerTrace σ q).toReal *
      (1 - mass s σ.coefficients) ^ (t - q) / (1 - t)) atTop (𝓝 0) := by
  have hh : Tendsto (fun s : Finset I => 1 - mass s σ.coefficients) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (mass_tendsto σ)
  have hh' := (Real.continuousAt_rpow_const 0 (t - q) (Or.inr (sub_nonneg.mpr hqt.le))).tendsto.comp hh
  simpa only [Function.comp_def, Real.zero_rpow (sub_ne_zero.mpr hqt.ne'), mul_zero, zero_div] using
    (hh'.const_mul (spectralPowerTrace σ q).toReal).div_const (1 - t)

private theorem entropy_of_relative_bound {A : Set (State I)} {σ : State I}
    (hC : setChiCapacity A < ⊤) (hcen : RadiusCenter A σ) (hdc : decreaseCoefficient σ < 1) :
    entropySup A < ⊤ := by
  obtain ⟨q, hq, hq1, hZ⟩ := exponent_below σ (b := 1) zero_lt_one (by simpa using hdc)
  let t := (q + 1) / 2
  have hqt : q < t := by dsimp [t]; linarith
  have ht : t < 1 := by dsimp [t]; linarith
  let B := (t * (setChiCapacity A).toReal + (spectralPowerTrace σ q).toReal) / (1 - t)
  refine lt_of_le_of_lt (iSup_le fun ρ : A => ?_) (ENNReal.ofReal_lt_top (r := B))
  have hD := hcen ρ.val ρ.property
  have H := entropy_bound ρ.val σ hq hqt ht hZ (hD.trans_lt hC) ∅
  have he : rawApprox (∅ : Finset I) ρ.val = 0 := by simp [rawApprox, rawEntropy, Matrix.trace]
  rw [he, zero_add, mass, Finset.sum_empty, sub_zero, Real.one_rpow, mul_one] at H
  apply H.trans (ENNReal.ofReal_le_ofReal _)
  exact div_le_div_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hC.ne hD) (hq.trans hqt).le) _)
    (sub_nonneg.mpr ht.le)

private theorem entropy_finite_of_sup {A : Set (State I)} (h : entropySup A < ⊤)
    {ρ : State I} (hρ : ρ ∈ A) : stateEntropyNats ρ < ⊤ :=
  (le_iSup (fun x : A => stateEntropyNats x.val) ⟨ρ, hρ⟩).trans_lt h

/-- The tail estimate yields convergence when the weighted radius term can be made small. -/
private theorem entropy_limit {J : Type} {l : Filter J} {u : J → State I} {ρ σ : State I}
    (hu : Tendsto (fun n => (u n).coefficients) l (𝓝 ρ.coefficients))
    (hH : stateEntropyNats ρ < ⊤) (hHu : ∀ᶠ n in l, stateEntropyNats (u n) < ⊤)
    (hDu : ∀ᶠ n in l, stateRelativeEntropyNats (u n) σ < ⊤)
    (hexp : ∀ ε > (0 : ℝ), ∃ q t : ℝ, 0 < q ∧ q < t ∧ t < 1 ∧
      spectralPowerTrace σ q < ⊤ ∧
      ∀ᶠ n in l, t * (stateRelativeEntropyNats (u n) σ).toReal / (1 - t) < ε) :
    Tendsto (fun n => stateEntropyNats (u n)) l (𝓝 (stateEntropyNats ρ)) := by
  have ht : Tendsto (fun n => (stateEntropyNats (u n)).toReal) l (𝓝 (stateEntropyNats ρ).toReal) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨s, hs⟩ := ((approximants_atTop ρ hH).1.eventually_const_lt ha).exists
      filter_upwards [(entropy_approx_at hu s).1.eventually_const_lt hs, hHu] with n hn hfin
      exact hn.trans_le ((ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp
        (le_iSup (fun v : Finset I => ENNReal.ofReal (entropyApprox v (u n))) s))
    · intro a ha
      let ε := (a - (stateEntropyNats ρ).toReal) / 4
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨q, t, hq, hqt, ht, hZ, hD⟩ := hexp ε hε
      have hh := (approximants_atTop ρ hH).2.eventually_lt_const
        (lt_add_of_pos_right _ hε)
      obtain ⟨s, hsH, hsZ⟩ := (hh.and ((partition_tail_tendsto σ q t hqt).eventually_lt_const hε)).exists
      have hconst : rawApprox s ρ < (stateEntropyNats ρ).toReal + 2 * ε := by linarith
      filter_upwards [(entropy_approx_at hu s).2.eventually_lt_const hconst, hD, hDu] with n hn hd hdFin
      have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (entropy_bound (u n) σ hq hqt ht hZ hdFin s)
      rw [ENNReal.toReal_ofReal', add_div] at he
      have hsum : rawApprox s (u n) + (t * (stateRelativeEntropyNats (u n) σ).toReal / (1 - t) +
          (spectralPowerTrace σ q).toReal * (1 - mass s σ.coefficients) ^ (t - q) / (1 - t)) < a := by
        dsimp [ε] at *
        linarith
      exact he.trans_lt (max_lt hsum (ENNReal.toReal_nonneg.trans_lt ha))
  have h := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_toReal hH.ne] at h
  exact h.congr' (hHu.mono fun n hn => ENNReal.ofReal_toReal hn.ne)

private theorem regularity_of_decrease [Countable I] {A : Set (State I)} {σ : State I}
    (hK : IsCompact A) (hh : stateClosedConvexHull A = A) (hσ : σ ∈ A)
    (hC : setChiCapacity A < ⊤) (hcen : RadiusCenter A σ) (hdc : decreaseCoefficient σ < 1)
    (hH : entropySup A < ⊤) : RegularityOne A σ := by
  obtain ⟨q, hq, hq1, hZ⟩ := exponent_below σ (b := 1) zero_lt_one (by simpa using hdc)
  let t := (q + 1) / 2
  have hqt : q < t := by dsimp [t]; linarith
  have ht : t < 1 := by dsimp [t]; linarith
  refine ⟨entropy_finite_of_sup hH hσ, fun u hu hD => ?_⟩
  rw [hh] at hu
  have hcoef := relative_tendsto_coeff hK hu hD
  have hlim : Tendsto (fun n => (stateRelativeEntropyNats (u n) σ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hD
  refine entropy_limit hcoef (entropy_finite_of_sup hH hσ)
    (.of_forall fun n => entropy_finite_of_sup hH (hu n))
    (.of_forall fun n => (hcen (u n) (hu n)).trans_lt hC) (fun ε hε => ?_)
  refine ⟨q, t, hq, hqt, ht, hZ, ?_⟩
  have h := (hlim.const_mul t).div_const (1 - t)
  simpa only [mul_zero, zero_div] using (h.eventually_lt_const (show t * 0 / (1 - t) < ε by simpa using hε))

private theorem continuous_of_zero_decrease {A : Set (State I)} {σ : State I}
    (hC : setChiCapacity A < ⊤) (hcen : RadiusCenter A σ) (hdc : decreaseCoefficient σ = 0) :
    FiniteContinuousOn stateEntropyNats A := by
  have hH := entropy_of_relative_bound hC hcen (by simpa [hdc])
  refine ⟨fun ρ hρ => entropy_finite_of_sup hH hρ, fun ρ hρ => ?_⟩
  have hm : ∀ᶠ x in 𝓝[A] ρ, x ∈ A := self_mem_nhdsWithin
  refine entropy_limit (u := id) (coeff_continuous.continuousAt.continuousWithinAt)
    (entropy_finite_of_sup hH hρ)
    (hm.mono fun x hx => entropy_finite_of_sup hH hx)
    (hm.mono fun x hx => (hcen x hx).trans_lt hC) ?_
  intro ε hε
  let C := (setChiCapacity A).toReal
  let t := min (1/2) (ε / (4 * (C + 1)))
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have hth : t ≤ 1/2 := min_le_left _ _
  have ht : t < 1 := by linarith
  obtain ⟨q, hq, hqt, hZ⟩ := exponent_below σ ht0 (by simp [hdc, ENNReal.ofReal_pos.mpr ht0])
  refine ⟨q, t, hq, hqt, ht, hZ, hm.mono fun x hx => ?_⟩
  rw [div_lt_iff₀ (sub_pos.mpr ht)]
  have hCt : t * (C + 1) ≤ ε / 4 := by
    have ht' : t ≤ (ε / 4) / (C + 1) := by
      rw [div_div]
      exact min_le_right _ _
    exact (le_div_iff₀ (by positivity)).mp ht'
  have hD := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hC.ne (hcen x hx)) ht0.le
  change t * (stateRelativeEntropyNats x σ).toReal ≤ t * C at hD
  change t * (stateRelativeEntropyNats x σ).toReal < ε * (1 - t)
  nlinarith only [hCt, hD, ht0, hε,
    mul_nonneg hε.le (show 0 ≤ 1/2 - t by linarith)]

end DecreaseEntropy

open QAlgorithms.Papers.Independent.Gap48.P18

/-- Corollary 6 of Shirokov, arXiv:quant-ph/0510073v2. -/
theorem solution {I : Type} [Countable I] [Nonempty I] (A : Set (State I)) (hA : A.Nonempty)
    (hclosed : IsClosed A) (hconvex : CoefficientConvexStates A) (hfinite : setChiCapacity A < ⊤) :
    ((∀ rho ∈ A, decreaseCoefficient rho < 1) → ChiRegular A ∧ entropySup A < ⊤) ∧
      ((∀ rho ∈ A, decreaseCoefficient rho = 0) → FiniteContinuousOn stateEntropyNats A) := by
  have hK := DecreaseEntropy.capacity_compact hclosed hfinite
  have hh := DecreaseEntropy.hull_eq hK hconvex
  obtain ⟨σ, hσ, hcen⟩ := DecreaseEntropy.center_mem hA hK hh hfinite
  constructor
  · intro hdc
    have hH := DecreaseEntropy.entropy_of_relative_bound hfinite hcen (hdc σ hσ)
    exact ⟨⟨hA, hfinite, σ, hcen, Or.inl
      (DecreaseEntropy.regularity_of_decrease hK hh hσ hfinite hcen (hdc σ hσ) hH)⟩, hH⟩
  · intro hdc
    exact DecreaseEntropy.continuous_of_zero_decrease hfinite hcen (hdc σ hσ)

end
