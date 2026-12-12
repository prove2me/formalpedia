-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P60.iid_stein
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T11:02:09.191706+00:00
-- url     : https://prove2.me/submissions/6e34f791-7f66-40c9-a608-88f882698ccb

import Definitions.hex_41.hex_28.Def_QAlgorithms_Papers_Independent_Information100_P60
import Theorems.hex_24.hex_80.Thm_QAlgorithms_Papers_Independent_Intakenext100_P45_traceInequality
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Matrix
open Filter Topology
open scoped Matrix ComplexConjugate MatrixOrder ComplexOrder ENNReal

set_option linter.unusedSectionVars false

namespace IidStein


attribute [local instance] Classical.propDecidable Classical.decEq

-- Channel output and compactness lemmas adapted from the verified proof of
-- Information100.P60.zero_iff_simulation.
section outT
variable {r a b : ℕ}

abbrev RegT (U : Type*) (r a : ℕ) := (U → Fin r) × (U → Fin a)
def ker (Φ : Superop (Fin a) (Fin b)) (u u' : Fin a) (v v' : Fin b) : ℂ :=
  Φ (Matrix.single u u' 1) v v'

def outT (U : Type*) [Fintype U] [DecidableEq U] (Φ : Superop (Fin a) (Fin b)) (X : Mat (RegT U r a)) :
    Mat (RegT U r b) :=
  Matrix.of fun p q => ∑ x : U → Fin a, ∑ x' : U → Fin a,
    X (p.1, x) (q.1, x') * ∏ u, ker Φ (x u) (x' u) (p.2 u) (q.2 u)

lemma output_eq {k : ℕ} (Φ : Maps a b) (X : Mat (Reg r a k)) :
    output r k Φ X = outT (Fin k) (Φ : Superop (Fin a) (Fin b)) X := rfl

variable {U : Type*} [Fintype U] [DecidableEq U]

lemma trace_outT (Φ : Superop (Fin a) (Fin b))
    (hΦ : ∀ u u', ∑ v, ker Φ u u' v v = if u = u' then 1 else 0)
    (X : Mat (RegT U r a)) : (outT U Φ X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, outT, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have : ∀ x' : U → Fin a, ∑ y : U → Fin b, ∏ u, ker Φ (x u) (x' u) (y u) (y u) =
      if x = x' then 1 else 0 := by
    intro x'
    rw [← Fintype.prod_sum (fun u j => ker Φ (x u) (x' u) j j)]
    simp only [hΦ, Finset.prod_boole, Finset.mem_univ, funext_iff, forall_const]
  simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma chan_trace {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] {Φ : Superop I K}
    (hΦ : IsChannel Φ) (A : Matrix I I ℂ) : (Φ A).trace = A.trace := by
  obtain ⟨m, E, hE, hΦ⟩ := hΦ
  rw [hΦ, krausApply, Matrix.trace_sum]
  simp_rw [Matrix.trace_mul_comm _ (E _)ᴴ, ← Matrix.mul_assoc]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hE, Matrix.one_mul]

lemma chan_single {Φ : Superop (Fin a) (Fin b)} (hΦ : IsChannel Φ) (u u' : Fin a) :
    ∑ v, ker Φ u u' v v = if u = u' then 1 else 0 := by
  have := chan_trace hΦ (Matrix.single u u' 1)
  simp only [Matrix.trace, Matrix.diag] at this
  simp only [ker, this, Matrix.single_apply]
  by_cases h : u = u'
  · simp [h]
  · simp [h, Ne.symm h]

end outT

/-! tests ignoring a tensor factor -/
section kraus
variable {a b r k m : ℕ}

def ent {m n : Type*} (A : Matrix m n ℂ) (i : m) (j : n) : ℂ := A i j

lemma ker_kraus {Φ : Superop (Fin a) (Fin b)} {E : Fin m → Matrix (Fin b) (Fin a) ℂ}
    (hΦ : ∀ ρ, Φ ρ = krausApply E ρ) (u u' : Fin a) (v v' : Fin b) :
    ker Φ u u' v v' = ∑ j, ent (E j) v u * star (ent (E j) v' u') := by
  simp only [ker, ent, hΦ, krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply,
    Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single u']
  · rw [Finset.sum_eq_single u]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

lemma sum4 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A]
    [DecidableEq C] (a0 : A) (c0 : C) (g : A → B → C → D → ℂ) :
    (∑ x1, ∑ x2, ∑ x3, ∑ x4, if c0 = x3 then (if a0 = x1 then g x1 x2 x3 x4 else 0) else 0) =
      ∑ x2, ∑ x4, g a0 x2 c0 x4 := by
  rw [Finset.sum_eq_single a0 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  refine Finset.sum_congr rfl fun x2 _ => ?_
  rw [Finset.sum_eq_single c0 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

def KJ (E : Fin m → Matrix (Fin b) (Fin a) ℂ) (J : Fin k → Fin m) :
    Matrix (Reg r b k) (Reg r a k) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then ∏ i, ent (E (J i)) (p.2 i) (q.2 i) else 0

lemma conj_apply {I K : Type*} [Fintype K] (A : Matrix I K ℂ) (X : Matrix K K ℂ) (p p' : I) :
    (A * X * Aᴴ) p p' = ∑ q, ∑ q', A p q * X q q' * star (A p' q') := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma out_kraus {Φ : Superop (Fin a) (Fin b)} {E : Fin m → Matrix (Fin b) (Fin a) ℂ}
    (hΦ : ∀ ρ, Φ ρ = krausApply E ρ) (X : Mat (Reg r a k)) :
    outT (Fin k) Φ X = ∑ J : Fin k → Fin m,
      ((KJ (r := r) E J * X : Matrix (Reg r b k) (Reg r a k) ℂ) * (KJ (r := r) E J)ᴴ :
        Matrix (Reg r b k) (Reg r b k) ℂ) := by
  set f : Reg r a k → Reg r a k → ℂ := fun p q => X p q
  have hX : X = Matrix.of f := rfl
  rw [hX]
  refine Matrix.ext fun p p' => ?_
  rw [Matrix.sum_apply]
  conv_rhs => enter [2, J]; rw [conj_apply]
  have st : ∀ (c : Prop) [Decidable c] (z : ℂ), star (if c then z else 0) = if c then star z else 0 :=
    fun c _ z => by split_ifs <;> simp
  simp only [outT, KJ, Matrix.of_apply, ker_kraus hΦ, st, Fintype.sum_prod_type, ite_mul, zero_mul,
    mul_ite, mul_zero]
  simp only [sum4]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_mul_distrib, star_prod]
  ring

lemma out_psd {Φ : Superop (Fin a) (Fin b)} (hΦ : IsChannel Φ) {X : Mat (Reg r a k)}
    (hX : X.PosSemidef) : (outT (Fin k) Φ X).PosSemidef := by
  obtain ⟨m, E, -, hE⟩ := hΦ
  rw [out_kraus hE]
  exact Matrix.posSemidef_sum _ fun J _ => hX.mul_mul_conjTranspose_same _

lemma out_density {Φ : Maps a b} (hΦ : IsChannel (Φ : Superop (Fin a) (Fin b)))
    {X : Mat (Reg r a k)} (hX : IsDensityMatrix X) : IsDensityMatrix (output r k Φ X) := by
  rw [output_eq]
  exact ⟨out_psd hΦ hX.1, by rw [trace_outT _ (chan_single hΦ), hX.2]⟩

end kraus

/-! compactness of the null class -/

section compact
variable {a b : ℕ}

def coord : Maps a b →ₗ[ℂ] (Fin a × Fin a × Fin b × Fin b → ℂ) where
  toFun Φ p := Φ (Matrix.single p.1 p.2.1 1) p.2.2.1 p.2.2.2
  map_add' Φ Ψ := by ext p; simp
  map_smul' c Φ := by ext p; simp

lemma clm_entry' (Ψ : Maps a b) (A : Mat (Fin a)) (y y' : Fin b) :
    Ψ A y y' = ∑ z, ∑ z', A z z' * Ψ (Matrix.single z z' 1) y y' := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  rw [show Matrix.single z z' (A z z') = A z z' • Matrix.single z z' (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul]

lemma coord_inj : (coord : Maps a b →ₗ[ℂ] _).ker = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro Φ hΦ
  ext A y y'
  rw [clm_entry' Φ A y y']
  refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun z' _ => ?_
  have := congrFun hΦ (z, z', y, y')
  simp only [coord, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
  rw [this, mul_zero]

lemma kraus_entry_bound {m : ℕ} {E : Fin m → Matrix (Fin b) (Fin a) ℂ} (hE : IsKrausFamily E)
    (u u' : Fin a) (v v' : Fin b) : ‖∑ j, ent (E j) v u * star (ent (E j) v' u')‖ ≤ 1 := by
  simp only [ent]
  have hcol : ∀ u : Fin a, ∑ j, ∑ w, ‖E j w u‖ ^ 2 = 1 := by
    intro u
    have := congrFun (congrFun hE u) u
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at this
    have h2 : ∀ j w, star (E j w u) * E j w u = ((‖E j w u‖ ^ 2 : ℝ) : ℂ) := fun j w => by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp only [h2] at this
    exact_mod_cast this
  have hle : ∀ u : Fin a, ∀ w : Fin b, ∑ j, ‖E j w u‖ ^ 2 ≤ 1 := by
    intro u w
    rw [← hcol u, Finset.sum_comm]
    exact Finset.single_le_sum (f := fun w => ∑ j, ‖E j w u‖ ^ 2)
      (fun w _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ w)
  calc ‖∑ j, E j v u * star (E j v' u')‖ ≤ ∑ j, ‖E j v u‖ * ‖E j v' u'‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul, norm_star]
    _ ≤ ∑ j, (‖E j v u‖ ^ 2 + ‖E j v' u'‖ ^ 2) / 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        nlinarith [sq_nonneg (‖E j v u‖ - ‖E j v' u'‖)]
    _ ≤ 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        linarith [hle u v, hle u' v']

lemma R_compact {R : Set (Maps a b)} (hR : IsClosed R)
    (hch : ∀ Φ ∈ R, IsChannel (Φ : Superop (Fin a) (Fin b))) : IsCompact R := by
  have hemb := LinearMap.isClosedEmbedding_of_injective (𝕜 := ℂ) (coord_inj (a := a) (b := b))
  have hK : IsCompact (coord '' R) := by
    refine Metric.isCompact_of_isClosed_isBounded (hemb.isClosedMap _ hR) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin a × Fin a × Fin b × Fin b → ℂ)) (r := 1)).subset ?_
    rintro _ ⟨Φ, hΦ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro p
    obtain ⟨m, E, hE, hEq⟩ := hch Φ hΦ
    have := kraus_entry_bound hE p.1 p.2.1 p.2.2.1 p.2.2.2
    rw [← ker_kraus hEq] at this
    exact this
  have := hemb.isCompact_preimage hK
  rwa [Set.preimage_image_eq _ hemb.injective] at this

lemma cont_entry (A : Mat (Fin a)) (y y' : Fin b) : Continuous fun Φ : Maps a b => Φ A y y' := by
  let f : Maps a b →ₗ[ℂ] ℂ :=
    { toFun := fun Φ => Φ A y y', map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
  exact LinearMap.continuous_of_finiteDimensional f

lemma cont_output {r k : ℕ} (X : Mat (Reg r a k)) :
    Continuous fun Φ : Maps a b => output r k Φ X := by
  refine continuous_matrix fun p q => ?_
  simp only [output_eq, outT, Matrix.of_apply, ker]
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun x' _ => ?_
  exact continuous_const.mul (continuous_finsetProd _ fun i _ => cont_entry _ _ _)


end compact

section attainment

open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma density_spectrum {A : Mat I} (hA : IsDensityMatrix A) :
    spectrum ℝ A ⊆ Set.Icc 0 1 := by
  have htrace := hA.1.1.trace_eq_sum_eigenvalues
  have hsum : ∑ i, hA.1.1.eigenvalues i = 1 := by
    have hreal := congrArg Complex.re (htrace.symm.trans hA.2)
    simpa [Complex.re_sum] using hreal
  rw [hA.1.1.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact ⟨hA.1.eigenvalues_nonneg i, hsum ▸
    Finset.single_le_sum (fun j _ => hA.1.eigenvalues_nonneg j) (Finset.mem_univ i)⟩

omit [DecidableEq I] in
private lemma isClosed_supported (sigma : Mat I) :
    IsClosed {rho : Mat I | LinearMap.ker sigma.mulVecLin ≤ LinearMap.ker rho.mulVecLin} := by
  have heq : {rho : Mat I | LinearMap.ker sigma.mulVecLin ≤ LinearMap.ker rho.mulVecLin} =
      ⋂ v : LinearMap.ker sigma.mulVecLin, {rho | rho.mulVec v.1 = 0} := by
    ext rho
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, SetLike.le_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h v
      exact h v.2
    · intro h v hv
      exact h ⟨v, hv⟩
  rw [heq]
  refine isClosed_iInter fun v => isClosed_eq ?_ continuous_const
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem i j).mul continuous_const

private def finiteRelative (sigma rho : Mat I) : ℝ≥0∞ :=
  ENNReal.ofReal (cfc (fun x : ℝ => x * Real.log x) rho - rho * cfc Real.log sigma).trace.re /
    ENNReal.ofReal (Real.log 2)

private lemma continuousOn_finiteRelative (sigma : Mat I) :
    ContinuousOn (finiteRelative sigma) {rho | IsDensityMatrix rho} := by
  have hcfc : ContinuousOn (cfc (fun x : ℝ => x * Real.log x))
      {rho : Mat I | IsDensityMatrix rho} :=
    (continuousOn_cfc (Mat I) isCompact_Icc _ Real.continuous_mul_log.continuousOn).mono
      fun _ h => ⟨h.1.1.isSelfAdjoint, density_spectrum h⟩
  have hd : ENNReal.ofReal (Real.log 2) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num)))
  have hmul : Continuous fun rho : Mat I => rho * cfc Real.log sigma :=
    continuous_id.matrix_mul continuous_const
  have htrace : Continuous fun rho : Mat I => rho.trace.re :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact ((ENNReal.continuous_div_const _ hd).comp ENNReal.continuous_ofReal |>.comp htrace).comp_continuousOn
    (hcfc.sub hmul.continuousOn)

private lemma minimum_relative {C : Type*} [TopologicalSpace C] {R : Set C}
    (hne : R.Nonempty) (hc : IsCompact R) {f : C → Mat I} (hf : Continuous f)
    (hden : ∀ x ∈ R, IsDensityMatrix (f x)) {sigma : Mat I} (hsigma : IsDensityMatrix sigma) :
    ∃ x ∈ R, ∀ y ∈ R, relativeBits (f x) sigma ≤ relativeBits (f y) sigma := by
  let S : Set C := R ∩ f ⁻¹' {rho | LinearMap.ker sigma.mulVecLin ≤ LinearMap.ker rho.mulVecLin}
  have hS : IsCompact S := hc.inter_right ((isClosed_supported sigma).preimage hf)
  have heq (x : C) (hx : x ∈ R) :
      relativeBits (f x) sigma = if x ∈ S then finiteRelative sigma (f x) else ⊤ := by
    have hboth : IsDensityMatrix (f x) ∧ IsDensityMatrix sigma := ⟨hden x hx, hsigma⟩
    simp only [relativeBits, dif_pos hboth, QuantumLoss.umegakiEntropy, finiteRelative,
      S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hx, true_and]
    split_ifs
    · rfl
    · exact ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
  by_cases hneS : S.Nonempty
  · have hcont : ContinuousOn (fun x => finiteRelative sigma (f x)) S :=
      (continuousOn_finiteRelative sigma).comp hf.continuousOn fun x hx => hden x hx.1
    obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn hneS hcont
    refine ⟨x, hx.1, fun y hy => ?_⟩
    rw [heq x hx.1, if_pos hx, heq y hy]
    split_ifs with hyS
    · exact hmin hyS
    · exact le_top
  · obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, fun y hy => ?_⟩
    rw [heq x hx, heq y hy, if_neg (fun hxS => hneS ⟨x, hxS⟩),
      if_neg (fun hyS => hneS ⟨y, hyS⟩)]

lemma minimumAttained_of_setting {a b : ℕ} {R : Set (Maps a b)} {N : Maps a b}
    (h : Setting R N) (r k : ℕ) (c : Correlation) : MinimumAttained r R N k c := by
  obtain ⟨_, _, hne, hc, _, hR, hN, _⟩ := h
  intro X hX
  exact minimum_relative hne (R_compact hc hR) (cont_output X)
    (fun Phi hPhi => out_density (hR Phi hPhi) hX.1) (out_density hN hX.1)

end attainment



lemma atError_eventually (p : ℝ → Prop) (hp : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, p ε) :
    ∀ᶠ ε in 𝓝[Set.Ioo (0 : ℝ) 1] 0, p ε :=
  eventually_mem_nhdsWithin.mono hp

lemma errorFilter_neBot : NeBot (𝓝[Set.Ioo (0 : ℝ) 1] 0) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  norm_num

lemma stein_of_bounds {g : ℕ → ℝ → ℝ≥0∞} {D : ℝ≥0∞}
    (lower : ∀ u < D, ∀ᶠ ε in 𝓝[Set.Ioo (0 : ℝ) 1] 0,
      ∀ᶠ n in atTop, u ≤ g n ε)
    (upper : ∀ u > D, ∀ᶠ ε in 𝓝[Set.Ioo (0 : ℝ) 1] 0,
      ∀ᶠ n in atTop, g n ε ≤ u) :
    HasSteinValue g D ∧ operational g = D := by
  have below (ε : ℝ) (u : ℝ≥0∞) (hu : ∀ᶠ n in atTop, u ≤ g n ε) :
      u ≤ liminf (fun n => g n ε) atTop ∧ u ≤ limsup (fun n => g n ε) atTop := by
    have hl : u ≤ liminf (fun n => g n ε) atTop := le_liminf_of_le (h := hu)
    exact ⟨hl, hl.trans (liminf_le_limsup)⟩
  have above (ε : ℝ) (u : ℝ≥0∞) (hu : ∀ᶠ n in atTop, g n ε ≤ u) :
      liminf (fun n => g n ε) atTop ≤ u ∧ limsup (fun n => g n ε) atTop ≤ u := by
    have hl : limsup (fun n => g n ε) atTop ≤ u := limsup_le_of_le (h := hu)
    exact ⟨(liminf_le_limsup).trans hl, hl⟩
  have hlo (u : ℝ≥0∞) (hu : u < D) :
      ∀ᶠ ε in 𝓝[Set.Ioo (0 : ℝ) 1] 0,
        u < liminf (fun n => g n ε) atTop ∧ u < limsup (fun n => g n ε) atTop := by
    obtain ⟨v, huv, hvD⟩ := exists_between hu
    exact (lower v hvD).mono fun ε h =>
      ⟨huv.trans_le (below ε v h).1, huv.trans_le (below ε v h).2⟩
  have hhi (u : ℝ≥0∞) (hu : D < u) :
      ∀ᶠ ε in 𝓝[Set.Ioo (0 : ℝ) 1] 0,
        liminf (fun n => g n ε) atTop < u ∧ limsup (fun n => g n ε) atTop < u := by
    obtain ⟨v, hDv, hvu⟩ := exists_between hu
    exact (upper v hDv).mono fun ε h =>
      ⟨(above ε v h).1.trans_lt hvu, (above ε v h).2.trans_lt hvu⟩
  have h₁ : Tendsto (fun ε => liminf (fun n => g n ε) atTop) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 D) :=
    tendsto_order.2 ⟨fun u hu => (hlo u hu).mono fun _ h => h.1,
      fun u hu => (hhi u hu).mono fun _ h => h.1⟩
  have h₂ : Tendsto (fun ε => limsup (fun n => g n ε) atTop) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 D) :=
    tendsto_order.2 ⟨fun u hu => (hlo u hu).mono fun _ h => h.2,
      fun u hu => (hhi u hu).mono fun _ h => h.2⟩
  let _ := errorFilter_neBot
  exact ⟨⟨h₁, h₂⟩, h₁.liminf_eq⟩

end IidStein

namespace IidSteinSpectrum

-- Spectral and tensor lemmas build on the parallel product-block development.


attribute [local instance] Classical.propDecidable Classical.decEq

section Tensor

variable {V I J : Type*} [Fintype V] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The entrywise tensor construction in a chosen indexing of the tensor register. -/
private def matTensor (e : J ≃ (V → I)) (A : V → Mat I) : Mat J :=
  Matrix.of fun x y => ∏ i, A i (e x i) (e y i)

private theorem mul_matTensor (e : J ≃ (V → I)) (A B : V → Mat I) :
    matTensor e A * matTensor e B = matTensor e (fun i => A i * B i) := by
  ext x z
  simp only [matTensor, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  trans ∑ y : V → I, ∏ i, A i (e x i) (y i) * B i (y i) (e z i)
  · exact e.sum_comp (fun y => ∏ i, A i (e x i) (y i) * B i (y i) (e z i))
  · exact (Fintype.prod_sum (fun i j => A i (e x i) j * B i j (e z i))).symm

private theorem star_matTensor (e : J ≃ (V → I)) (A : V → Mat I) :
    (matTensor e A)ᴴ = matTensor e (fun i => (A i)ᴴ) := by
  ext x z
  simp [matTensor, Matrix.conjTranspose_apply]

private theorem diag_matTensor (e : J ≃ (V → I)) (a : V → I → ℝ) :
    matTensor e (fun i => diagonal fun x => (a i x : ℂ)) =
      diagonal fun x => ((∏ i, a i (e x i) : ℝ) : ℂ) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [matTensor, Complex.ofReal_prod]
  · have hy : ∃ i, e x i ≠ e y i := by
      by_contra! heq
      exact h (e.injective (funext heq))
    obtain ⟨i, hi⟩ := hy
    simp only [Matrix.diagonal_apply_ne _ h, matTensor, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

private theorem one_matTensor (e : J ≃ (V → I)) : matTensor e (fun _ => (1 : Mat I)) = 1 := by
  simpa [← Matrix.diagonal_one] using diag_matTensor e (fun _ _ => 1)

private theorem trace_matTensor (e : J ≃ (V → I)) (A : V → Mat I) :
    (matTensor e A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, matTensor, Matrix.of_apply]
  rw [Fintype.prod_sum (fun i x => A i x x)]
  exact e.sum_comp (fun x => ∏ i, A i (x i) (x i))

set_option backward.isDefEq.respectTransparency false in
private theorem psdFactor {K : Type*} [Fintype K] {X : Mat K} (hX : X.PosSemidef) :
    ∃ B : Mat K, X = Bᴴ * B := by
  refine ⟨CFC.sqrt X, ?_⟩
  have hs : IsSelfAdjoint (CFC.sqrt X) := (CFC.sqrt_nonneg X).isSelfAdjoint
  rw [← Matrix.star_eq_conjTranspose, hs.star_eq, CFC.sqrt_mul_sqrt_self X hX.nonneg]

private theorem psd_matTensor (e : J ≃ (V → I)) {A : V → Mat I}
    (hA : ∀ i, (A i).PosSemidef) : (matTensor e A).PosSemidef := by
  choose B hB using fun i => psdFactor (hA i)
  have heq : matTensor e A = (matTensor e B)ᴴ * matTensor e B := by
    rw [star_matTensor, mul_matTensor]
    congr 1
    exact funext hB
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem density_matTensor (e : J ≃ (V → I)) {A : V → Mat I}
    (hA : ∀ i, IsDensityMatrix (A i)) : IsDensityMatrix (matTensor e A) :=
  ⟨psd_matTensor e (fun i => (hA i).1), by rw [trace_matTensor]; simp [(hA _).2]⟩

private def tensorUnitary (e : J ≃ (V → I)) (U : V → Matrix.unitaryGroup I ℂ) :
    Matrix.unitaryGroup J ℂ :=
  ⟨matTensor e (fun i => U i), Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, star_matTensor, mul_matTensor, ← one_matTensor e]
    congr 1
    funext i
    exact Matrix.mem_unitaryGroup_iff.mp (U i).2)⟩

end Tensor

section Spectral

open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

private def realDiag (a : I → ℝ) : Mat I := diagonal (fun i => (a i : ℂ))

private def conjU (U : Matrix.unitaryGroup I ℂ) (X : Mat I) : Mat I :=
  (U : Mat I) * X * (U : Mat I)ᴴ

private theorem unitary_left (U : Matrix.unitaryGroup I ℂ) : (U : Mat I)ᴴ * U = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2

private theorem unitary_right (U : Matrix.unitaryGroup I ℂ) : (U : Mat I) * (U : Mat I)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.2

private theorem conjU_psd (U : Matrix.unitaryGroup I ℂ) {X : Mat I} (hX : X.PosSemidef) :
    (conjU U X).PosSemidef := hX.mul_mul_conjTranspose_same _

private theorem diag_psd {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) : (realDiag a).PosSemidef := by
  rw [realDiag, Matrix.posSemidef_diagonal_iff]
  exact fun i => RCLike.ofReal_nonneg.mpr (ha i)

private def diagHom : (I → ℝ) →⋆ₐ[ℝ] Mat I where
  toFun := realDiag
  map_one' := by simp [realDiag, ← Matrix.diagonal_one]
  map_mul' a b := by simp [realDiag, Matrix.diagonal_mul_diagonal, Pi.mul_apply]
  map_zero' := by simp [realDiag]
  map_add' a b := by simp [realDiag, ← Matrix.diagonal_add, Pi.add_apply]
  commutes' r := by
    ext i j
    by_cases h : i = j <;> simp [realDiag, Matrix.diagonal, Matrix.algebraMap_matrix_apply, h]
  map_star' a := by simp [realDiag, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Pi.star_apply]

private theorem cfc_diag (a : I → ℝ) (f : ℝ → ℝ) :
    cfc f (realDiag a) = realDiag (fun i => f (a i)) := by
  let A := realDiag a
  have hA : IsSelfAdjoint A := by
    simp [A, IsSelfAdjoint, realDiag, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  have ha (i : I) : a i ∈ spectrum ℝ A := by
    apply spectrum.of_algebraMap_mem ℂ
    change (a i : ℂ) ∈ spectrum ℂ (diagonal fun j => (a j : ℂ))
    rw [spectrum_diagonal]
    exact ⟨i, rfl⟩
  let ev : C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] (I → ℝ) :=
    { toFun := fun f i => f ⟨a i, ha i⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  let F : C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] Mat I := diagHom.comp ev
  have hF : Continuous F := by
    change Continuous (fun f : C(spectrum ℝ A, ℝ) => realDiag (fun i => f ⟨a i, ha i⟩))
    have hdiag : Continuous (diagHom : (I → ℝ) →⋆ₐ[ℝ] Mat I) := by
      change Continuous (diagHom (I := I)).toAlgHom.toLinearMap
      exact LinearMap.continuous_of_finiteDimensional _
    exact hdiag.comp (continuous_pi fun i => continuous_eval_const (⟨a i, ha i⟩ : spectrum ℝ A))
  rw [cfc_apply f A hA ((Set.toFinite _).continuousOn _),
    cfcHom_eq_of_continuous_of_map_id hA F hF rfl]
  rfl

private theorem cfc_conjDiag (U : Matrix.unitaryGroup I ℂ) (a : I → ℝ) (f : ℝ → ℝ) :
    cfc f (conjU U (realDiag a)) = conjU U (realDiag (fun i => f (a i))) := by
  let F := (Unitary.conjStarAlgAut ℝ (Mat I) U).toStarAlgHom
  have hx : (realDiag a).IsHermitian := by
    simp [realDiag, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  have hy : (conjU U (realDiag a)).IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose _ hx
  rw [← cfc_diag]
  exact (F.map_cfc f (realDiag a) ((Set.toFinite _).continuousOn _) (by
    change Continuous F.toAlgHom.toLinearMap
    exact LinearMap.continuous_of_finiteDimensional _) hx.isSelfAdjoint hy.isSelfAdjoint).symm

private def weightDiag (U : Matrix.unitaryGroup I ℂ) (A : Mat I) (i : I) : ℝ :=
  (((U : Mat I)ᴴ * A * (U : Mat I)) i i).re

private theorem weight_nonneg (U : Matrix.unitaryGroup I ℂ) {A : Mat I} (hA : A.PosSemidef) (i : I) :
    0 ≤ weightDiag U A i :=
  (Complex.nonneg_iff.mp (hA.conjTranspose_mul_mul_same (U : Mat I)).diag_nonneg).1

private theorem weight_sum (U : Matrix.unitaryGroup I ℂ) (A : Mat I) :
    ∑ i, weightDiag U A i = A.trace.re := by
  rw [show ∑ i, weightDiag U A i = (((U : Mat I)ᴴ * A * (U : Mat I)).trace).re by
    exact (map_sum Complex.reCLM _ _).symm]
  rw [Matrix.trace_mul_comm, ← mul_assoc, unitary_right, one_mul]

private theorem trace_conjDiag (U : Matrix.unitaryGroup I ℂ) (A : Mat I) (a : I → ℝ) :
    (A * conjU U (realDiag a)).trace.re = ∑ i, weightDiag U A i * a i := by
  have heq : A * conjU U (realDiag a) = (A * (U : Mat I) * realDiag a) * (U : Mat I)ᴴ := by
    simp only [conjU, mul_assoc]
  rw [heq, Matrix.trace_mul_comm (A * (U : Mat I) * realDiag a) (U : Mat I)ᴴ,
    show (U : Mat I)ᴴ * (A * (U : Mat I) * realDiag a) =
      ((U : Mat I)ᴴ * A * (U : Mat I)) * realDiag a by simp only [mul_assoc]]
  simp [Matrix.trace, Matrix.diag, realDiag, Matrix.mul_diagonal, weightDiag, Complex.mul_re]

private theorem trace_cfc_basis (U : Matrix.unitaryGroup I ℂ) (A : Mat I) (b : I → ℝ) (f : ℝ → ℝ) :
    (A * cfc f (conjU U (realDiag b))).trace.re = ∑ i, weightDiag U A i * f (b i) := by
  rw [cfc_conjDiag, trace_conjDiag]

private lemma weight_self (U : Matrix.unitaryGroup I ℂ) (a : I → ℝ) (i : I) :
    weightDiag U (conjU U (realDiag a)) i = a i := by
  unfold weightDiag conjU
  have h : (U : Mat I)ᴴ * ((U : Mat I) * realDiag a * (U : Mat I)ᴴ) * (U : Mat I) =
      ((U : Mat I)ᴴ * (U : Mat I)) * realDiag a * ((U : Mat I)ᴴ * (U : Mat I)) := by
    noncomm_ring
  rw [h, unitary_left, one_mul, mul_one]
  simp [realDiag]

private lemma kernel_weight (U : Matrix.unitaryGroup I ℂ) (b : I → ℝ) {A : Mat I}
    (hA : A.PosSemidef) :
    LinearMap.ker (conjU U (realDiag b)).mulVecLin ≤ LinearMap.ker A.mulVecLin ↔
      ∀ j, b j = 0 → weightDiag U A j = 0 := by
  let W := (U : Mat I)
  have basis_mul (v : I → ℂ) : (conjU U (realDiag b)) *ᵥ (W *ᵥ v) = W *ᵥ (realDiag b *ᵥ v) := by
    rw [conjU, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec v Wᴴ W,
      unitary_left, Matrix.one_mulVec]
  have w_inv (x : I → ℂ) : W *ᵥ (Wᴴ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, unitary_right, Matrix.one_mulVec]
  have winj : Function.Injective (fun x : I → ℂ => W *ᵥ x) := by
    intro x y h
    have heq := congrArg (fun v => Wᴴ *ᵥ v) h
    simpa [Matrix.mulVec_mulVec, W, unitary_left] using heq
  have weight_coord (j : I) :
      Matrix.vecMul (star (W *ᵥ Pi.single j (1 : ℂ))) A ⬝ᵥ (W *ᵥ Pi.single j (1 : ℂ)) =
        (Wᴴ * A * W) j j := by
    rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    simp
  have hw_eq (j : I) : weightDiag U A j = 0 ↔ A *ᵥ (W *ᵥ Pi.single j (1 : ℂ)) = 0 := by
    have key : (Wᴴ * A * W) j j = (weightDiag U A j : ℂ) := by
      have hp := (hA.conjTranspose_mul_mul_same W).diag_nonneg (i := j)
      exact ((Complex.nonneg_iff.mp hp).2 ▸ Complex.re_add_im _).symm.trans (by simp [weightDiag, W])
    rw [← Complex.ofReal_inj, Complex.ofReal_zero, ← key, ← weight_coord,
      ← Matrix.dotProduct_mulVec]
    exact hA.dotProduct_mulVec_zero_iff _
  change (∀ ⦃x : I → ℂ⦄, x ∈ LinearMap.ker (conjU U (realDiag b)).mulVecLin →
    x ∈ LinearMap.ker A.mulVecLin) ↔ _
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h j hj
    apply (hw_eq j).mpr
    apply h
    rw [basis_mul]
    have hzero : realDiag b *ᵥ Pi.single j (1 : ℂ) = 0 := by
      ext i
      by_cases hi : i = j
      · subst i; simp [realDiag, Matrix.mulVec_diagonal, hj]
      · simp [realDiag, Matrix.mulVec_diagonal, Pi.single_eq_of_ne hi]
    simp [hzero]
  · intro h x hx
    let v := Wᴴ *ᵥ x
    have hx' : realDiag b *ᵥ v = 0 := by
      apply winj
      simpa only [← basis_mul, v, w_inv, Matrix.mulVec_zero] using hx
    have hcol (j : I) : (A * W) *ᵥ Pi.single j (1 : ℂ) = 0 ∨ v j = 0 := by
      by_cases hj : b j = 0
      · exact Or.inl (by rw [← Matrix.mulVec_mulVec]; exact (hw_eq j).mp (h j hj))
      · apply Or.inr
        have := congrFun hx' j
        simp [realDiag, Matrix.mulVec_diagonal, hj] at this
        exact this
    rw [← w_inv x, Matrix.mulVec_mulVec]
    change (A * W) *ᵥ v = 0
    ext i
    apply Finset.sum_eq_zero
    intro j _
    rcases hcol j with hzero | hzero
    · have hj := congrFun hzero i
      simpa using congrArg (fun z : ℂ => z * v j) (by simpa using hj : (A * W) i j = 0)
    · simp [hzero]

end Spectral

section Entropy

variable {I : Type*} [Fintype I] [DecidableEq I]

private def entropyTrace (A B : Mat I) : ℝ :=
  (cfc (fun x : ℝ => x * Real.log x) A - A * cfc Real.log B).trace.re

private theorem cfc_xlog (A : Mat I) (hA : A.IsHermitian) :
    cfc (fun x : ℝ => x * Real.log x) A = A * cfc Real.log A := by
  have hh (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  rw [cfc_mul (fun x : ℝ => x) Real.log A (hh _) (hh _), cfc_id' ℝ A hA.isSelfAdjoint]

private def overlap (U W : Matrix.unitaryGroup I ℂ) (j i : I) : ℝ :=
  Complex.normSq (((W : Mat I)ᴴ * (U : Mat I)) j i)

private lemma overlap_nonneg (U W : Matrix.unitaryGroup I ℂ) (j i : I) :
    0 ≤ overlap U W j i := Complex.normSq_nonneg _

private lemma overlap_col (U W : Matrix.unitaryGroup I ℂ) (i : I) :
    ∑ j, overlap U W j i = 1 := by
  let V := (W : Mat I)ᴴ * (U : Mat I)
  have huv : Vᴴ * V = 1 := by
    dsimp [V]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      mul_assoc, ← mul_assoc (W : Mat I), unitary_right, one_mul, unitary_left]
  have h := congrArg (fun m : Mat I => (m i i).re) huv
  change ∑ j, Complex.normSq (V j i) = 1
  rw [Matrix.mul_apply (M := Vᴴ)] at h
  simpa only [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.re_sum, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using h

private lemma overlap_row (U W : Matrix.unitaryGroup I ℂ) (j : I) :
    ∑ i, overlap U W j i = 1 := by
  let V := (W : Mat I)ᴴ * (U : Mat I)
  have huv : V * Vᴴ = 1 := by
    dsimp [V]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      mul_assoc, ← mul_assoc (U : Mat I), unitary_right, one_mul, unitary_left]
  have h := congrArg (fun m : Mat I => (m j j).re) huv
  change ∑ i, Complex.normSq (V j i) = 1
  rw [Matrix.mul_apply (M := V)] at h
  simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using h

private lemma weight_overlap (U W : Matrix.unitaryGroup I ℂ) (a : I → ℝ) (j : I) :
    weightDiag W (conjU U (realDiag a)) j = ∑ i, overlap U W j i * a i := by
  let V := (W : Mat I)ᴴ * (U : Mat I)
  have heq : (W : Mat I)ᴴ * conjU U (realDiag a) * (W : Mat I) = V * realDiag a * Vᴴ := by
    rw [conjU, show Vᴴ = (U : Mat I)ᴴ * (W : Mat I) by simp [V, Matrix.conjTranspose_mul]]
    dsimp only [V]
    noncomm_ring
  rw [weightDiag, heq, Matrix.mul_apply]
  simp only [realDiag, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.star_def, overlap, V]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_right_comm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma trace_log_weight (U : Matrix.unitaryGroup I ℂ) (a : I → ℝ) (A : Mat I) :
    (A * cfc Real.log (conjU U (realDiag a))).trace.re =
      ∑ i, weightDiag U A i * Real.log (a i) := trace_cfc_basis U A a _

private lemma entropy_spectral (U W : Matrix.unitaryGroup I ℂ) (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    entropyTrace (conjU U (realDiag a)) (conjU W (realDiag b)) =
      ∑ j, ∑ i, (overlap U W j i * a i) * (Real.log (a i) - Real.log (b j)) := by
  let A := conjU U (realDiag a)
  unfold entropyTrace
  rw [Matrix.trace_sub, Complex.sub_re, cfc_xlog A (conjU_psd U (diag_psd ha)).isHermitian,
    trace_log_weight, trace_log_weight]
  dsimp only [A]
  simp only [weight_self, weight_overlap, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun j i => overlap U W j i * a i * Real.log (a i))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_assoc (overlap U W _ i)]
  rw [← Finset.sum_mul, overlap_col, one_mul]

end Entropy

section TensorEntropy

variable {V I J : Type*} [Fintype V] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private lemma tensor_conjDiag (e : J ≃ (V → I)) (U : V → Matrix.unitaryGroup I ℂ) (a : V → I → ℝ) :
    matTensor e (fun i => conjU (U i) (realDiag (a i))) =
      conjU (tensorUnitary e U) (realDiag (fun x => ∏ i, a i (e x i))) := by
  unfold conjU
  change _ = matTensor e (fun i => U i) * realDiag (fun x => ∏ i, a i (e x i)) *
    (matTensor e (fun i => U i))ᴴ
  rw [show realDiag (fun x => ∏ i, a i (e x i)) = matTensor e (fun i => realDiag (a i)) from
    (diag_matTensor e a).symm, star_matTensor, mul_matTensor, mul_matTensor]

private lemma tensor_weight (e : J ≃ (V → I)) (U : V → Matrix.unitaryGroup I ℂ)
    {A : V → Mat I} (hA : ∀ i, (A i).PosSemidef) (x : J) :
    weightDiag (tensorUnitary e U) (matTensor e A) x = ∏ i, weightDiag (U i) (A i) (e x i) := by
  unfold weightDiag
  change (((matTensor e (fun i => U i))ᴴ * matTensor e A * matTensor e (fun i => U i)) x x).re = _
  rw [star_matTensor, mul_matTensor, mul_matTensor]
  have hreal (i : V) :
      (((U i : Mat I)ᴴ * A i * (U i : Mat I)) (e x i) (e x i)).im = 0 :=
    (Complex.nonneg_iff.mp ((hA i).conjTranspose_mul_mul_same (U i : Mat I)).diag_nonneg).2.symm
  change (∏ i, ((U i : Mat I)ᴴ * A i * (U i : Mat I)) (e x i) (e x i)).re = _
  let z (i : V) : ℂ := ((U i : Mat I)ᴴ * A i * (U i : Mat I)) (e x i) (e x i)
  change (∏ i, z i).re = ∏ i, (z i).re
  calc
    _ = (∏ i, ((z i).re : ℂ)).re := congrArg Complex.re ((Finset.prod_congr (f := z) rfl fun i _ =>
      Complex.ext rfl (by simpa [z] using hreal i)) : (∏ i, z i) = ∏ i, ((z i).re : ℂ))
    _ = _ := by rw [← Complex.ofReal_prod, Complex.ofReal_re]

private lemma sum_weight_log_prod (w b : V → I → ℝ)
    (hw : ∀ i, ∑ x, w i x = 1) (hs : ∀ i x, b i x = 0 → w i x = 0) :
    ∑ x : V → I, (∏ i, w i (x i)) * Real.log (∏ i, b i (x i)) =
      ∑ i, ∑ x, w i x * Real.log (b i x) := by
  have he (x : V → I) : (∏ i, w i (x i)) * Real.log (∏ i, b i (x i)) =
      ∑ j, ∏ i, (Function.update (w ·) j (fun z => w j z * Real.log (b j z))) i (x i) := by
    have hf (j : V) : (∏ i, (Function.update w j (fun z => w j z * Real.log (b j z))) i (x i)) =
        (∏ i, w i (x i)) * Real.log (b j (x j)) := by
      simp_rw [Function.update_apply]
      rw [← Finset.prod_ite_eq_of_mem' Finset.univ j (fun _ => Real.log (b j (x j))) (Finset.mem_univ j)]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = j
      · subst i; simp
      · simp [hi]
    simp_rw [hf, ← Finset.mul_sum]
    by_cases hz : ∃ i, b i (x i) = 0
    · obtain ⟨i, hi⟩ := hz
      have hv : ∏ i, w i (x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (hs i _ hi)
      simp [hv]
    · push Not at hz
      rw [Real.log_prod fun i _ => hz i]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Fintype.prod_sum]
  have hp : (fun i => ∑ x, Function.update w j (fun z => w j z * Real.log (b j z)) i x) =
      Function.update (fun i => ∑ x, w i x) j (∑ x, w j x * Real.log (b j x)) := by
    funext i
    by_cases hi : i = j
    · subst i; simp
    · simp [hi]
  rw [hp, Finset.prod_update_of_mem (Finset.mem_univ j)]
  simp [hw]

private lemma trace_log_tensor (e : J ≃ (V → I)) {A : V → Mat I}
    (hA : ∀ i, IsDensityMatrix (A i)) (U : V → Matrix.unitaryGroup I ℂ) (b : V → I → ℝ)
    (hs : ∀ i j, b i j = 0 → weightDiag (U i) (A i) j = 0) :
    (matTensor e A * cfc Real.log (matTensor e (fun i => conjU (U i) (realDiag (b i))))).trace.re =
      ∑ i, (A i * cfc Real.log (conjU (U i) (realDiag (b i)))).trace.re := by
  rw [tensor_conjDiag, trace_log_weight]
  simp_rw [tensor_weight e U (fun i => (hA i).1), trace_log_weight]
  rw [e.sum_comp (fun x => (∏ i, weightDiag (U i) (A i) (x i)) * Real.log (∏ i, b i (x i)))]
  exact sum_weight_log_prod _ _ (fun i => by rw [weight_sum, (hA i).2, Complex.one_re]) hs

private lemma ker_tensor_iff (e : J ≃ (V → I)) {A B : V → Mat I}
    (hA : ∀ i, IsDensityMatrix (A i)) (hB : ∀ i, IsDensityMatrix (B i)) :
    LinearMap.ker (matTensor e B).mulVecLin ≤ LinearMap.ker (matTensor e A).mulVecLin ↔
      ∀ i, LinearMap.ker (B i).mulVecLin ≤ LinearMap.ker (A i).mulVecLin := by
  let U (i : V) := (hB i).1.isHermitian.eigenvectorUnitary
  let b (i : V) := (hB i).1.isHermitian.eigenvalues
  have hspec (i : V) : B i = conjU (U i) (realDiag (b i)) := (hB i).1.isHermitian.spectral_theorem
  have hspecT := congrArg (matTensor e) (funext hspec)
  rw [tensor_conjDiag] at hspecT
  rw [hspecT, kernel_weight _ _ (density_matTensor e hA).1]
  simp_rw [tensor_weight e U (fun i => (hA i).1)]
  have hi (i : V) :
      LinearMap.ker (B i).mulVecLin ≤ LinearMap.ker (A i).mulVecLin ↔
      ∀ j, b i j = 0 → weightDiag (U i) (A i) j = 0 := by
    rw [hspec i, kernel_weight _ _ (hA i).1]
  simp_rw [hi]
  constructor
  · intro h i j hj
    have hw (l : V) : ∃ x, weightDiag (U l) (A l) x ≠ 0 := by
      by_contra! hz
      have heq := weight_sum (U l) (A l)
      simp [hz, (hA l).2] at heq
    choose x hx using hw
    let y : V → I := Function.update x i j
    have hzero : (∏ l, b l (y l)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [y] using hj)
    have := h (e.symm y) (by simpa using hzero)
    simp only [Equiv.apply_symm_apply] at this
    obtain ⟨l, _, hl⟩ := Finset.prod_eq_zero_iff.mp this
    by_cases hli : l = i
    · subst l; simpa [y] using hl
    · exact False.elim (hx l (by simpa [y, Function.update_of_ne hli] using hl))
  · intro h x hx
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (h i _ hi)

private lemma entropyTrace_tensor (e : J ≃ (V → I)) {A B : V → Mat I}
    (hA : ∀ i, IsDensityMatrix (A i)) (hB : ∀ i, IsDensityMatrix (B i))
    (hs : ∀ i, LinearMap.ker (B i).mulVecLin ≤ LinearMap.ker (A i).mulVecLin) :
    entropyTrace (matTensor e A) (matTensor e B) = ∑ i, entropyTrace (A i) (B i) := by
  have step (C : V → Mat I) (hC : ∀ i, IsDensityMatrix (C i))
      (h : ∀ i, LinearMap.ker (C i).mulVecLin ≤ LinearMap.ker (A i).mulVecLin) :
      (matTensor e A * cfc Real.log (matTensor e C)).trace.re = ∑ i, (A i * cfc Real.log (C i)).trace.re := by
    let U (i : V) := (hC i).1.isHermitian.eigenvectorUnitary
    let c (i : V) := (hC i).1.isHermitian.eigenvalues
    have hspec (i : V) : C i = conjU (U i) (realDiag (c i)) := (hC i).1.isHermitian.spectral_theorem
    have hx (i : V) := (kernel_weight (U i) (c i) (hA i).1).mp (hspec i ▸ h i)
    conv_lhs => rw [funext hspec]
    exact (trace_log_tensor e hA U c hx).trans (Finset.sum_congr rfl fun i _ => by rw [← hspec i])
  unfold entropyTrace
  simp_rw [Matrix.trace_sub, Complex.sub_re, cfc_xlog _ (density_matTensor e hA).1.isHermitian]
  have hlog (i : V) := cfc_xlog (A i) (hA i).1.isHermitian
  rw [step A hA (fun _ => le_rfl), step B hB hs]
  simp_rw [hlog, Finset.sum_sub_distrib]

private lemma relativeBits_supportedDef {K : Type*} [Fintype K] [DecidableEq K] {X Y : Mat K}
    (hX : IsDensityMatrix X) (hY : IsDensityMatrix Y) :
    relativeBits X Y =
      (if LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin then ENNReal.ofReal (entropyTrace X Y)
        else ⊤) / ENNReal.ofReal (Real.log 2) := by
  simp only [relativeBits, hX, hY, and_self, ↓reduceDIte, QuantumLoss.umegakiEntropy, entropyTrace]

end TensorEntropy

section FunctionalCalculus

open scoped Matrix.Norms.L2Operator
open Filter Set Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma continuous_spectral {X : Type*} [TopologicalSpace X] {M : X → Mat I}
    (hM : Continuous M) (hM' : ∀ x, (M x).IsHermitian) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun x => cfc f (M x)) := by
  rw [← continuousOn_univ] at hM ⊢
  exact ContinuousOn.cfc_of_mem_nhdsSet _ (s := Set.univ) (by simp) hM
    (fun x _ => (hM' x).isSelfAdjoint) hf.continuousOn

end FunctionalCalculus


section Moment

open Filter Set Topology
open scoped Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Claimed50.P15 (positiveMatrixRpow)
open QAlgorithms.Papers.Independent.Information100.P07 (positiveProjection operatorRange positivePart)

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma trace_two_cfc (U W : Matrix.unitaryGroup I ℂ) (a b : I → ℝ) (f g : ℝ → ℝ) :
    (cfc f (conjU U (realDiag a)) * cfc g (conjU W (realDiag b))).trace.re =
      ∑ j, ∑ i, overlap U W j i * f (a i) * g (b j) := by
  rw [trace_cfc_basis, cfc_conjDiag]
  simp only [weight_overlap, Finset.sum_mul]

private def moment (A B : Mat I) (s : ℝ) : ℝ :=
  (positiveMatrixRpow A (1 - s) * positiveMatrixRpow B s).trace.re

private lemma density_eigen_sum {A : Mat I} (hA : IsDensityMatrix A) :
    ∑ i, hA.1.isHermitian.eigenvalues i = 1 := by
  have h := (hA.1.isHermitian.trace_eq_sum_eigenvalues).symm.trans hA.2
  simpa [Complex.re_sum] using congrArg Complex.re h

private lemma spectral_mass (U W : Matrix.unitaryGroup I ℂ) (a : I → ℝ) :
    ∑ j, ∑ i, overlap U W j i * a i = ∑ i, a i := by
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, overlap_col]

private lemma psd_power_cont {X : Type*} [TopologicalSpace X] {M : X → Mat I}
    (hM : Continuous M) (hp : ∀ x, (M x).PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fun x => positiveMatrixRpow (M x) s) := by
  let f := fun t : ℝ => (max t 0) ^ s
  have hf : Continuous f := (Real.continuous_rpow_const hs).comp (continuous_id.max continuous_const)
  have heq (x : X) : positiveMatrixRpow (M x) s = cfc f (M x) := by
    apply cfc_congr
    rw [(hp x).isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    simp [f, max_eq_left ((hp x).eigenvalues_nonneg i)]
  simp_rw [heq]
  exact continuous_spectral hM (fun x => (hp x).isHermitian) f hf

private lemma moment_nonneg {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosSemidef) (s : ℝ) :
    0 ≤ moment A B s := by
  have ha (i : I) := hA.eigenvalues_nonneg i
  have hb (i : I) := hB.eigenvalues_nonneg i
  unfold moment positiveMatrixRpow
  let U := hA.isHermitian.eigenvectorUnitary
  let W := hB.isHermitian.eigenvectorUnitary
  let a := hA.isHermitian.eigenvalues
  let b := hB.isHermitian.eigenvalues
  have ea : A = conjU U (realDiag a) := hA.isHermitian.spectral_theorem
  have eb : B = conjU W (realDiag b) := hB.isHermitian.spectral_theorem
  rw [ea, eb, trace_two_cfc]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (overlap_nonneg _ _ _ _) (Real.rpow_nonneg (ha i) _)) (Real.rpow_nonneg (hb j) _)

/-- A Chernoff moment strictly below one after the exponential tilt. -/
private lemma moment_below_one {A B : Mat I} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B)
    (u : ℝ) (hu : 0 ≤ u) (hLt : ENNReal.ofReal (u / Real.log 2) < relativeBits A B) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, Real.exp (s * u) * moment A B s < 1 := by
  let U := hA.1.isHermitian.eigenvectorUnitary
  let W := hB.1.isHermitian.eigenvectorUnitary
  let a := hA.1.isHermitian.eigenvalues
  let b := hB.1.isHermitian.eigenvalues
  have ha : ∀ i, 0 ≤ a i := hA.1.eigenvalues_nonneg
  have hb : ∀ j, 0 ≤ b j := hB.1.eigenvalues_nonneg
  have ea : A = conjU U (realDiag a) := hA.1.isHermitian.spectral_theorem
  have eb : B = conjU W (realDiag b) := hB.1.isHermitian.spectral_theorem
  let p (j i : I) := overlap U W j i * a i
  let w (j i : I) := if b j = 0 then 0 else p j i
  let logDiff (j i : I) := u - (Real.log (a i) - Real.log (b j))
  let f (s : ℝ) := ∑ j, ∑ i, w j i * Real.exp (s * logDiff j i)
  have pp (j i : I) : 0 ≤ p j i := mul_nonneg (overlap_nonneg _ _ _ _) (ha i)
  have psum : ∑ j, ∑ i, p j i = 1 := (spectral_mass U W a).trans (density_eigen_sum hA)
  have hD : HasDerivAt f (∑ j, ∑ i, w j i * logDiff j i) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (logDiff j i)).exp.const_mul (w j i))
  have hf (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) : f s = Real.exp (s * u) * moment A B s := by
    unfold moment positiveMatrixRpow
    rw [ea, eb, trace_two_cfc]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    by_cases hj : b j = 0
    · simp [w, hj, Real.zero_rpow hs.1.ne']
    by_cases hi : a i = 0
    · simp [w, p, hi, Real.zero_rpow (sub_pos.mpr hs.2).ne']
    have ha' := (ha i).lt_of_ne' hi
    have hb' := (hb j).lt_of_ne' hj
    rw [Real.rpow_def_of_pos ha', Real.rpow_def_of_pos hb']
    simp only [w, if_neg hj, logDiff, p]
    rw [show s * (u - (Real.log (a i) - Real.log (b j))) =
      (s * u + Real.log (a i) * (1 - s) + Real.log (b j) * s) - Real.log (a i) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log ha']
    field_simp
  have hfs : ∃ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 := by
    have ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
        with s hs h1
      exact ⟨hs,h1⟩
    exact ev.frequently
  have hval (h : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
      ∀ j i, w j i = p j i := by
    intro j i
    by_cases hj : b j = 0
    · have hz := (kernel_weight W b hA.1).mp (eb ▸ h) j hj
      rw [ea, weight_overlap] at hz
      have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pp j i)).mp hz i (Finset.mem_univ i)
      simp [w, hj, hh]
    · simp [w, hj]
  have hevent : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s < 1 := by
    by_cases hsupp : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin
    · have hf0 : f 0 = 1 := by simp [f, hval hsupp, psum]
      have huD : u < entropyTrace A B := by
        have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [relativeBits_supportedDef hA hB, if_pos hsupp, ← ENNReal.ofReal_div_of_pos hln] at hLt
        exact (div_lt_div_iff_of_pos_right hln).mp
          ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg hu hln.le)).mp hLt)
      have hderiv : deriv f 0 < 0 := by
        rw [hD.deriv]
        simp only [hval hsupp, logDiff]
        have e : entropyTrace A B = ∑ j, ∑ i, p j i * (Real.log (a i) - Real.log (b j)) := by
          rw [ea, eb]; exact entropy_spectral U W a b ha
        have hsum : (∑ j, ∑ i, p j i * (u - (Real.log (a i) - Real.log (b j)))) =
            u - entropyTrace A B := by
          rw [e]
          conv_lhs =>
            simp only [mul_sub, Finset.sum_sub_distrib]
            rw [show (∑ j, ∑ i, p j i * u) = u by simp [← Finset.sum_mul, psum]]
          simp [mul_sub, Finset.sum_sub_distrib]
        exact hsum ▸ sub_neg.mpr huD
      have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := fun x => f x - 1) (x₀ := 0)
        (by simpa [deriv_sub_const] using hderiv) (by simp [hf0])
      filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hpos
      have hs' : 0 < s := hpos
      exact sub_lt_zero.mp (sign_eq_neg_one_iff.mp (hs.trans
        (sign_eq_neg_one_iff.mpr (sub_neg.mpr hs'))))
    · have hz : ∃ j, b j = 0 ∧ weightDiag W A j ≠ 0 := by
        by_contra! h
        exact hsupp (eb.symm ▸ (kernel_weight W b hA.1).mpr h)
      obtain ⟨j, hj, hj'⟩ := hz
      have hstrict : ∑ j, ∑ i, w j i < 1 := by
        rw [← psum]
        refine Finset.sum_lt_sum (fun l _ => Finset.sum_le_sum fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
        · by_cases hb0 : b l = 0 <;> simp [w, hb0, pp]
        · simp only [w, hj, if_true, Finset.sum_const_zero]
          have hpos := (weight_nonneg W hA.1 j).lt_of_ne' hj'
          rw [ea, weight_overlap] at hpos
          exact hpos
      exact (hD.continuousAt.eventually_lt continuousAt_const (show f 0 < 1 by simpa [f] using hstrict)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs, hf1⟩ := (hfs.and_eventually hevent).exists
  exact ⟨s, hs, hf s hs ▸ hf1⟩

end Moment

section Effects

open scoped Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Information100.P07 (positiveProjection operatorRange positivePart)

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma effect_prob_nonneg {X P : Mat I} (hX : X.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ effectProb P X := by
  obtain ⟨Z, hZ⟩ := psdFactor hP
  unfold effectProb
  rw [hZ, Matrix.mul_assoc, Matrix.trace_mul_comm Zᴴ (Z * X)]
  exact (Complex.nonneg_iff.mp (hX.mul_mul_conjTranspose_same Z).trace_nonneg).1

private lemma ep_sub (P Q X : Mat I) : effectProb (P - Q) X = effectProb P X - effectProb Q X := by
  simp [effectProb, sub_mul]

private lemma ep_one {X : Mat I} (hX : IsDensityMatrix X) : effectProb 1 X = 1 := by
  simp [effectProb, hX.2]

private lemma ep_mono_left {X P Q : Mat I} (hX : X.PosSemidef) (hPQ : P ≤ Q) :
    effectProb P X ≤ effectProb Q X := by
  have h := effect_prob_nonneg hX (Matrix.le_iff.mp hPQ)
  rw [ep_sub] at h
  exact sub_nonneg.mp h

private lemma ep_mono_right {X Y P : Mat I} (hP : P.PosSemidef) (hXY : X ≤ Y) :
    effectProb P X ≤ effectProb P Y := by
  have h := effect_prob_nonneg (Matrix.le_iff.mp hXY) hP
  simp only [effectProb, mul_sub, Matrix.trace_sub, Complex.sub_re] at h ⊢
  exact sub_nonneg.mp h

private lemma ep_smul (c : ℝ) (P X : Mat I) : effectProb (c • P) X = c * effectProb P X := by
  simp [effectProb, Matrix.trace_smul, Complex.real_smul]

private lemma ep_smul_right (c : ℝ) (P X : Mat I) : effectProb P (c • X) = c * effectProb P X := by
  simp [effectProb, Matrix.trace_smul, Complex.real_smul]

private lemma ep_sum {K : Type*} [Fintype K] (P : K → Mat I) (X : Mat I) :
    effectProb (∑ i, P i) X = ∑ i, effectProb (P i) X := by
  simp [effectProb, Matrix.sum_mul, Matrix.trace_sum]

private lemma projection_effect (D : Mat I) :
    IsEffect (positiveProjection D) ∧ positiveProjection D * positiveProjection D = positiveProjection D := by
  let S := operatorRange (positivePart D)
  let P := positiveProjection D
  have hp_apply (v : EuclideanSpace ℂ I) : P.toEuclideanLin v = S.starProjection v := by
    change toEuclideanLin (toEuclideanLin.symm _) v = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hPh : P.IsHermitian := by
    apply isSymmetric_toEuclideanLin_iff.mp
    intro x y
    simpa only [hp_apply] using S.inner_starProjection_left_eq_right x y
  have hPP : P * P = P := by
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro v
    rw [show (P * P).toEuclideanLin v = P.toEuclideanLin (P.toEuclideanLin v) by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec], hp_apply, hp_apply]
    exact Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem v)
  refine ⟨⟨?_, ?_⟩, hPP⟩
  · have h := posSemidef_conjTranspose_mul_self P
    rwa [hPh.eq, hPP] at h
  · have hQ : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hPh
    have h := posSemidef_conjTranspose_mul_self (1 - P)
    simpa only [hQ.eq, sub_mul, mul_sub, one_mul, mul_one, hPP, sub_self, sub_zero] using h

private lemma cfc_one_add_inv (A : Mat I) (hA : 0 ≤ A) :
    Ring.inverse (1 + A) = cfc (fun t : ℝ => (1 + t)⁻¹) A := by
  have hs := IsStrictlyPositive.add_nonneg (a := (1 : Mat I)) isStrictlyPositive_one hA
  have hh : ContinuousOn (fun t : ℝ => 1 + t) (spectrum ℝ A) := (continuous_const.add continuous_id).continuousOn
  have hi : ContinuousOn (fun t : ℝ => t⁻¹) ((fun t : ℝ => 1 + t) '' spectrum ℝ A) := by
    refine continuousOn_inv₀.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ne_of_gt (by linarith [spectrum_nonneg_of_nonneg hA hx])
  have h₁ : cfc (fun t : ℝ => 1 + t) A = 1 + A := by
    have he := cfc_const_add (R := ℝ) 1 id A continuousOn_id hA.isSelfAdjoint
    rw [cfc_id ℝ A hA.isSelfAdjoint, map_one] at he
    exact he
  rw [cfc_comp' (fun x : ℝ => x⁻¹) (fun x : ℝ => 1 + x) A hi hh hA.isSelfAdjoint, h₁]
  exact (cfc_ringInverse_id (R := ℝ) (1 + A) hs.isUnit hs.nonneg.isSelfAdjoint).symm

private lemma merge_projections {K : Type*} [Fintype K] [Nonempty I] (P : K → Mat I)
    (hP : ∀ i, IsEffect (P i) ∧ P i * P i = P i) (c : ℝ) (hc : 0 < c) :
    ∃ T : Mat I, IsEffect T ∧ T ≤ c • ∑ i, P i ∧ ∀ i, (c / (1 + c)) • P i ≤ T := by
  let S : Mat I := c • ∑ i, P i
  have hS : 0 ≤ S := smul_nonneg hc.le (Finset.sum_nonneg fun i _ => (hP i).1.1.nonneg)
  let T : Mat I := 1 - Ring.inverse (1 + S)
  have hs : IsStrictlyPositive (1 + S) := IsStrictlyPositive.add_nonneg isStrictlyPositive_one hS
  have hInv : 0 ≤ Ring.inverse (1 + S) := by
    rw [cfc_one_add_inv S hS]
    exact cfc_nonneg fun t ht => inv_nonneg.mpr (by linarith [spectrum_nonneg_of_nonneg hS ht])
  have hT : 0 ≤ T := by
    apply sub_nonneg.mpr
    have h := CStarAlgebra.ringInverse_le_ringInverse (show (1 : Mat I) ≤ 1 + S by exact le_add_of_nonneg_right hS)
      isStrictlyPositive_one
    simpa using h
  refine ⟨T, ⟨hT.posSemidef, ?_⟩, ?_, ?_⟩
  · simpa [T] using hInv.posSemidef
  · have hEq : T = cfc (fun t : ℝ => 1 - (1 + t)⁻¹) S := by
      dsimp only [T]
      have he := cfc_sub (fun _ : ℝ => 1) (fun t : ℝ => (1 + t)⁻¹) S
        (continuousOn_const (c := (1 : ℝ))) ((Set.toFinite _).continuousOn _)
      rw [cfc_const_one ℝ S hS.isSelfAdjoint, ← cfc_one_add_inv S hS] at he
      exact he.symm
    change T ≤ S
    rw [hEq]
    conv_rhs => rw [← cfc_id ℝ S hS.isSelfAdjoint]
    apply (cfc_le_iff (fun t : ℝ => 1 - (1 + t)⁻¹) id S
      ((Set.toFinite _).continuousOn _) continuousOn_id hS.isSelfAdjoint).mpr
    intro t ht
    change 1 - (1 + t)⁻¹ ≤ t
    have ht' := spectrum_nonneg_of_nonneg hS ht
    have hp : 0 < 1 + t := by linarith
    have hmul : (1 - (1 + t)⁻¹) * (1 + t) ≤ t * (1 + t) := by
      rw [sub_mul, inv_mul_cancel₀ hp.ne']
      nlinarith
    exact le_of_mul_le_mul_right hmul hp
  · intro i
    have hsub : c • P i ≤ S := by
      apply smul_le_smul_of_nonneg_left _ hc.le
      exact Finset.single_le_sum (fun j _ => (hP j).1.1.nonneg) (Finset.mem_univ i)
    have hsmall : IsStrictlyPositive (1 + c • P i) :=
      IsStrictlyPositive.add_nonneg isStrictlyPositive_one (smul_nonneg hc.le (hP i).1.1.nonneg)
    have hm := CStarAlgebra.ringInverse_le_ringInverse (add_le_add_right hsub 1) hsmall
    have hform : Ring.inverse (1 + c • P i) = 1 - (c / (1 + c)) • P i := by
      let A : Mat I := 1 + c • P i
      let B : Mat I := 1 - (c / (1 + c)) • P i
      change Ring.inverse A = B
      suffices hAB : A * B = 1 by
        rw [← Ring.inverse_mul_cancel_left A B hsmall.isUnit, hAB, mul_one]
      dsimp only [A, B]
      have hscalar : c - c / (1 + c) - c * (c / (1 + c)) = 0 := by
        field_simp
        ring
      simp only [add_mul, mul_sub, one_mul, mul_one, mul_smul_comm, smul_mul_assoc,
        (hP i).2, smul_add, smul_smul]
      rw [show 1 + c • P i - ((c / (1 + c)) • P i + (c / (1 + c) * c) • P i) =
          1 + (c - c / (1 + c) - c * (c / (1 + c))) • P i by
        simp only [sub_smul, mul_comm c (c / (1 + c))]; abel]
      simp [hscalar]
    rw [hform] at hm
    simpa [T] using sub_le_sub_left hm (1 : Mat I)

end Effects

section Direct

open Filter Topology Set
open scoped Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Claimed50.P15 (positiveMatrixRpow)
open QAlgorithms.Papers.Independent.Information100.P07 (positiveProjection)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

private lemma copies_density {n : ℕ} {A : Mat I} (hA : IsDensityMatrix A) :
    IsDensityMatrix (copies n A) :=
  density_matTensor (Equiv.refl _) fun _ => hA

private lemma copies_psd {n : ℕ} {A : Mat I} (hA : A.PosSemidef) :
    (copies n A).PosSemidef :=
  psd_matTensor (Equiv.refl _) fun _ => hA

private lemma copies_mono {n : ℕ} {A B : Mat I} (hA : 0 ≤ A) (hAB : A ≤ B) :
    copies n A ≤ copies n B := by
  let C : Mat I := B - A
  have hC : C.PosSemidef := Matrix.le_iff.mp hAB
  let f (s : Fin n → Bool) : Mat (Fin n → I) :=
    matTensor (Equiv.refl _) fun i => if s i then C else A
  have hsum : copies n B = ∑ s, f s := by
    ext x y
    simp only [copies, Matrix.of_apply, Matrix.sum_apply, f, matTensor, Equiv.refl_apply]
    let g (i : Fin n) (b : Bool) : ℂ := if b then C (x i) (y i) else A (x i) (y i)
    have heq : ∑ s : Fin n → Bool, ∏ i, (if s i then C else A) (x i) (y i) =
        ∑ s : Fin n → Bool, ∏ i, g i (s i) := by
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.prod_congr rfl
      intro i _
      cases w i <;> rfl
    rw [heq, ← Fintype.prod_sum g]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [g, C, Matrix.sub_apply]
  rw [hsum]
  have hf (s : Fin n → Bool) : 0 ≤ f s := by
    apply Matrix.PosSemidef.nonneg
    refine psd_matTensor (Equiv.refl _) fun i => ?_
    split_ifs
    · exact hC
    · exact hA.posSemidef
  have hl := Finset.single_le_sum (f := f) (fun s _ => hf s)
    (Finset.mem_univ (fun _ => false : Fin n → Bool))
  change matTensor (Equiv.refl (Fin n → I)) (fun _ => A) ≤ _
  simpa only [f, Bool.false_eq_true, if_false] using hl

private lemma power_scaled {A : Mat I} (hA : A.PosSemidef) {c t : ℝ} (hc : 0 ≤ c) :
    positiveMatrixRpow (c • A) t = c ^ t • positiveMatrixRpow A t := by
  let U := hA.isHermitian.eigenvectorUnitary
  let a := hA.isHermitian.eigenvalues
  have hA' : A = conjU U (realDiag a) := hA.isHermitian.spectral_theorem
  have smul_diag (r : ℝ) (x : I → ℝ) : r • conjU U (realDiag x) =
      conjU U (realDiag fun i => r * x i) := by
    have hd : r • realDiag x = realDiag (fun i => r * x i) := by
      ext i j
      by_cases h : i = j <;> simp [realDiag, h, Complex.real_smul]
    rw [← hd, conjU, conjU, mul_smul_comm, smul_mul_assoc]
  have hrpow : ∀ i, (c * a i) ^ t = c ^ t * a i ^ t :=
    fun i => Real.mul_rpow hc (hA.eigenvalues_nonneg i)
  rw [hA', smul_diag, positiveMatrixRpow, positiveMatrixRpow, cfc_conjDiag, cfc_conjDiag, smul_diag]
  simp_rw [hrpow]

private lemma power_copies {n : ℕ} {A : Mat I} (hA : A.PosSemidef) (t : ℝ) :
    positiveMatrixRpow (copies n A) t = copies n (positiveMatrixRpow A t) := by
  let U := hA.isHermitian.eigenvectorUnitary
  let a := hA.isHermitian.eigenvalues
  have hA' : A = conjU U (realDiag a) := hA.isHermitian.spectral_theorem
  rw [hA', positiveMatrixRpow, positiveMatrixRpow, cfc_conjDiag]
  change cfc (fun x : ℝ => x ^ t) (matTensor (Equiv.refl (Fin n → I))
    fun _ => conjU U (realDiag a)) = matTensor (Equiv.refl (Fin n → I))
    (fun _ => conjU U (realDiag fun i => a i ^ t))
  rw [tensor_conjDiag, tensor_conjDiag]
  have heq := cfc_conjDiag (tensorUnitary (Equiv.refl (Fin n → I)) fun _ => U)
    (fun x => ∏ i, a (x i)) (fun x => x ^ t)
  simp only [Equiv.refl_apply]
  refine heq.trans (congrArg (fun d => conjU _ (realDiag d)) ?_)
  funext i
  exact (Real.finsetProd_rpow _ (fun j => a (i j)) (fun j _ => hA.eigenvalues_nonneg (i j)) t).symm

private lemma moment_copies (n : ℕ) {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosSemidef) (t : ℝ) :
    moment (copies n A) (copies n B) t = moment A B t ^ n := by
  unfold moment
  have hpowA := power_copies (n := n) hA (1 - t)
  have hpowB := power_copies (n := n) hB t
  conv_lhs => enter [1, 1, 1]; exact hpowA
  conv_lhs => enter [1, 1, 2]; exact hpowB
  change (matTensor (Equiv.refl (Fin n → I)) (fun _ => positiveMatrixRpow A (1 - t)) *
    matTensor (Equiv.refl (Fin n → I)) (fun _ => positiveMatrixRpow B t)).trace.re = _
  rw [mul_matTensor, trace_matTensor]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let X := positiveMatrixRpow A (1 - t)
  let Y := positiveMatrixRpow B t
  have hX : X.IsHermitian := cfc_predicate _ _
  have hY : Y.IsHermitian := cfc_predicate _ _
  have hT : star (X * Y).trace = (X * Y).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hY.eq, Matrix.trace_mul_comm]
  have hcast : ((X * Y).trace.re : ℂ) = (X * Y).trace := by
    refine Complex.ext (Complex.ofReal_re _) ?_
    have h := congrArg Complex.im hT
    simp at h ⊢
    linarith
  change ((X * Y).trace ^ n).re = (X * Y).trace.re ^ n
  conv_lhs => rw [← hcast, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma one_sided_trace_test (n : ℕ) (A B : Mat I) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (u s : ℝ) (hs : s ∈ Ioo 0 1) :
    let c := Real.exp (n * u)
    let P := positiveProjection (copies n A - c • copies n B)
    effectProb (1 - P) (copies n A) + c * effectProb P (copies n B) ≤
      (Real.exp (s * u) * moment A B s) ^ n := by
  dsimp only
  let c := Real.exp (n * u)
  let P := positiveProjection (copies n A - c • copies n B)
  have hc : 0 < c := Real.exp_pos _
  have hA' : (copies n A).PosSemidef := copies_psd hA
  have hB' : (copies n B).PosSemidef := copies_psd hB
  have hB'' : (c • copies n B).PosSemidef := (smul_nonneg hc.le hB'.nonneg).posSemidef
  have ht := (QAlgorithms.Papers.Independent.Intakenext100.P45.traceInequality
      (copies n A) (c • copies n B) hA' hB'' (1 - s)
      (sub_nonneg.mpr hs.2.le) (by linarith [hs.1])).2
  change effectProb (1 - P) (copies n A) + c * effectProb P (copies n B) ≤ _
  calc
    _ = (P * (c • copies n B) + (1 - P) * copies n A).trace.re := by
      rw [Matrix.trace_add, Complex.add_re, add_comm]
      congr 1
      exact (ep_smul_right c P (copies n B)).symm
    _ ≤ _ := ht
    _ = _ := by
      rw [show 1 - (1 - s) = s by ring]
      conv_lhs => enter [1, 1, 2]; exact power_scaled (A := copies n B) (c := c) (t := s) hB' hc.le
      change effectProb (positiveMatrixRpow (copies n A) (1 - s))
        (c ^ s • positiveMatrixRpow (copies n B) s) = _
      rw [ep_smul_right]
      change c ^ s * moment (copies n A) (copies n B) s = _
      rw [moment_copies n hA hB, mul_pow]
      dsimp only [c]
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_nat_mul]
      ring_nf

private lemma continuous_moment {X : Type*} [TopologicalSpace X] {A : X → Mat I}
    (hA : Continuous A) (hpos : ∀ x, (A x).PosSemidef) (B : Mat I) (s : ℝ) (hs : s ≤ 1) :
    Continuous fun x => moment (A x) B s :=
  Complex.continuous_re.comp (Continuous.matrix_trace
    ((psd_power_cont hA hpos (sub_nonneg.mpr hs)).matrix_mul continuous_const))

private lemma bump_moment {A B : Mat I} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B)
    (u : ℝ) (hu : 0 ≤ u) (hLt : ENNReal.ofReal (u / Real.log 2) < relativeBits A B) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ s ∈ Ioo (0 : ℝ) 1,
      Real.exp (s * u) * moment (A + δ • 1) B s < 1 := by
  obtain ⟨s, hs, h⟩ := moment_below_one hA hB u hu hLt
  let f (x : ℝ) := Real.exp (s * u) * moment (A + max x 0 • 1) B s
  have hc : Continuous f := continuous_const.mul <| continuous_moment
    (continuous_const.add ((continuous_id.max continuous_const).smul continuous_const))
    (fun x => (add_nonneg hA.1.nonneg (smul_nonneg (le_max_right x 0) zero_le_one)).posSemidef) B s hs.2.le
  have hf : f 0 < 1 := by simpa [f] using h
  have he := (hc.continuousAt.eventually_lt continuousAt_const hf).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδ'⟩ := (hpos.and he).exists
  exact ⟨δ, hδ, s, hs, by simpa [f, max_eq_left (le_of_lt hδ)] using hδ'⟩

private lemma ball_le_bump {A A' : Mat I} (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    {δ : ℝ} (h : A' ∈ Metric.ball A δ) : A' ≤ A + δ • 1 := by
  have hs : IsSelfAdjoint (A' - A) := (hA'.sub hA).isSelfAdjoint
  have hle := hs.le_algebraMap_norm_self.trans <|
    (algebraMap_mono (α := ℝ) (Mat I)) ((dist_eq_norm A' A ▸ Metric.mem_ball.mp h).le)
  simpa only [Algebra.algebraMap_eq_smul_one, add_comm A] using sub_le_iff_le_add.mp hle

end Direct

section Cover

open Filter Topology Set
open scoped Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Information100.P07 (positiveProjection)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

private def iidNull (S : Set (Mat I)) (n : ℕ) : Set (Mat (Fin n → I)) := copies n '' S

set_option maxHeartbeats 3000000 in
private lemma compact_direct {S : Set (Mat I)} (hS : IsCompact S)
    (hDens : ∀ A ∈ S, IsDensityMatrix A) {B : Mat I} (hB : IsDensityMatrix B)
    (u : ℝ) (hu : 0 ≤ u) (hLt : ∀ A ∈ S, ENNReal.ofReal (u / Real.log 2) < relativeBits A B)
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ n : ℕ in atTop,
      ∃ T : Mat (Fin n → I), IsEffect T ∧
        (∀ A ∈ S, effectProb (1 - T) (copies n A) ≤ eps) ∧
        effectProb T (copies n B) ≤ Real.exp (-(n * u)) := by
  have witnesses (A : S) := bump_moment (hDens A A.2) hB u hu (hLt A A.2)
  choose δ hδ s hs hm using witnesses
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover (fun A : S => Metric.ball A.1 (δ A))
    (fun _ => Metric.isOpen_ball) fun A hA => mem_iUnion.mpr ⟨⟨A,hA⟩, Metric.mem_ball_self (hδ ⟨A,hA⟩)⟩
  let C (A : S) : Mat I := A.1 + δ A • 1
  have hC (A : S) : (C A).PosSemidef :=
    (add_nonneg (hDens A A.2).1.nonneg (smul_nonneg (hδ A).le zero_le_one)).posSemidef
  let q (A : S) := Real.exp (s A * u) * moment (C A) B (s A)
  have hq (A : S) : 0 ≤ q A := mul_nonneg (Real.exp_pos _).le (moment_nonneg (hC A) hB.1 (s A))
  let c : ℝ := 2 / eps
  have hc : 0 < c := div_pos (by norm_num) heps
  let η : ℝ := min (eps / 2) ((1 + c * F.card)⁻¹)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hall : ∀ᶠ n : ℕ in atTop, ∀ A : (↥F), q A.1 ^ n < η := by
    refine eventually_all.mpr fun A => ?_
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (hq A.1) (hm A.1)).eventually_lt_const hη
  filter_upwards [hall] with n hn
  let v := Real.exp (n * u)
  have hv : 0 < v := Real.exp_pos _
  let P (A : (↥F)) := positiveProjection (copies n (C A.1) - v • copies n B)
  have hP (A : (↥F)) : IsEffect (P A) ∧ P A * P A = P A := projection_effect _
  have ht (A : (↥F)) : effectProb (1 - P A) (copies n (C A.1)) +
      v * effectProb (P A) (copies n B) ≤ q A.1 ^ n :=
    one_sided_trace_test n (C A.1) B (hC A.1) hB.1 u (s A.1) (hs A.1)
  have hα (A : (↥F)) : effectProb (1 - P A) (copies n (C A.1)) ≤ η := by
    have hp := effect_prob_nonneg (copies_psd (n := n) hB.1) (hP A).1.1
    exact (le_add_of_nonneg_right (mul_nonneg hv.le hp)).trans ((ht A).trans (hn A).le)
  have hβ (A : (↥F)) : effectProb (P A) (copies n B) ≤ η / v := by
    have hp := effect_prob_nonneg (copies_psd (n := n) (hC A.1)) (hP A).1.2
    apply (le_div_iff₀ hv).mpr
    rw [mul_comm]
    exact (le_add_of_nonneg_left hp).trans ((ht A).trans (hn A).le)
  have hcoef : 0 < c / (1 + c) := by positivity
  have hcoef' : c / (1 + c) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hcoeff : 1 - c / (1 + c) ≤ eps / 2 := by
    have hden : 0 < 1 + c := by positivity
    have hEq : 1 - c / (1 + c) = 1 / (1 + c) := by field_simp; ring
    rw [hEq, div_le_iff₀ hden]
    have hh : eps * c = 2 := by dsimp [c]; field_simp
    nlinarith
  obtain ⟨T, hT, hT_sum, hT_ge⟩ := merge_projections P hP c hc
  refine ⟨T, hT, ?_, ?_⟩
  · intro A hA
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hF hA)
    obtain ⟨hjF, hjA⟩ := mem_iUnion.mp hj
    let x : (↥F) := ⟨j, hjF⟩
    have hdom : A ≤ C j := ball_le_bump (hDens j j.2).1.isHermitian
      (hDens A hA).1.isHermitian hjA
    have herror := (ep_mono_right (hP x).1.2 (copies_mono (n := n) (hDens A hA).1.nonneg hdom)).trans (hα x)
    have hprob := ep_mono_left (copies_psd (n := n) (hDens A hA).1) (hT_ge x)
    rw [ep_smul] at hprob
    rw [ep_sub, ep_one (copies_density (hDens A hA))] at herror ⊢
    have hεη : η ≤ eps / 2 := min_le_left _ _
    have hη0 := hη.le
    nlinarith [mul_nonneg hη0 (sub_nonneg.mpr hcoef')]
  · apply (ep_mono_left (copies_psd (n := n) hB.1) hT_sum).trans
    rw [ep_smul, ep_sum]
    calc
      c * ∑ A, effectProb (P A) (copies n B) ≤ c * ∑ _A : (↥F), (η / v) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => hβ A) hc.le
      _ ≤ 1 / v := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        have hη' := min_le_right (eps / 2) ((1 + c * F.card)⁻¹)
        have hden : 0 < 1 + c * (F.card : ℝ) := by positivity
        have hh := (le_div_iff₀ hden).mp (by simpa only [one_div] using hη' : η ≤ 1 / (1 + c * F.card))
        apply (le_div_iff₀ hv).mpr
        field_simp [hv.ne']
        nlinarith [hη.le]
      _ = _ := by rw [one_div, ← Real.exp_neg]

private lemma testingBits_lower {S : Set (Mat I)} {B : Mat I} (hB : IsDensityMatrix B)
    {eps u : ℝ} {n : ℕ} (hn : 0 < n)
    (h : ∃ T : Mat (Fin n → I), IsEffect T ∧
        (∀ A ∈ S, effectProb (1 - T) (copies n A) ≤ eps) ∧
        effectProb T (copies n B) ≤ Real.exp (-(n * u))) :
    ENNReal.ofReal (u / Real.log 2) ≤ testingBits (iidNull S n) (copies n B) eps / (n : ℝ≥0∞) := by
  obtain ⟨T, hT, hS, hβ⟩ := h
  let T' : {T : Mat (Fin n → I) // IsEffect T ∧ ∀ A ∈ iidNull S n, effectProb (1 - T) A ≤ eps} :=
    ⟨T, hT, fun _ ⟨A, hA, hEq⟩ => hEq ▸ hS A hA⟩
  have hi := le_iSup (fun t : {T : Mat (Fin n → I) // IsEffect T ∧ ∀ A ∈ iidNull S n,
      effectProb (1 - T) A ≤ eps} => if effectProb t.1 (copies n B) = 0 then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal (- Real.logb 2 (effectProb t.1 (copies n B)))) T'
  have hmul : ENNReal.ofReal (u / Real.log 2) * (n : ℝ≥0∞) ≤ testingBits (iidNull S n) (copies n B) eps := by
    apply le_trans _ hi
    change _ ≤ if effectProb T (copies n B) = 0 then ⊤ else _
    split_ifs with hz
    · exact le_top
    · have hp := (effect_prob_nonneg (copies_psd (n := n) hB.1) hT.1).lt_of_ne' hz
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' (Nat.cast_nonneg n)]
      apply ENNReal.ofReal_le_ofReal
      have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog := Real.log_le_log hp hβ
      rw [Real.log_exp] at hlog
      rw [Real.logb, ← neg_div, le_div_iff₀ hl]
      calc
        _ = (n : ℝ) * u := by field_simp
        _ ≤ _ := by linarith
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hn.ne')) (Or.inl (ENNReal.natCast_ne_top n))).2 hmul

end Cover

section Converse

open Filter Topology Set
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma mixed_entry_split (U W : Matrix.unitaryGroup I ℂ) (T : Mat I) (j i : I) :
    overlap U W j i ≤ 2 * (Complex.normSq (((W : Mat I)ᴴ * T * (U : Mat I)) j i) +
      Complex.normSq (((W : Mat I)ᴴ * (1 - T) * (U : Mat I)) j i)) := by
  let x := ((W : Mat I)ᴴ * T * (U : Mat I)) j i
  let y := ((W : Mat I)ᴴ * (1 - T) * (U : Mat I)) j i
  have he : (W : Mat I)ᴴ * (U : Mat I) =
      (W : Mat I)ᴴ * T * (U : Mat I) + (W : Mat I)ᴴ * (1 - T) * (U : Mat I) := by noncomm_ring
  unfold overlap
  rw [he, Matrix.add_apply]
  change Complex.normSq (x + y) ≤ 2 * (Complex.normSq x + Complex.normSq y)
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg (x.re - y.re), sq_nonneg (x.im - y.im)]

private lemma column_norm_sq (U W : Matrix.unitaryGroup I ℂ) {T : Mat I}
    (hT : T.IsHermitian) (i : I) :
    ∑ j, Complex.normSq (((W : Mat I)ᴴ * T * (U : Mat I)) j i) =
      weightDiag U (T * T) i := by
  let M := (W : Mat I)ᴴ * T * (U : Mat I)
  have hM : Mᴴ * M = (U : Mat I)ᴴ * (T * T) * (U : Mat I) := by
    dsimp only [M]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hT.eq]
    calc
      _ = (U : Mat I)ᴴ * T * ((W : Mat I) * (W : Mat I)ᴴ) * T * (U : Mat I) := by noncomm_ring
      _ = _ := by rw [unitary_right, mul_one, mul_assoc ((U : Mat I)ᴴ) T T]
  have h := congrArg (fun N : Mat I => (N i i).re) hM
  change ((Mᴴ * M) i i).re = _ at h
  rw [Matrix.mul_apply] at h
  simpa only [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.re_sum, Complex.ofReal_re, M, weightDiag] using h

private lemma row_norm_sq (U W : Matrix.unitaryGroup I ℂ) {T : Mat I}
    (hT : T.IsHermitian) (j : I) :
    ∑ i, Complex.normSq (((W : Mat I)ᴴ * T * (U : Mat I)) j i) =
      weightDiag W (T * T) j := by
  let M := (W : Mat I)ᴴ * T * (U : Mat I)
  have hM : M * Mᴴ = (W : Mat I)ᴴ * (T * T) * (W : Mat I) := by
    dsimp only [M]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hT.eq]
    calc
      _ = (W : Mat I)ᴴ * T * ((U : Mat I) * (U : Mat I)ᴴ) * T * (W : Mat I) := by noncomm_ring
      _ = _ := by rw [unitary_right, mul_one, mul_assoc ((W : Mat I)ᴴ) T T]
  have h := congrArg (fun N : Mat I => (N j j).re) hM
  change ((M * Mᴴ) j j).re = _ at h
  rw [Matrix.mul_apply] at h
  simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re, M, weightDiag] using h

private lemma effect_sq_le {P : Mat I} (hP : IsEffect P) : P * P ≤ P := by
  have hh := hP.1.isHermitian
  have hpos : 0 ≤ P := hP.1.nonneg
  have hle : P ≤ 1 := Matrix.le_iff.mpr hP.2
  have hspec (t : ℝ) (ht : t ∈ spectrum ℝ P) : 0 ≤ t ∧ t ≤ 1 := by
    refine ⟨spectrum_nonneg_of_nonneg hpos ht, ?_⟩
    have h := (cfc_le_algebraMap_iff (fun x : ℝ => x) 1 P continuousOn_id hh.isSelfAdjoint).1
      (by rw [cfc_id' ℝ P hh.isSelfAdjoint, map_one]; exact hle)
    exact h t ht
  have hc : cfc (fun x : ℝ => x * x) P = P * P := by
    rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) P continuousOn_id continuousOn_id,
      cfc_id' ℝ P hh.isSelfAdjoint]
  conv_lhs => rw [← hc]
  conv_rhs => rw [← cfc_id' ℝ P hh.isSelfAdjoint]
  apply (cfc_le_iff (fun x : ℝ => x * x) (fun x : ℝ => x) P
    (continuous_id.mul continuous_id).continuousOn continuousOn_id hh.isSelfAdjoint).2
  intro t ht
  exact (mul_le_mul_of_nonneg_left (hspec t ht).2 (hspec t ht).1).trans_eq (mul_one t)

private lemma spectral_quantum_bound {T : Mat I} (hT : IsEffect T)
    (U W : Matrix.unitaryGroup I ℂ) (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) {c : ℝ} (hc : 0 ≤ c) :
    ∑ j, ∑ i, overlap U W j i * min (a i) (c * b j) ≤
      2 * (effectProb (1 - T) (conjU U (realDiag a)) + c * effectProb T (conjU W (realDiag b))) := by
  let M (P : Mat I) (j i : I) := Complex.normSq (((W : Mat I)ᴴ * P * (U : Mat I)) j i)
  have hM (P : Mat I) (j i : I) : 0 ≤ M P j i := Complex.normSq_nonneg _
  have hcomp : IsEffect (1 - T) := ⟨hT.2, by simpa using hT.1⟩
  have hA (j i : I) : overlap U W j i * min (a i) (c * b j) ≤
      2 * (M (1 - T) j i * a i + c * (M T j i * b j)) := by
    have hp : 0 ≤ min (a i) (c * b j) := le_min (ha i) (mul_nonneg hc (hb j))
    calc
      _ ≤ (2 * (M T j i + M (1 - T) j i)) * min (a i) (c * b j) :=
        mul_le_mul_of_nonneg_right (mixed_entry_split U W T j i) hp
      _ = 2 * (M (1 - T) j i * min (a i) (c * b j) + M T j i * min (a i) (c * b j)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hM _ j i)
        · rw [mul_left_comm c]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hM _ j i)
  have hsumL : ∑ j, ∑ i, M (1 - T) j i * a i = effectProb ((1 - T) * (1 - T)) (conjU U (realDiag a)) := by
    rw [effectProb, trace_conjDiag, Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * a i) (column_norm_sq U W hT.2.isHermitian i)
  have hsumR : ∑ j, ∑ i, M T j i * b j = effectProb (T * T) (conjU W (realDiag b)) := by
    rw [effectProb, trace_conjDiag]
    simp_rw [← Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * b j) (row_norm_sq U W hT.1.isHermitian j)
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hA j i).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, hsumL, hsumR]
  gcongr
  · exact ep_mono_left (conjU_psd U (diag_psd ha)) (effect_sq_le hcomp)
  · exact ep_mono_left (conjU_psd W (diag_psd hb)) (effect_sq_le hT)

private lemma scalar_spectral_bound {a b w γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hs : b = 0 → w * a = 0) (hγ : 0 ≤ γ) :
    γ * (w * a - w * min a (Real.exp γ * b)) ≤ w * a * (Real.log a - Real.log b) + w * b := by
  by_cases ha0 : a = 0
  · simp [ha0, min_eq_left (mul_nonneg (Real.exp_pos _).le hb), mul_nonneg hw hb]
  by_cases hb0 : b = 0
  · simp [hb0, hs hb0, min_eq_right ha]
  have ha' : 0 < a := ha.lt_of_ne' ha0
  have hb' : 0 < b := hb.lt_of_ne' hb0
  by_cases h : a ≤ Real.exp γ * b
  · rw [min_eq_left h, sub_self, mul_zero]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb' ha')
    rw [Real.log_div hb0 ha0] at hlog
    have hlog' := (le_div_iff₀ ha').mp (show Real.log b - Real.log a + 1 ≤ b / a by linarith)
    have hs' : 0 ≤ a * (Real.log a - Real.log b) + b := by nlinarith
    simpa [mul_add, mul_assoc] using mul_nonneg hw hs'
  · have hmin : 0 ≤ min a (Real.exp γ * b) := le_min ha (mul_nonneg (Real.exp_pos _).le hb)
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hb') (lt_of_not_ge h).le
    rw [Real.log_mul (Real.exp_ne_zero _) hb0, Real.log_exp] at hlog
    calc
      _ ≤ γ * (w * a) := mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hw hmin)) hγ
      _ ≤ w * a * (Real.log a - Real.log b) := by
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hw ha)
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hw hb)

/-- The lower classical spectral overlap bounds every test's tilted error. -/
private lemma spectral_test_weak_converse {A B T : Mat I} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B)
    (hs : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) (hT : IsEffect T)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    γ * (1 - 2 * (effectProb (1 - T) A + Real.exp γ * effectProb T B)) ≤ entropyTrace A B + 1 := by
  let U := hA.1.isHermitian.eigenvectorUnitary
  let W := hB.1.isHermitian.eigenvectorUnitary
  let a := hA.1.isHermitian.eigenvalues
  let b := hB.1.isHermitian.eigenvalues
  have ea : A = conjU U (realDiag a) := hA.1.isHermitian.spectral_theorem
  have eb : B = conjU W (realDiag b) := hB.1.isHermitian.spectral_theorem
  have ha : ∀ i, 0 ≤ a i := hA.1.eigenvalues_nonneg
  have hb : ∀ j, 0 ≤ b j := hB.1.eigenvalues_nonneg
  have hp (j i : I) (hj : b j = 0) : overlap U W j i * a i = 0 := by
    have hz := (kernel_weight W b hA.1).mp (eb ▸ hs) j hj
    rw [ea, weight_overlap] at hz
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (overlap_nonneg U W j i) (ha i))).mp
      hz i (Finset.mem_univ i)
  have hsumA : ∑ j, ∑ i, overlap U W j i * a i = 1 :=
    (spectral_mass U W a).trans (density_eigen_sum hA)
  have hsumB : ∑ j, ∑ i, overlap U W j i * b j = 1 := by
    simp only [← Finset.sum_mul, overlap_row, one_mul]
    exact density_eigen_sum hB
  have he : entropyTrace A B = ∑ j, ∑ i,
      overlap U W j i * a i * (Real.log (a i) - Real.log (b j)) := by
    rw [ea, eb]
    exact entropy_spectral U W a b ha
  have hsums := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      scalar_spectral_bound (ha i) (hb j) (overlap_nonneg U W j i) (hp j i) hγ
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsumA, ← he, hsumB] at hsums
  refine le_trans ?_ hsums
  gcongr
  rw [ea, eb]
  exact spectral_quantum_bound hT U W a b ha hb (Real.exp_pos _).le

end Converse

section Uniform

open Filter Topology Set
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

private lemma finite_bits_bound {A B : Mat I} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B)
    {d : ℝ} (hd : 0 ≤ d) (h : relativeBits A B ≤ ENNReal.ofReal d) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin ∧ entropyTrace A B ≤ d * Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [relativeBits_supportedDef hA hB] at h
  split_ifs at h with hs
  · rw [← ENNReal.ofReal_div_of_pos hlog] at h
    exact ⟨hs, (div_le_iff₀ hlog).mp ((ENNReal.ofReal_le_ofReal_iff hd).mp h)⟩
  · rw [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at h
    exact False.elim (not_le_of_gt ENNReal.ofReal_lt_top h)

private lemma entropy_copies (n : ℕ) {A B : Mat I} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B)
    (hs : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    LinearMap.ker (copies n B).mulVecLin ≤ LinearMap.ker (copies n A).mulVecLin ∧
      entropyTrace (copies n A) (copies n B) = (n : ℝ) * entropyTrace A B := by
  constructor
  · exact (ker_tensor_iff (Equiv.refl (Fin n → I)) (A := fun _ => A) (B := fun _ => B)
      (fun _ => hA) (fun _ => hB)).2 (fun _ => hs)
  · change entropyTrace (matTensor (Equiv.refl (Fin n → I)) (fun _ => A))
        (matTensor (Equiv.refl (Fin n → I)) (fun _ => B)) = _
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      entropyTrace_tensor (Equiv.refl (Fin n → I)) (A := fun _ => A) (B := fun _ => B)
        (fun _ => hA) (fun _ => hB) (fun _ => hs)

/-- A single tolerance and block-length bound work for all pairs below a finite entropy bound. -/
private lemma uniform_converse {d u : ℝ} (hd : 0 ≤ d) (hu : d < u) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ᶠ n : ℕ in atTop, ∀ (A B : Mat I),
      IsDensityMatrix A → IsDensityMatrix B → relativeBits A B ≤ ENNReal.ofReal d →
      ∀ T : Mat (Fin n → I), IsEffect T → effectProb (1 - T) (copies n A) ≤ e₀ →
      Real.exp (-(n * u * Real.log 2)) < effectProb T (copies n B) := by
  let v := (d + u) / 2
  have hv : 0 < v := by dsimp [v]; linarith
  have hdv : d < v := by dsimp [v]; linarith
  have hvu : v < u := by dsimp [v]; linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let e₀ := (v - d) / (8 * v)
  have he₀ : 0 < e₀ := div_pos (sub_pos.mpr hdv) (by positivity)
  refine ⟨e₀, he₀, ?_⟩
  have hcoef : v * (1 - 4 * e₀) = (v + d) / 2 := by
    dsimp only [e₀]
    field_simp [hv.ne']
    ring
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n : ℕ in atTop, Real.exp ((v - u) * Real.log 2 * n) < e₀ :=
    (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (mul_neg_of_neg_of_pos
      (sub_neg.mpr hvu) hlog)).mpr hnat)).eventually_lt_const he₀
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 < ((v - d) / 2 * Real.log 2) * n :=
    (tendsto_atTop.mp (Tendsto.const_mul_atTop (mul_pos (half_pos (sub_pos.mpr hdv)) hlog) hnat) 2).mono
      fun _ h => lt_of_lt_of_le (by norm_num) h
  filter_upwards [hsmall, hlarge] with n hn hbig A B hA hB hAB T hT hα
  let γ : ℝ := n * v * Real.log 2
  have hγ : 0 ≤ γ := by positivity
  obtain ⟨hs, hD⟩ := finite_bits_bound hA hB hd hAB
  obtain ⟨hsn, hDn⟩ := entropy_copies n hA hB hs
  have hc := spectral_test_weak_converse (copies_density hA) (copies_density hB) hsn hT hγ
  rw [hDn] at hc
  have hDn' := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg n)
  by_contra! hβ
  have hb : Real.exp γ * effectProb T (copies n B) ≤ e₀ := by
    calc
      _ ≤ Real.exp γ * Real.exp (-(n * u * Real.log 2)) :=
        mul_le_mul_of_nonneg_left hβ (Real.exp_pos _).le
      _ = Real.exp ((v - u) * Real.log 2 * n) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [γ]
        ring
      _ ≤ e₀ := hn.le
  have hh : γ * (1 - 4 * e₀) ≤ γ * (1 - 2 *
      (effectProb (1 - T) (copies n A) + Real.exp γ * effectProb T (copies n B))) :=
    mul_le_mul_of_nonneg_left (by linarith) hγ
  have hcalc : γ * (1 - 4 * e₀) = (n : ℝ) * ((v + d) / 2) * Real.log 2 := by
    dsimp only [γ]
    rw [show (n : ℝ) * v * Real.log 2 * (1 - 4 * e₀) = n * (v * (1 - 4 * e₀)) * Real.log 2 by ring,
      hcoef]
  rw [hcalc] at hh
  linarith only [hh, hc, hDn', hbig]

private lemma testingBits_upper {S : Set (Mat I)} {A B : Mat I} {eps u : ℝ} {n : ℕ}
    (hA : A ∈ S) (hn : 0 < n) (h : ∀ T : Mat (Fin n → I), IsEffect T →
      effectProb (1 - T) (copies n A) ≤ eps →
      Real.exp (-(n * u * Real.log 2)) < effectProb T (copies n B)) :
    testingBits (iidNull S n) (copies n B) eps / (n : ℝ≥0∞) ≤ ENNReal.ofReal u := by
  apply (ENNReal.div_le_iff (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)).mpr
  unfold testingBits
  apply iSup_le
  intro T
  have ht := h T.1 T.2.1 (T.2.2 _ ⟨A, hA, rfl⟩)
  have hp := (Real.exp_pos _).trans ht
  rw [if_neg hp.ne', ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' (Nat.cast_nonneg n)]
  apply ENNReal.ofReal_le_ofReal
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (Real.exp_pos _) ht.le
  rw [Real.log_exp] at hlog
  rw [Real.logb, ← neg_div, div_le_iff₀ hl]
  linarith only [hlog, show u * n * Real.log 2 = n * u * Real.log 2 by ring]

end Uniform

section ChannelStein

open Filter Topology Set

private lemma blockRate_iid {a b r : ℕ} (R : Set (Maps a b)) (N : Maps a b)
    (m : ℕ) (eps : ℝ) :
    blockRate r R N 1 (admissible r a 1 .unrestricted) m eps =
      (⨆ X : admissible r a 1 .unrestricted, testingBits
        (iidNull ((fun Φ : Maps a b => output r 1 Φ X.1) '' R) (m + 1))
        (copies (m + 1) (output r 1 N X.1)) eps) / (m + 1 : ℕ) := by
  unfold blockRate
  rw [one_mul]
  have heq (X : admissible r a 1 .unrestricted) :
      {Y | ∃ Φ ∈ R, Y = copies (m + 1) (output r 1 Φ X.1)} =
        iidNull ((fun Φ : Maps a b => output r 1 Φ X.1) '' R) (m + 1) := by
    ext Y
    constructor
    · rintro ⟨Φ, hΦ, rfl⟩
      exact ⟨_, ⟨Φ, hΦ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨Φ, hΦ, rfl⟩, rfl⟩
      exact ⟨Φ, hΦ, rfl⟩
  simp_rw [heq]

private lemma finiteValue_iid {a b r : ℕ} (R : Set (Maps a b)) (N : Maps a b) :
    finiteValue r R N 1 .unrestricted =
      ⨆ X : admissible r a 1 .unrestricted,
        ⨅ Φ : R, relativeBits (output r 1 Φ.1 X.1) (output r 1 N X.1) := by
  simp [finiteValue]

set_option maxHeartbeats 1600000 in
private lemma oneUseStein {a b r : ℕ} {R : Set (Maps a b)} {N : Maps a b}
    (hr : 0 < r) (h : Setting R N) : FiniteLetter r R N 1 .unrestricted := by
  have hb := h.2.1
  have hcompact := IidStein.R_compact h.2.2.2.1 h.2.2.2.2.2.1
  have hN := h.2.2.2.2.2.2.1
  have hR := h.2.2.2.2.2.1
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let _ : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  let P := admissible r a 1 .unrestricted
  let D := finiteValue r R N 1 .unrestricted
  have hmin := IidStein.minimumAttained_of_setting h r 1 .unrestricted
  have hpos (X : P) : IsDensityMatrix X.1 := X.2.1
  have houtput (X : P) (Φ : Maps a b) (hΦ : IsChannel Φ) : IsDensityMatrix (output r 1 Φ X.1) :=
    IidStein.out_density hΦ (hpos X)
  have hshift := tendsto_add_atTop_nat 1
  have hLo (u : ℝ≥0∞) (hu : u < D) :
      ∀ᶠ eps in 𝓝[Ioo (0 : ℝ) 1] 0, ∀ᶠ m in atTop, u ≤ blockRate r R N 1 P m eps := by
    have hufin : u ≠ ⊤ := ne_top_of_lt hu
    let w := u.toReal * Real.log 2
    have hwnonneg : 0 ≤ w := mul_nonneg ENNReal.toReal_nonneg (Real.log_pos (by norm_num)).le
    have hw : ENNReal.ofReal (w / Real.log 2) = u := by
      rw [show w / Real.log 2 = u.toReal from mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne',
        ENNReal.ofReal_toReal hufin]
    have hex : ∃ X : P, u < ⨅ Φ : R, relativeBits (output r 1 Φ.1 X.1) (output r 1 N X.1) := by
      by_contra! hnone
      exact (not_le_of_gt hu) (by simpa only [D, finiteValue_iid] using iSup_le hnone)
    obtain ⟨X, hX⟩ := hex
    let f (Φ : Maps a b) := output r 1 Φ X.1
    have hf : Continuous f := IidStein.cont_output _
    have hlt : ∀ A ∈ f '' R, ENNReal.ofReal (w / Real.log 2) < relativeBits A (f N) := by
      rintro A ⟨Φ, hΦ, rfl⟩
      rw [hw]
      exact hX.trans_le (iInf_le _ (⟨Φ, hΦ⟩ : R))
    have hDens : ∀ A ∈ f '' R, IsDensityMatrix A := by
      rintro A ⟨Φ, hΦ, rfl⟩
      exact houtput X Φ (hR Φ hΦ)
    refine IidStein.atError_eventually _ fun eps heps => ?_
    have he := Filter.Tendsto.eventually hshift
      (compact_direct (hcompact.image hf) hDens (houtput X N hN) w hwnonneg hlt heps.1)
    filter_upwards [he] with m hm
    have hlow := testingBits_lower (houtput X N hN) (Nat.succ_pos m) hm
    rw [hw] at hlow
    rw [blockRate_iid]
    refine hlow.trans ?_
    exact ENNReal.div_le_div_right (le_iSup _ X) _
  have hHi (u : ℝ≥0∞) (hu : D < u) :
      ∀ᶠ eps in 𝓝[Ioo (0 : ℝ) 1] 0, ∀ᶠ m in atTop, blockRate r R N 1 P m eps ≤ u := by
    by_cases hutop : u = ⊤
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hutop ▸ le_top
    have hdtop : D ≠ ⊤ := ne_top_of_lt hu
    have hu' := (ENNReal.toReal_lt_toReal hdtop hutop).2 hu
    obtain ⟨e₀, he₀, hbound⟩ := uniform_converse (I := Reg r b 1) ENNReal.toReal_nonneg hu'
    have hevent := Filter.Tendsto.eventually hshift hbound
    have heps : ∀ᶠ eps in 𝓝[Ioo (0 : ℝ) 1] 0, eps < e₀ :=
      (eventually_lt_nhds he₀).filter_mono nhdsWithin_le_nhds
    filter_upwards [heps] with eps hε
    filter_upwards [hevent] with m hm
    rw [blockRate_iid]
    have hd : ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
    have hbnd (X : P) : testingBits
        (iidNull ((fun Φ : Maps a b => output r 1 Φ X.1) '' R) (m + 1))
        (copies (m + 1) (output r 1 N X.1)) eps / (m + 1 : ℝ≥0∞) ≤ u := by
      obtain ⟨Φ, hΦ, hΦmin⟩ := hmin X X.2
      have hv : relativeBits (output r 1 Φ X.1) (output r 1 N X.1) ≤ D := by
        dsimp only [D]
        rw [finiteValue_iid]
        let objective (Y : P) := ⨅ Ψ : R,
          relativeBits (output r 1 Ψ.1 Y.1) (output r 1 N Y.1)
        have hle : relativeBits (output r 1 Φ X.1) (output r 1 N X.1) ≤ objective X :=
          le_iInf fun Ψ : R => hΦmin Ψ Ψ.2
        exact hle.trans (le_iSup objective X)
      have hbnd := hm _ _ (houtput X Φ (hR Φ hΦ)) (houtput X N hN)
        ((ENNReal.ofReal_toReal hdtop).symm ▸ hv)
      have hf := testingBits_upper (S := (fun Ψ : Maps a b => output r 1 Ψ X.1) '' R)
        (B := output r 1 N X.1) (eps := eps) (n := m + 1)
        ⟨Φ, hΦ, rfl⟩ (Nat.succ_pos m) (fun T hT hT' => hbnd T hT (hT'.trans hε.le))
      simpa only [ENNReal.ofReal_toReal hutop, Nat.cast_add, Nat.cast_one] using hf
    apply (ENNReal.div_le_iff hd (ENNReal.natCast_ne_top (m + 1))).mpr
    apply iSup_le
    intro X
    apply (ENNReal.div_le_iff hd (ENNReal.natCast_ne_top (m + 1))).mp
    simpa only [Nat.cast_add, Nat.cast_one] using hbnd X
  obtain ⟨hstein, hop⟩ := IidStein.stein_of_bounds hLo hHi
  exact ⟨hstein, hop, hmin⟩

end ChannelStein

end IidSteinSpectrum

open QAlgorithms.Papers.Independent.Information100.P60 in
theorem solution {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b) (h : Setting R N) :
    FiniteLetter a R N 1 .unrestricted ∧ FiniteLetter 1 R N 1 .unrestricted :=
  ⟨IidSteinSpectrum.oneUseStein h.1 h, IidSteinSpectrum.oneUseStein (by norm_num) h⟩
