-- Prove2me | Definitions.hex_d7.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHSMTransport
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHSMTransport
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:46:06.400052+00:00
-- url     : https://prove2.me/theorems/d78c3ae7-f17f-46bd-af29-83d83aeecb91
-- title:
--   PHSMTransport
-- statement:
--   Definitions and structural lemmas for PHSMTransport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHSMTransport.lean

import Mathlib
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ff.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHSMTransport
import Definitions.hex_24.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKrullDimMatAct
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d5.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomogIdeal_coordIdeal
import Theorems.hex_8e.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_matAct_eq_zero_iff
import Theorems.hex_0f.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_matAct_matAct
import Theorems.hex_f0.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_matAct_smul
import Theorems.hex_e4.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_pts_matAct_gen
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
namespace HSMTransport
section Subst
variable {J : Type} [Fintype J]
def intAct {S : Type*} [CommRing S] (M : J → J → ℤ) (v : J → S) : J → S :=
  fun i => ∑ j, (M i j : S) * v j
def subZ (M : J → J → ℤ) : MvPolynomial J ℤ →ₐ[ℤ] MvPolynomial J ℤ :=
  bind₁ fun i => ∑ j, C (M i j) * X j
def subC (M : J → J → ℤ) : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial J ℂ :=
  bind₁ fun i => ∑ j, C (M i j : ℂ) * X j
theorem eval_subC (M : J → J → ℤ) (z : J → ℂ) (h : MvPolynomial J ℂ) :
    eval z (subC M h) = eval (intAct M z) h := by
  have e : (fun i => aeval z (∑ j, C (M i j : ℂ) * X j : MvPolynomial J ℂ)) = intAct M z := by
    funext i
    simp [intAct]
  show aeval z (subC M h) = aeval (intAct M z) h
  rw [subC, aeval_bind₁, e]
theorem coneMap_subZ {Ω : Type} [Field Ω] (M : J → J → ℤ) (v : J → Ω) (g : MvPolynomial J ℤ) :
    coneMap ℤ v (subZ M g) = coneMap ℤ (intAct M v) g := by
  have h : (coneMap ℤ v).comp (subZ M) = coneMap ℤ (intAct M v) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [subZ, coneMap, intAct, Finset.sum_mul, mul_assoc]
  rw [← AlgHom.comp_apply, h]
theorem map_subZ (M : J → J → ℤ) (g : MvPolynomial J ℤ) :
    map (Int.castRingHom ℂ) (subZ M g) = subC M (map (Int.castRingHom ℂ) g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [subZ, subC]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, map_X]
    congr 1
    simp [subZ, subC]
def dirD (z w : J → ℂ) (h : MvPolynomial J ℂ) : ℂ :=
  ∑ i, eval z (pderiv i h) * w i
theorem dirD_add (z w : J → ℂ) (p q : MvPolynomial J ℂ) : dirD z w (p + q) = dirD z w p + dirD z w q := by
  simp only [dirD, map_add, add_mul, Finset.sum_add_distrib]
theorem dirD_mul (z w : J → ℂ) (p q : MvPolynomial J ℂ) :
    dirD z w (p * q) = eval z p * dirD z w q + eval z q * dirD z w p := by
  simp only [dirD, pderiv_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem dirD_C (z w : J → ℂ) (a : ℂ) : dirD z w (C a) = 0 := by
  simp [dirD]
theorem dirD_X (z w : J → ℂ) (n : J) : dirD z w (X n) = w n := by
  classical
  rw [dirD, Finset.sum_eq_single n (fun i _ hi => by rw [pderiv_X_of_ne (Ne.symm hi), map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ n) h), pderiv_X_self, map_one, one_mul]
theorem dirD_sum (z w : J → ℂ) {α : Type} (s : Finset α) (f : α → MvPolynomial J ℂ) :
    dirD z w (∑ a ∈ s, f a) = ∑ a ∈ s, dirD z w (f a) := by
  simp only [dirD, map_sum, Finset.sum_mul]
  exact Finset.sum_comm
theorem dirD_subC (M : J → J → ℤ) (z w : J → ℂ) (h : MvPolynomial J ℂ) :
    dirD z w (subC M h) = dirD (intAct M z) (intAct M w) h := by
  induction h using MvPolynomial.induction_on with
  | C a => simp only [subC, bind₁_C_right, dirD_C]
  | add p q hp hq => rw [map_add, dirD_add, dirD_add, hp, hq]
  | mul_X p n hp =>
    have hX : subC M (X n) = ∑ j, C (M n j : ℂ) * X j := by simp [subC]
    have h1 : dirD z w (∑ j, C (M n j : ℂ) * X j) = intAct M w n := by
      rw [dirD_sum]
      simp only [dirD_mul, dirD_C, dirD_X, eval_C, eval_X]
      simp [intAct]
    have h2 : eval z (∑ j, C (M n j : ℂ) * X j) = intAct M z n := by simp [intAct]
    rw [map_mul, dirD_mul, dirD_mul, hp, eval_subC, hX, h1, h2, dirD_X, eval_X]
theorem intAct_eq {Ω : Type*} [Field Ω] [CharZero Ω] {B' : Matrix J J ℚ} {c : ℕ} {M : J → J → ℤ}
    (hM : ∀ i j, (c : ℚ) * B' i j = M i j) (v : J → Ω) : intAct M v = (c : Ω) • matAct B' v := by
  funext i
  simp only [intAct, matAct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Rat.cast_intCast, ← hM]
  push_cast
  ring
theorem intAct_eqC {B' : Matrix J J ℚ} {c : ℕ} {M : J → J → ℤ}
    (hM : ∀ i j, (c : ℚ) * B' i j = M i j) (z : J → ℂ) : intAct M z = (c : ℂ) • matActC B' z :=
  intAct_eq hM z
theorem coordIdeal_const_mul {Ω : Type} [Field Ω] {c : Ω} (hc : c ≠ 0) (x : J → Ω) :
    coordIdeal ℤ (fun i => c * x i) = coordIdeal ℤ x := by
  have key : ((Polynomial.aeval (Polynomial.C c * Polynomial.X : Polynomial Ω)).restrictScalars ℤ).comp
      (coneMap ℤ x) = coneMap ℤ (fun i => c * x i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [coneMap, Polynomial.C_mul]
    ring
  have back : ∀ p : Polynomial Ω,
      (Polynomial.aeval (Polynomial.C c * Polynomial.X) p).comp (Polynomial.C c⁻¹ * Polynomial.X) = p := by
    intro p
    rw [← Polynomial.comp_eq_aeval, Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, one_mul,
      Polynomial.comp_X]
  ext f
  show f ∈ RingHom.ker (coneMap ℤ _) ↔ f ∈ RingHom.ker (coneMap ℤ x)
  rw [RingHom.mem_ker, RingHom.mem_ker, ← key, AlgHom.comp_apply, AlgHom.restrictScalars_apply]
  constructor
  · intro h0
    rw [← back (coneMap ℤ x f), h0, Polynomial.zero_comp]
  · intro h0
    rw [h0, map_zero]
theorem subZ_mem_coordIdeal_iff {Ω : Type} [Field Ω] [CharZero Ω] [DecidableEq J] {B B' : Matrix J J ℚ}
    (hB'B : B' * B = 1) {c : ℕ} (hc : c ≠ 0) {M : J → J → ℤ} (hM : ∀ i j, (c : ℚ) * B' i j = M i j)
    (v : J → Ω) (g : MvPolynomial J ℤ) : subZ M g ∈ coordIdeal ℤ (matAct B v) ↔ g ∈ coordIdeal ℤ v := by
  have e : intAct M (matAct B v) = fun i => (c : Ω) * v i := by
    rw [intAct_eq hM, matAct_matAct hB'B]
    rfl
  show subZ M g ∈ RingHom.ker (coneMap ℤ _) ↔ _
  rw [RingHom.mem_ker, coneMap_subZ, e, ← RingHom.mem_ker]
  change g ∈ coordIdeal ℤ (fun i => (c : Ω) * v i) ↔ _
  rw [coordIdeal_const_mul (Nat.cast_ne_zero.2 hc)]
theorem matActC_conjPt (A : Matrix J J ℚ) (z : J → ℂ) : matActC A (conjPt z) = conjPt (matActC A z) := by
  funext i
  simp [matActC, conjPt, map_sum, map_mul]
theorem contDiff_matActC {k : WithTop ℕ∞} (A : Matrix J J ℚ) : ContDiff ℝ k (matActC A) := by
  refine contDiff_pi.2 fun i => ?_
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ ℂ j)
theorem linearIndependent_matAct {Ω : Type} [Field Ω] [CharZero Ω] [DecidableEq J] {A A' : Matrix J J ℚ} (h : A * A' = 1)
    {x : J → Ω} (hx : LinearIndependent ℤ x) : LinearIndependent ℤ (matAct A x) := by
  rw [LinearIndependent.iff_fractionRing ℤ ℚ] at hx ⊢
  rw [Fintype.linearIndependent_iff] at hx ⊢
  intro g hg
  have hsum : ∑ j, (Matrix.vecMul g A j) • x j = 0 := by
    rw [← hg]
    simp only [matAct, Matrix.vecMul, dotProduct, Finset.smul_sum, Finset.sum_smul, Rat.smul_def,
      Rat.cast_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h0 : Matrix.vecMul g A = 0 := funext (hx _ hsum)
  have hg' : g = Matrix.vecMul (Matrix.vecMul g A) A' := by rw [Matrix.vecMul_vecMul, h, Matrix.vecMul_one]
  intro i
  rw [hg', h0, Matrix.zero_vecMul]
  rfl
end Subst
section Levi
variable {J : Type} [Fintype J]
def clmAct (M : J → J → ℤ) : (J → ℂ) →L[ℂ] (J → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.of fun i j => (M i j : ℂ)))
theorem clmAct_apply (M : J → J → ℤ) (z : J → ℂ) : clmAct M z = intAct M z := by
  funext i
  simp [clmAct, intAct, Matrix.mulVec, dotProduct]
theorem fderiv2_comp (φ : (J → ℂ) → ℝ) (L : (J → ℂ) →L[ℂ] (J → ℂ)) {U : Set (J → ℂ)} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 2 φ U) {z : J → ℂ} (hz : L z ∈ U) (v : J → ℂ) :
    fderiv ℝ (fderiv ℝ fun y => φ (L y)) z v v = fderiv ℝ (fderiv ℝ φ) (L z) (L v) (L v) := by
  set Lr : (J → ℂ) →L[ℝ] (J → ℂ) := L.restrictScalars ℝ with hLr
  have hnb : ∀ᶠ y in 𝓝 z, L y ∈ U := L.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hz)
  have h1 : (fderiv ℝ fun y => φ (L y)) =ᶠ[𝓝 z] fun y => (fderiv ℝ φ (L y)).comp Lr := by
    filter_upwards [hnb] with y hy
    have hd : DifferentiableAt ℝ φ (Lr y) :=
      (hφ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
    have := fderiv_fun_comp (𝕜 := ℝ) (g := φ) (f := ⇑Lr) y hd Lr.differentiableAt
    rw [Lr.fderiv] at this
    exact this
  rw [h1.fderiv_eq]
  have hd2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (Lr z)) (Lr z) := by
    have := (hφ.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)
    exact (this.differentiableAt one_ne_zero).hasFDerivAt
  let P : ((J → ℂ) →L[ℝ] ℝ) →L[ℝ] ((J → ℂ) →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ (J → ℂ) (J → ℂ) ℝ).flip Lr
  have h2 : HasFDerivAt (fun y => (fderiv ℝ φ (L y)).comp Lr) (P.comp ((fderiv ℝ (fderiv ℝ φ) (Lr z)).comp Lr)) z :=
    P.hasFDerivAt.comp z (hd2.comp z Lr.hasFDerivAt)
  rw [h2.fderiv]
  rfl
theorem leviForm_comp (φ : (J → ℂ) → ℝ) (L : (J → ℂ) →L[ℂ] (J → ℂ)) {U : Set (J → ℂ)} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 2 φ U) {z : J → ℂ} (hz : L z ∈ U) (w : J → ℂ) :
    leviForm (fun y => φ (L y)) z w = leviForm φ (L z) (L w) := by
  unfold leviForm
  rw [fderiv2_comp φ L hU hφ hz w, fderiv2_comp φ L hU hφ hz (Complex.I • w), map_smul]
theorem leviForm_congr {f g : (J → ℂ) → ℝ} {z : J → ℂ} (h : f =ᶠ[𝓝 z] g) (w : J → ℂ) :
    leviForm f z w = leviForm g z w := by
  unfold leviForm
  rw [(h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
theorem leviForm_sub_const (f : (J → ℂ) → ℝ) (a : ℝ) (z w : J → ℂ) :
    leviForm (fun y => f y - a) z w = leviForm f z w := by
  have : (fderiv ℝ fun y => f y - a) = fderiv ℝ f := funext fun y => fderiv_sub_const a
  unfold leviForm
  rw [this]
end Levi
section GlobalTheory
variable {κ : Type} [Fintype κ]
theorem blk_ne_zero_iff {S : Type*} [Zero S] (z : Ix κ → S) :
    (∀ k : Unit, ∃ i : GlobalTheory κ k, z ⟨k, i⟩ ≠ 0) ↔ z ≠ 0 := by
  constructor
  · rintro h rfl
    obtain ⟨i, hi⟩ := h ()
    exact hi rfl
  · intro h k
    obtain ⟨⟨k', i⟩, hi⟩ := Function.ne_iff.mp h
    cases k
    cases k'
    exact ⟨i, hi⟩
theorem mem_mcPts_iff_pts (P : Ideal (MRing (GlobalTheory κ))) (z : Ix κ → ℂ) :
    z ∈ mcPts (ι := GlobalTheory κ) P ↔ z ∈ pts P := by
  simp only [mcPts, pts, conePts, Set.mem_ofPred_eq, blk_ne_zero_iff]
theorem sameOrbit_matActC (A : Matrix (Ix κ) (Ix κ) ℚ) {z z' : Ix κ → ℂ} (h : SameOrbit (ι := GlobalTheory κ) z z') :
    SameOrbit (ι := GlobalTheory κ) (matActC A z) (matActC A z') := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨c, hc, ?_⟩
  funext p
  simp only [matActC, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [show c j.1 = c p.1 from rfl]
    ring
section ResFields
variable {P I P' I' : Ideal (MRing (GlobalTheory κ))} {e : ℕ} (R : AnRes (ι := GlobalTheory κ) P I e) (A : Matrix (Ix κ) (Ix κ) ℚ)
theorem holo_tr : ∀ x p, R.A.HoloOn (R.U x) (fun y => matActC A (R.lift x y) p) := by
  intro x p j
  show AnalyticOnNhd ℂ (fun u => ∑ q, (A p q : ℂ) * R.lift x ((R.A.chart j).symm u) q) _
  have := Finset.analyticOnNhd_sum (f := fun q u => (A p q : ℂ) * R.lift x ((R.A.chart j).symm u) q)
    Finset.univ fun q _ => analyticOnNhd_const.mul (R.holo x q j)
  rw [Finset.sum_fn] at this
  exact this
theorem mem_tr (hP : ∀ z, matActC A z ∈ mcPts (ι := GlobalTheory κ) P' ↔ z ∈ mcPts (ι := GlobalTheory κ) P) :
    ∀ x, ∀ y ∈ R.U x, matActC A (R.lift x y) ∈ mcPts (ι := GlobalTheory κ) P' :=
  fun x y hy => (hP _).2 (R.mem x y hy)
theorem compat_tr : ∀ x x', ∀ y ∈ R.U x ∩ R.U x',
    SameOrbit (ι := GlobalTheory κ) (matActC A (R.lift x y)) (matActC A (R.lift x' y)) :=
  fun x x' y hy => sameOrbit_matActC A (R.compat x x' y hy)
theorem surj_tr (A' : Matrix (Ix κ) (Ix κ) ℚ) (hAA' : ∀ z, matActC A (matActC A' z) = z)
    (hP : ∀ z, matActC A z ∈ mcPts (ι := GlobalTheory κ) P' ↔ z ∈ mcPts (ι := GlobalTheory κ) P)
    (hI : ∀ z, matActC A z ∈ mcPts (ι := GlobalTheory κ) I' ↔ z ∈ mcPts (ι := GlobalTheory κ) I) :
    ∀ z ∈ mcPts (ι := GlobalTheory κ) P', z ∉ mcPts (ι := GlobalTheory κ) I' →
      ∃ x, SameOrbit (ι := GlobalTheory κ) (matActC A (R.lift x x)) z := by
  intro z hz hzI
  obtain ⟨x, hx⟩ := R.surj (matActC A' z) ((hP _).1 (by rw [hAA']; exact hz))
    (fun h => hzI (by rw [← hAA' z]; exact (hI _).2 h))
  refine ⟨x, ?_⟩
  have := sameOrbit_matActC A hx
  rwa [hAA'] at this
theorem inj_tr (A' : Matrix (Ix κ) (Ix κ) ℚ) (hA'A : ∀ z, matActC A' (matActC A z) = z)
    (hI : ∀ z, matActC A z ∈ mcPts (ι := GlobalTheory κ) I' ↔ z ∈ mcPts (ι := GlobalTheory κ) I) :
    ∀ x x', matActC A (R.lift x x) ∉ mcPts (ι := GlobalTheory κ) I' →
      SameOrbit (ι := GlobalTheory κ) (matActC A (R.lift x x)) (matActC A (R.lift x' x')) → x = x' := by
  intro x x' hx hs
  refine R.inj x x' (fun h => hx ((hI _).2 h)) ?_
  have := sameOrbit_matActC A' hs
  rwa [hA'A, hA'A] at this
theorem null_tr (hI : ∀ z, matActC A z ∈ mcPts (ι := GlobalTheory κ) I' ↔ z ∈ mcPts (ι := GlobalTheory κ) I) (j : Fin R.A.n) :
    volume ((R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' {x | matActC A (R.lift x x) ∈ mcPts (ι := GlobalTheory κ) I'}) = 0 := by
  have e : {x : R.X | matActC A (R.lift x x) ∈ mcPts (ι := GlobalTheory κ) I'} = {x | R.lift x x ∈ mcPts I} :=
    Set.ext fun x => hI _
  rw [e]
  exact R.null j
end ResFields
def metricTr (m : ConeMetric ℂ (Ix κ)) (A : Matrix (Ix κ) (Ix κ) ℚ)
    (hA : ∀ v : Ix κ → ℂ, matActC A v = 0 → v = 0) : ConeMetric ℂ (Ix κ) where
  ρ w := m.ρ (matActC A w)
  pos w hw := m.pos _ fun h => hw (hA w h)
  smul c w := by
    classical
    rw [show matActC A (c • w) = c • matActC A w from matAct_smul A c w, m.smul]
end GlobalTheory
section Datum
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] [DecidableEq (Ix κ)]
theorem smooth_tr (m : ConeMetric ℂ (Ix κ)) (hm : IsSmoothMetric m) {B B' : Matrix (Ix κ) (Ix κ) ℚ}
    (hBB' : B * B' = 1) (hA : ∀ v : Ix κ → ℂ, matActC B' v = 0 → v = 0) : IsSmoothMetric (metricTr m B' hA) :=
  hm.comp (contDiff_matActC B').contDiffOn fun w hw h => hw ((matAct_eq_zero_iff hBB' w).1 h)
theorem conjInv_tr (m : ConeMetric ℂ (Ix κ)) (hm : IsConjInvariant m) (B' : Matrix (Ix κ) (Ix κ) ℚ)
    (hA : ∀ v : Ix κ → ℂ, matActC B' v = 0 → v = 0) : IsConjInvariant (metricTr m B' hA) := fun z => by
  show m.ρ (matActC B' (conjPt z)) = m.ρ (matActC B' z)
  rw [matActC_conjPt]
  exact hm _
theorem log_contDiffOn (m : ConeMetric ℂ (Ix κ)) (hm : IsSmoothMetric m) :
    ContDiffOn ℝ 2 (fun u => Real.log (m.ρ u)) {u : Ix κ → ℂ | u ≠ 0} :=
  (hm.log fun u hu => (m.pos u hu).ne').of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
theorem semipos_tr (d : HSMDatum D Ω κ) {B B' : Matrix (Ix κ) (Ix κ) ℚ} (hBB' : B * B' = 1)
    (hB'B : B' * B = 1) (hB : IsInvMat B) {c : ℕ} (hc : c ≠ 0) {M : Ix κ → Ix κ → ℤ}
    (hM : ∀ i j, (c : ℚ) * B' i j = M i j) (hA : ∀ v : Ix κ → ℂ, matActC B' v = 0 → v = 0) :
    IsSemipositiveRel (coordIdeal ℤ (matAct B d.x)) (coordIdeal ℤ (matAct B d.x))
      (HermLine.ofCone (metricTr d.m B' hA)) := by
  have hc' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc
  refine ⟨(smooth_tr d.m d.smooth hBB' hA).mono fun z hz => (blk_ne_zero_iff z).1 hz, fun z hz w hw => ?_⟩
  have hz0 : z ≠ 0 := (blk_ne_zero_iff z).1 hz.1
  have hz' : matActC B' z ∈ mcPts (ι := GlobalTheory κ) (coordIdeal ℤ d.x) := by
    rw [mem_mcPts_iff_pts, ← pts_matAct_gen d.x B hB, ← mem_mcPts_iff_pts]
    rw [show matActC B (matActC B' z) = z from matAct_matAct hBB' z]
    exact hz
  have hLz : clmAct M z ∈ mcPts (ι := GlobalTheory κ) (coordIdeal ℤ d.x) := by
    rw [clmAct_apply, intAct_eqC hM]
    exact mcPts_smul (isMultiHomogIdeal_coordIdeal d.x) (fun _ => (c : ℂ)) (fun _ => hc') hz'
  have htan : IsConeTangent (Int.castRingHom ℂ) d.P0 (clmAct M z) (clmAct M w) := by
    intro g hg
    have hmem : subZ M g ∈ coordIdeal ℤ (matAct B d.x) :=
      (subZ_mem_coordIdeal_iff hB'B hc hM d.x g).2 (d.normalForm_baseLattice_le_dualSpan_sup_line hg)
    have := hw _ hmem
    change dirD z w (map (Int.castRingHom ℂ) (subZ M g)) = 0 at this
    rw [map_subZ, dirD_subC] at this
    show dirD (clmAct M z) (clmAct M w) (map (Int.castRingHom ℂ) g) = 0
    rw [clmAct_apply, clmAct_apply]
    exact this
  have hsem := d.semipos.2 _ hLz _ htan
  have heq : (fun y => Real.log ((HermLine.ofCone (metricTr d.m B' hA)).h y)) =ᶠ[𝓝 z]
      fun y => Real.log (d.m.ρ (clmAct M y)) - Real.log c := by
    filter_upwards [isOpen_ne.mem_nhds hz0] with y hy
    have hy' : matActC B' y ≠ 0 := fun h => hy ((matAct_eq_zero_iff hBB' y).1 h)
    show Real.log (d.m.ρ (matActC B' y)) = Real.log (d.m.ρ (clmAct M y)) - Real.log c
    rw [clmAct_apply, intAct_eqC hM, d.m.smul, Complex.norm_natCast,
      Real.log_mul (Nat.cast_ne_zero.2 hc) (d.m.pos _ hy').ne']
    ring
  have hcomp := leviForm_comp (fun u => Real.log (d.m.ρ u)) (clmAct M) isOpen_ne (log_contDiffOn d.m d.smooth)
    ((blk_ne_zero_iff _).1 hLz.1) w
  beta_reduce at hcomp
  rw [leviForm_congr heq, leviForm_sub_const, hcomp]
  exact hsem
def datumTr (d : HSMDatum D Ω κ) (B B' : Matrix (Ix κ) (Ix κ) ℚ) (hBB' : B * B' = 1)
    (hB'B : B' * B = 1) (hB : IsInvMat B) (c : ℕ) (hc : c ≠ 0) (M : Ix κ → Ix κ → ℤ)
    (hM : ∀ i j, (c : ℚ) * B' i j = M i j) (x' : Ix κ → Ω) (hx' : matAct B d.x = x')
    (J' : Ideal (MRing (GlobalTheory κ))) (hhom : IsMultiHomogIdeal (ι := GlobalTheory κ) J') (hnd : ¬ J' ≤ coordIdeal ℤ x')
    (hPx : ∀ z, matActC B z ∈ mcPts (ι := GlobalTheory κ) (coordIdeal ℤ x') ↔ z ∈ mcPts (ι := GlobalTheory κ) (coordIdeal ℤ d.x))
    (hJ' : ∀ z, matActC B z ∈ mcPts (ι := GlobalTheory κ) J' ↔ z ∈ mcPts (ι := GlobalTheory κ) d.J)
    (harith : IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x') (D + 1)) : HSMDatum D Ω κ where
  x := x'
  m := metricTr d.m B' fun v h => (matAct_eq_zero_iff hBB' v).1 h
  P0 := coordIdeal ℤ x'
  J := J'
  R :=
    { homog := hhom
      nondeg := hnd
      X := d.R.X
      A := d.R.A
      U := d.R.U
      isOpen_U := d.R.isOpen_U
      mem_U := d.R.mem_U
      lift := fun x y => matActC B (d.R.lift x y)
      holo := holo_tr d.R B
      mem := mem_tr d.R B hPx
      compat := compat_tr d.R B
      surj := surj_tr d.R B B' (fun z => matAct_matAct hBB' z) hPx hJ'
      inj := inj_tr d.R B B' (fun z => matAct_matAct hB'B z) hJ'
      null := null_tr d.R B hJ' }
  meas := d.meas
  borel := d.borel
  dV := d.dV
  one_le := d.one_le
  arith := harith
  indep := by
    subst hx'
    exact linearIndependent_matAct hBB' d.indep
  smooth := smooth_tr d.m d.smooth hBB' _
  conjInv := conjInv_tr d.m d.conjInv B' _
  normalForm_baseLattice_le_dualSpan_sup_line := le_rfl
  semipos := by
    subst hx'
    exact semipos_tr d hBB' hB'B hB hc hM _
  vol := d.vol
end Datum
end HSMTransport
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


