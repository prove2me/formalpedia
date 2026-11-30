-- Prove2me | Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
-- name    : GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T08:13:08.200288+00:00
-- url     : https://prove2.me/theorems/af21d469-d95e-58cc-b1cd-c3ee046f7699
-- title:
--   Real Iwasawa Unipotent Haar
-- statement:
--   Definitions and structural lemmas for Real Iwasawa Unipotent Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaUnipotentHaar.lean

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Theorems.hex_27.hex_d2.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_right
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_6b.hex_77.Thm_GroundTheory_Automorphic_conj_unipotentOfCoords
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_c4.hex_b4.Thm_GroundTheory_Automorphic_strictUpperMatrix_add
import Theorems.hex_ca.hex_d7.Thm_GroundTheory_Automorphic_strictUpperMatrix_smul
import Theorems.hex_e3.hex_c3.Thm_GroundTheory_Automorphic_unipotentOfCoords_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one


set_option autoImplicit false
namespace GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
section Det
theorem det_one_add_of_isNilpotent {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    {M : Matrix m m K} (hM : IsNilpotent M) : (1 + M).det = 1 := by
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.1 (isUnit_charpolyRev_of_isNilpotent hM)
  have h0 := eval_charpolyRev (M := M)
  rw [← hc, Polynomial.eval_C] at h0
  have h1 : M.charpolyRev = 1 := by rw [← hc, h0, Polynomial.C_1]
  have h2 := congrArg (Polynomial.eval (-1)) h1
  rw [charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det, map_one] at h2
  rw [← h2]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]
theorem det_one_add_linearMap_of_isNilpotent {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {f : E →ₗ[K] E} (hf : IsNilpotent f) : LinearMap.det (1 + f) = 1 := by
  let b := Module.finBasis K E
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_one]
  apply det_one_add_of_isNilpotent
  obtain ⟨k, hk⟩ := hf
  exact ⟨k, by rw [LinearMap.toMatrix_pow, hk, map_zero]⟩
end Det
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
section Translations
def unipotentLeftLinear (w : StrictUpperIndex n → 𝕜) :
    (StrictUpperIndex n → 𝕜) →ₗ[𝕜] (StrictUpperIndex n → 𝕜) where
  toFun v := strictUpperCoords (strictUpperMatrix w * strictUpperMatrix v)
  map_add' v v' := by
    rw [strictUpperMatrix_add, Matrix.mul_add, strictUpperCoords_add]
  map_smul' c v := by
    rw [strictUpperMatrix_smul, Matrix.mul_smul, strictUpperCoords_smul, RingHom.id_apply]
def unipotentRightLinear (w : StrictUpperIndex n → 𝕜) :
    (StrictUpperIndex n → 𝕜) →ₗ[𝕜] (StrictUpperIndex n → 𝕜) where
  toFun v := strictUpperCoords (strictUpperMatrix v * strictUpperMatrix w)
  map_add' v v' := by
    rw [strictUpperMatrix_add, Matrix.add_mul, strictUpperCoords_add]
  map_smul' c v := by
    rw [strictUpperMatrix_smul, Matrix.smul_mul, strictUpperCoords_smul, RingHom.id_apply]
theorem isStrictUpper_mul (v w : StrictUpperIndex n → 𝕜) :
    IsStrictUpper (strictUpperMatrix v * strictUpperMatrix w) :=
  (isStrictUpper_strictUpperMatrix v).mul_right (isStrictUpper_strictUpperMatrix w).isUpperTriangular
theorem unipotentLeftLinear_pow_apply (w : StrictUpperIndex n → 𝕜) (k : ℕ)
    (v : StrictUpperIndex n → 𝕜) :
    (unipotentLeftLinear w ^ k) v = strictUpperCoords (strictUpperMatrix w ^ k * strictUpperMatrix v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    show strictUpperCoords (strictUpperMatrix w ^ k *
      strictUpperMatrix (strictUpperCoords (strictUpperMatrix w * strictUpperMatrix v))) = _
    rw [strictUpperMatrix_strictUpperCoords (isStrictUpper_mul w v), ← Matrix.mul_assoc, ← pow_succ]
theorem unipotentRightLinear_pow_apply (w : StrictUpperIndex n → 𝕜) (k : ℕ)
    (v : StrictUpperIndex n → 𝕜) :
    (unipotentRightLinear w ^ k) v = strictUpperCoords (strictUpperMatrix v * strictUpperMatrix w ^ k) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    show strictUpperCoords (
      strictUpperMatrix (strictUpperCoords (strictUpperMatrix v * strictUpperMatrix w)) *
        strictUpperMatrix w ^ k) = _
    rw [strictUpperMatrix_strictUpperCoords (isStrictUpper_mul v w), Matrix.mul_assoc, ← pow_succ']
theorem restrictScalars_pow_apply (L : (StrictUpperIndex n → 𝕜) →ₗ[𝕜] (StrictUpperIndex n → 𝕜))
    (k : ℕ) (v : StrictUpperIndex n → 𝕜) : ((L.restrictScalars ℝ) ^ k) v = (L ^ k) v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]; rfl
theorem isNilpotent_unipotentLeftLinear (w : StrictUpperIndex n → 𝕜) :
    IsNilpotent ((unipotentLeftLinear w).restrictScalars ℝ) := by
  refine ⟨Fintype.card n, LinearMap.ext fun v => ?_⟩
  rw [restrictScalars_pow_apply, unipotentLeftLinear_pow_apply,
    (isStrictUpper_strictUpperMatrix w).pow_card_eq_zero, Matrix.zero_mul]
  rfl
theorem isNilpotent_unipotentRightLinear (w : StrictUpperIndex n → 𝕜) :
    IsNilpotent ((unipotentRightLinear w).restrictScalars ℝ) := by
  refine ⟨Fintype.card n, LinearMap.ext fun v => ?_⟩
  rw [restrictScalars_pow_apply, unipotentRightLinear_pow_apply, (isStrictUpper_strictUpperMatrix w).pow_card_eq_zero,
    Matrix.mul_zero]
  rfl
theorem unipotentOfCoords_mul_eq_left (w v : StrictUpperIndex n → 𝕜) :
    unipotentOfCoords w * unipotentOfCoords v =
      unipotentOfCoords (w + (1 + (unipotentLeftLinear w).restrictScalars ℝ) v) := by
  rw [unipotentOfCoords_mul]
  congr 1
  show w + v + strictUpperCoords (strictUpperMatrix w * strictUpperMatrix v) =
    w + (v + strictUpperCoords (strictUpperMatrix w * strictUpperMatrix v))
  rw [add_assoc]
theorem unipotentOfCoords_mul_eq_right (v w : StrictUpperIndex n → 𝕜) :
    unipotentOfCoords v * unipotentOfCoords w =
      unipotentOfCoords (w + (1 + (unipotentRightLinear w).restrictScalars ℝ) v) := by
  rw [unipotentOfCoords_mul]
  congr 1
  show v + w + strictUpperCoords (strictUpperMatrix v * strictUpperMatrix w) =
    w + (v + strictUpperCoords (strictUpperMatrix v * strictUpperMatrix w))
  abel
noncomputable def diagScaleLinear (a : PosDiag n) :
    (StrictUpperIndex n → 𝕜) →ₗ[ℝ] (StrictUpperIndex n → 𝕜) :=
  LinearMap.pi fun p => ((a.1 p.1.1 / a.1 p.1.2) • LinearMap.id).comp (LinearMap.proj p)
end Translations
section Topology
instance : LocallyCompactSpace (upperUnipotentSubgroup n 𝕜) :=
  (unipotentCoordsHomeomorph (𝕜 := 𝕜) (n := n)).symm.isOpenEmbedding.locallyCompactSpace
instance : SecondCountableTopology (upperUnipotentSubgroup n 𝕜) :=
  (unipotentCoordsHomeomorph (𝕜 := 𝕜) (n := n)).symm.isEmbedding.secondCountableTopology
theorem isOpen_posDiag : IsOpen {a : n → ℝ | ∀ i, 0 < a i} := by
  rw [setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
instance : LocallyCompactSpace (PosDiag n) :=
  isOpen_posDiag.locallyCompactSpace
instance : LocallyCompactSpace (diagPosSubgroup n 𝕜) :=
  (diagPosHomeomorph (𝕜 := 𝕜) (n := n)).symm.isOpenEmbedding.locallyCompactSpace
instance : SecondCountableTopology (diagPosSubgroup n 𝕜) :=
  (diagPosHomeomorph (𝕜 := 𝕜) (n := n)).symm.isEmbedding.secondCountableTopology
variable [WellFoundedLT n] [LocallyFiniteOrderBot n]
instance : LocallyCompactSpace (upperPosSubgroup n 𝕜) :=
  (diagUnipotentHomeomorph (𝕜 := 𝕜) (n := n)).symm.isOpenEmbedding.locallyCompactSpace
instance : SecondCountableTopology (upperPosSubgroup n 𝕜) :=
  (diagUnipotentHomeomorph (𝕜 := 𝕜) (n := n)).symm.isEmbedding.secondCountableTopology
end Topology
section Haar
variable [MeasurableSpace (GL n 𝕜)] [BorelSpace (GL n 𝕜)]
noncomputable def unipotentLebesgue : Measure (upperUnipotentSubgroup n 𝕜) :=
  Measure.map unipotentCoordsHomeomorph (Measure.addHaar : Measure (StrictUpperIndex n → 𝕜))
theorem map_affine_addHaar_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (w : E) (L : E →ₗ[ℝ] E) (hL : LinearMap.det L = 1) :
    Measure.map (fun v => w + L v) μ = μ := by
  have hLc : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have e : (fun v => w + L v) = (fun v => w + v) ∘ L := rfl
  rw [e, ← Measure.map_map (measurable_const_add w) hLc.measurable,
    map_linearMap_addHaar_eq_smul_addHaar μ (by rw [hL]; exact one_ne_zero), hL, inv_one, abs_one,
    ENNReal.ofReal_one, one_smul, map_add_left_eq_self]
theorem unipotentLebesgue_map_mul_left (u : upperUnipotentSubgroup n 𝕜) :
    Measure.map (u * ·) (unipotentLebesgue (𝕜 := 𝕜) (n := n)) = unipotentLebesgue := by
  set w := unipotentCoordsHomeomorph.symm u
  have hu : u = unipotentCoordsHomeomorph w := (unipotentCoordsHomeomorph.apply_symm_apply u).symm
  have e : (u * ·) ∘ unipotentCoordsHomeomorph = unipotentCoordsHomeomorph ∘
      (fun v => w + (1 + (unipotentLeftLinear w).restrictScalars ℝ) v) := by
    funext v
    apply Subtype.ext
    simp only [Function.comp_apply, Subgroup.coe_mul, hu, coe_unipotentCoordsHomeomorph]
    exact unipotentOfCoords_mul_eq_left w v
  have hT : Measurable (fun v : StrictUpperIndex n → 𝕜 =>
      w + (1 + (unipotentLeftLinear w).restrictScalars ℝ) v) :=
    (continuous_const.add (LinearMap.continuous_of_finiteDimensional _)).measurable
  rw [unipotentLebesgue, Measure.map_map (measurable_const_mul u)
    unipotentCoordsHomeomorph.measurable, e, ← Measure.map_map unipotentCoordsHomeomorph.measurable hT,
    map_affine_addHaar_eq _ w _ (det_one_add_linearMap_of_isNilpotent
      (isNilpotent_unipotentLeftLinear w))]
theorem unipotentLebesgue_map_mul_right (u : upperUnipotentSubgroup n 𝕜) :
    Measure.map (· * u) (unipotentLebesgue (𝕜 := 𝕜) (n := n)) = unipotentLebesgue := by
  set w := unipotentCoordsHomeomorph.symm u
  have hu : u = unipotentCoordsHomeomorph w := (unipotentCoordsHomeomorph.apply_symm_apply u).symm
  have e : (· * u) ∘ unipotentCoordsHomeomorph = unipotentCoordsHomeomorph ∘
      (fun v => w + (1 + (unipotentRightLinear w).restrictScalars ℝ) v) := by
    funext v
    apply Subtype.ext
    simp only [Function.comp_apply, Subgroup.coe_mul, hu, coe_unipotentCoordsHomeomorph]
    exact unipotentOfCoords_mul_eq_right v w
  have hT : Measurable (fun v : StrictUpperIndex n → 𝕜 =>
      w + (1 + (unipotentRightLinear w).restrictScalars ℝ) v) :=
    (continuous_const.add (LinearMap.continuous_of_finiteDimensional _)).measurable
  rw [unipotentLebesgue, Measure.map_map (measurable_mul_const u)
    unipotentCoordsHomeomorph.measurable, e, ← Measure.map_map unipotentCoordsHomeomorph.measurable hT,
    map_affine_addHaar_eq _ w _ (det_one_add_linearMap_of_isNilpotent
      (isNilpotent_unipotentRightLinear w))]
instance isHaarMeasure_unipotentLebesgue : (unipotentLebesgue (𝕜 := 𝕜) (n := n)).IsHaarMeasure where
  map_mul_left_eq_self u := unipotentLebesgue_map_mul_left u
  lt_top_of_isCompact := by
    have := IsFiniteMeasureOnCompacts.map (Measure.addHaar : Measure (StrictUpperIndex n → 𝕜))
      (unipotentCoordsHomeomorph (𝕜 := 𝕜) (n := n))
    exact this.lt_top_of_isCompact
  open_pos U hU hne := by
    rw [unipotentLebesgue, Measure.map_apply unipotentCoordsHomeomorph.measurable hU.measurableSet]
    exact (hU.preimage unipotentCoordsHomeomorph.continuous).measure_ne_zero _
      (hne.preimage unipotentCoordsHomeomorph.surjective)
instance isMulRightInvariant_unipotentLebesgue :
    (unipotentLebesgue (𝕜 := 𝕜) (n := n)).IsMulRightInvariant :=
  ⟨unipotentLebesgue_map_mul_right⟩
theorem exists_eq_smul_unipotentLebesgue (μ : Measure (upperUnipotentSubgroup n 𝕜))
    [μ.IsHaarMeasure] : ∃ c : ℝ≥0, c ≠ 0 ∧ μ = c • unipotentLebesgue := by
  refine ⟨haarScalarFactor μ unipotentLebesgue, ?_, isMulLeftInvariant_eq_smul μ _⟩
  intro h0
  have h := isMulLeftInvariant_eq_smul μ (unipotentLebesgue (𝕜 := 𝕜) (n := n))
  rw [h0, zero_smul] at h
  exact (IsHaarMeasure.toIsOpenPosMeasure (μ := μ)).open_pos univ isOpen_univ univ_nonempty
    (by rw [h]; rfl)
instance isMulRightInvariant_upperUnipotent (μ : Measure (upperUnipotentSubgroup n 𝕜))
    [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  obtain ⟨c, -, rfl⟩ := exists_eq_smul_unipotentLebesgue μ
  infer_instance
def diagConj (a : diagPosSubgroup n 𝕜) (u : upperUnipotentSubgroup n 𝕜) :
    upperUnipotentSubgroup n 𝕜 :=
  ⟨(a : GL n 𝕜) * u * (a : GL n 𝕜)⁻¹, by
    obtain ⟨x, rfl⟩ := diagPosHomeomorph.surjective a
    obtain ⟨v, rfl⟩ := unipotentCoordsHomeomorph.surjective u
    rw [coe_diagPosHomeomorph, coe_unipotentCoordsHomeomorph, conj_unipotentOfCoords]
    exact unipotentOfCoords_mem _⟩
end Haar
end GroundTheory.Automorphic


