-- Prove2me | Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T20:51:16.636508+00:00
-- url     : https://prove2.me/theorems/ee0498fa-7be0-4a5d-b7a4-17842d1d7109
-- title:
--   Span Mem Of Image
-- statement:
--   Definitions and structural lemmas for Span Mem Of Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_dd.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cj_mem_Nset_iff
import Theorems.hex_2c.hex_6e.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_dMi_inv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
set_option linter.unusedVariables false
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
def phiP (k r : ℕ) (κ τ : ℝ) : PairSp k r → PairSp k r :=
  Prod.map (Prod.map (cjT k r κ τ) (cjT k r κ τ)) (Prod.map (cjT k r κ τ) (cjT k r κ τ))
def phiPI (k r : ℕ) (κ τ : ℝ) : PairSp k r → PairSp k r :=
  Prod.map (Prod.map (cjIT k r κ τ) (cjIT k r κ τ)) (Prod.map (cjIT k r κ τ) (cjIT k r κ τ))
section Meas
variable {k r : ℕ} {κ τ : ℝ}
theorem measurable_cjT : Measurable (cjT k r κ τ) := continuous_cjT.measurable
theorem measurable_phiP : Measurable (phiP k r κ τ) :=
  (measurable_cjT.prodMap measurable_cjT).prodMap (measurable_cjT.prodMap measurable_cjT)
theorem measurable_phiPI : Measurable (phiPI k r κ τ) :=
  (continuous_cjIT.measurable.prodMap continuous_cjIT.measurable).prodMap
    (continuous_cjIT.measurable.prodMap continuous_cjIT.measurable)
def phiE (hκ : 0 < κ) (hτ : 0 < τ) : PairSp k r ≃ᵐ PairSp k r where
  toFun := phiP k r κ τ
  invFun := phiPI k r κ τ
  left_inv := fun p => Prod.ext (Prod.ext (cjIT_cjT hκ hτ _) (cjIT_cjT hκ hτ _))
    (Prod.ext (cjIT_cjT hκ hτ _) (cjIT_cjT hκ hτ _))
  right_inv := fun p => Prod.ext (Prod.ext (cjT_cjIT hκ hτ _) (cjT_cjIT hκ hτ _))
    (Prod.ext (cjT_cjIT hκ hτ _) (cjT_cjIT hκ hτ _))
  measurable_toFun := measurable_phiP
  measurable_invFun := measurable_phiPI
abbrev IxE (k r : ℕ) := Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool
def scF (k r : ℕ) (κ τ : ℝ) (p : IxE k r) : ℝ := (tV k r κ τ p.1)⁻¹ * tV k r κ τ p.2.1
def scFI (k r : ℕ) (κ τ : ℝ) (p : IxE k r) : ℝ := tV k r κ τ p.1 * (tV k r κ τ p.2.1)⁻¹
def scE (k r : ℕ) (κ τ : ℝ) : EuclideanSpace ℝ (IxE k r) →ₗ[ℝ] EuclideanSpace ℝ (IxE k r) where
  toFun y := WithLp.toLp 2 (fun p => scF k r κ τ p * y p)
  map_add' x y := by ext p; simp [mul_add]
  map_smul' c x := by ext p; simp; ring
def scEI (k r : ℕ) (κ τ : ℝ) : EuclideanSpace ℝ (IxE k r) →ₗ[ℝ] EuclideanSpace ℝ (IxE k r) where
  toFun y := WithLp.toLp 2 (fun p => scFI k r κ τ p * y p)
  map_add' x y := by ext p; simp [mul_add]
  map_smul' c x := by ext p; simp; ring
theorem scE_apply (y : EuclideanSpace ℝ (IxE k r)) (p : IxE k r) : scE k r κ τ y p = scF k r κ τ p * y p := rfl
theorem scE_realify (X : Mx k r) :
    scE k r κ τ ((WithLp.equiv 2 _).symm (realifyFun X)) = (WithLp.equiv 2 _).symm (realifyFun (cj k r κ τ X)) := by
  ext ⟨i, j, b⟩
  rw [scE_apply]
  cases b <;> simp [realifyFun, cj_apply, scF]
theorem cj_smul (c : ℂ) (X : Mx k r) : cj k r κ τ (c • X) = c • cj k r κ τ X := by
  unfold cj; rw [Matrix.mul_smul, Matrix.smul_mul]
theorem exp_cj (hκ : 0 < κ) (hτ : 0 < τ) (X : Mx k r) :
    NormedSpace.exp (cj k r κ τ X) = cj k r κ τ (NormedSpace.exp X) := by
  have hu : IsUnit (dMi k r κ τ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse (dMi_mul_dM hκ hτ))
  unfold cj
  rw [← dMi_inv hκ hτ]
  exact Matrix.exp_conj _ _ hu
theorem cj_mem_lieOf_iff (hκ : 0 < κ) (hτ : 0 < τ) (X : Mx k r) :
    cj k r κ τ X ∈ lieOf (Nset k r) ↔ X ∈ lieOf (Nset k r) := by
  unfold lieOf
  simp only [Set.mem_ofPred_eq, ← cj_smul, exp_cj hκ hτ, cj_mem_Nset_iff hκ hτ]
theorem span_mem_of_image {f : EuclideanSpace ℝ (IxE k r) →ₗ[ℝ] EuclideanSpace ℝ (IxE k r)}
    {S : Set (EuclideanSpace ℝ (IxE k r))} (hS : f '' S ⊆ S) {x : EuclideanSpace ℝ (IxE k r)}
    (hx : x ∈ Submodule.span ℝ S) : f x ∈ Submodule.span ℝ S := by
  have h : f x ∈ (Submodule.span ℝ S).map f := Submodule.mem_map_of_mem hx
  rw [Submodule.map_span] at h
  exact Submodule.span_mono hS h
theorem scE_mem (hκ : 0 < κ) (hτ : 0 < τ) :
    ∀ x ∈ lieE (Nset k r), scE k r κ τ x ∈ lieE (Nset k r) := by
  intro x hx
  refine span_mem_of_image ?_ hx
  rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
  exact ⟨cj k r κ τ X, (cj_mem_lieOf_iff hκ hτ X).mpr hX, (scE_realify X).symm⟩
open Classical in

def deltaN (k r : ℕ) (κ τ : ℝ) : ℝ :=
  if h : ∀ x ∈ lieE (Nset k r), scE k r κ τ x ∈ lieE (Nset k r) then
    |(LinearMap.det ((scE k r κ τ).restrict h))⁻¹|
  else 1
theorem unrealify_add' (x y : EuclideanSpace ℝ (IxE k r)) : unrealify (x + y) = unrealify x + unrealify y := by
  ext i j
  apply Complex.ext <;> simp [unrealify]
theorem unrealify_smul' (c : ℝ) (x : EuclideanSpace ℝ (IxE k r)) : unrealify (c • x) = (c : ℂ) • unrealify x := by
  ext i j
  apply Complex.ext <;> simp [unrealify]
def unrealL' (k r : ℕ) : EuclideanSpace ℝ (IxE k r) →ₗ[ℝ] Mx k r where
  toFun := unrealify
  map_add' := unrealify_add'
  map_smul' := by
    intro c x
    rw [unrealify_smul']
    exact Complex.coe_smul c _
def expL (S : Set (Mx k r)) : lieE S → Mt k r :=
  fun x i j => NormedSpace.exp (unrealify (x : EuclideanSpace ℝ (IxE k r))) i j
end Meas
end Formalism.MainNotions.FrameBoundFromBesselTorus


