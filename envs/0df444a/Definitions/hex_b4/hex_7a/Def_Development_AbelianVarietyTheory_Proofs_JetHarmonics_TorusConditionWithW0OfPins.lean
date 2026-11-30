-- Prove2me | Definitions.hex_b4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorusConditionWithW0OfPins
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorusConditionWithW0OfPins
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:31:18.459627+00:00
-- url     : https://prove2.me/theorems/b47a1f06-b2a0-5ea7-850f-717be06255e9
-- title:
--   Torus Condition With W0 Of Pins
-- statement:
--   Definitions and structural lemmas for Torus Condition With W0 Of Pins, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TorusConditionWithW0OfPins.lean

import Mathlib
import Definitions.hex_7a.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_TorusPin
import Definitions.hex_68.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaAdditiveRelations
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
noncomputable section
namespace GlobalTheory.TorusTieCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.PullbackSections
  Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.ThetaAdditiveRelations
open ReciprocityTheory.ChartRestriction.G.I2 (TorusAt Vsp)
section Conj
variable {g : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
def toConjLinear (L : (Fin g → ℂ) →ₗ[ℂ] V) : (Fin g → ℂ) →ₛₗ[starRingEnd ℂ] V where
  toFun z := L (star z)
  map_add' z w := by rw [star_add, map_add]
  map_smul' t z := by rw [star_smul, map_smul]; rfl
def ofConjLinear (β : (Fin g → ℂ) →ₛₗ[starRingEnd ℂ] V) : (Fin g → ℂ) →ₗ[ℂ] V where
  toFun z := β (star z)
  map_add' z w := by rw [star_add, map_add]
  map_smul' t z := by rw [star_smul, map_smulₛₗ]; simp
@[simp] theorem toConjLinear_apply (L : (Fin g → ℂ) →ₗ[ℂ] V) (z : Fin g → ℂ) :
    toConjLinear L z = L (star z) := rfl
@[simp] theorem ofConjLinear_apply (β : (Fin g → ℂ) →ₛₗ[starRingEnd ℂ] V) (z : Fin g → ℂ) :
    ofConjLinear β z = β (star z) := rfl
def conjLinearEquiv : ((Fin g → ℂ) →ₗ[ℂ] V) ≃ ((Fin g → ℂ) →ₛₗ[starRingEnd ℂ] V) where
  toFun := toConjLinear
  invFun := ofConjLinear
  left_inv L := LinearMap.ext fun z => by simp
  right_inv β := LinearMap.ext fun z => by simp
end Conj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r} {k : U.Comp} {x : (U.X k).dom}
  (W : UnfAt U k x) (Wu : UnitAt W) (A : TorusAt (U.X k) x.1) (L : (Fin W.g → ℂ) →ₗ[ℂ] Vsp A.T.dim)
variable {W Wu A L}
variable (W Wu A L)
variable {W Wu A L}
def withW0 {X : Data E r} {y : Frame X.Ψ r} (A : TorusAt X y) (w : 𝓞 E)
    (hw : ∀ v ∈ X.Λ, (A.T.eps (A.φ v) : ℝ) =
      Real.cos (Real.pi * (ReciprocityTheory.ChartRestriction.G.I2.Hf (A.φ v) (A.φ ((w : E) • v))).im)) : TorusAt X y :=
  { A with w0 := w, eps_eq := hw }
variable (W Wu)
end GlobalTheory.TorusTieCompare


