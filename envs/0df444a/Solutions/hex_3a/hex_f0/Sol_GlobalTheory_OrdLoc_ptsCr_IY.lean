-- Prove2me | solution 1 for GlobalTheory.OrdLoc.ptsCr_IY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:48:22.678028+00:00
-- url     : https://prove2.me/submissions/013f8b6d-54e6-4e43-b3c9-d23813f32915

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_f5.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsCrOfFinset
import Definitions.hex_7a.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_GaloisSubgroupLBasicPropertiesStatement
import Definitions.hex_cf.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_IsLCrystallinePointOfSaturatedOrdIdealStatement
import Definitions.hex_fa.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PtCont
import Definitions.hex_ba.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatedOrdIdealPointsIsLCrystalline
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_b7.Thm_GlobalTheory_CrLocal_isCr_of_local
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_0f.hex_ec.Thm_GlobalTheory_T_galoisSubgroupL_basic_properties
import Theorems.hex_e1.hex_30.Thm_GlobalTheory_T_isLCrystalline_point_of_saturatedOrdIdeal
import Theorems.hex_d6.hex_69.Thm_UpperTheory_V_Loc_ptCont
import Theorems.hex_36.hex_7b.Thm_UpperTheory_V_U3_GLift_hasMult


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.OrdLoc
namespace GlobalTheory.OrdLoc
theorem _root_.solution : LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ), GlobalTheory.OrdLoc.PtsCr D U (GlobalTheory.OrdLoc.IY D U) := by
  intro hP l _ O _ _ _ _ _ _ _ D U B _ _ _ _ _ _ _ f hf
  obtain ⟨-, -, hemb, -, -⟩ := GlobalTheory.T.galoisSubgroupL_basic_properties D
  have hright : ∀ g ∈ D.HL, (push f U.r.hom g).right = 1 := fun g hg => by
    rw [show (push f U.r.hom g).right = (U.r.hom g).right from rfl, U.r.hasMult g]
    exact hg.1
  let ρ := glPart D.HL (push f U.r.hom) hright
  refine ⟨ρ, fun _ => rfl, ?_⟩
  refine GlobalTheory.CrLocal.isCr_of_local D.HL.subtype hemb ρ (fun i j => ?_) ?_
  · have h := (ptCont (l := l) U.R B f).1 (GQ l) (fun g => (U.r.hom g).mat i j) (U.r.cont i j)
    unfold QCont at h ⊢
    exact @Continuous.comp ↥D.HL (GQ l) B _ _ (moduleTopology ℚ_[l] B) Subtype.val (fun g => f ((U.r.hom g).mat i j)) h continuous_subtype_val
  · intro B' _ _ _ _ _ _
    letI : Algebra O B' := ((algebraMap B B').comp (algebraMap O B)).toAlgebra
    letI : Algebra ℤ_[l] B' := ((algebraMap B B').comp (algebraMap ℤ_[l] B)).toAlgebra
    haveI : IsScalarTower ℤ_[l] O B' := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap B B' (algebraMap ℤ_[l] B x) = algebraMap B B' (algebraMap O B (algebraMap ℤ_[l] O x))
      rw [IsScalarTower.algebraMap_apply ℤ_[l] O B]
    haveI : IsScalarTower ℤ_[l] ℚ_[l] B' := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap B B' (algebraMap ℤ_[l] B x) = algebraMap ℚ_[l] B' (algebraMap ℤ_[l] ℚ_[l] x)
      rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] B, IsScalarTower.algebraMap_apply ℚ_[l] B B']
    let f' : U.R →ₐ[O] B' :=
      { toRingHom := (algebraMap B B').comp (f : U.R →+* B)
        commutes' := fun x => by
          change algebraMap B B' (f (algebraMap O U.R x)) = algebraMap B B' (algebraMap O B x)
          rw [f.commutes] }
    obtain ⟨ρ', hρ', hcr⟩ := GlobalTheory.T.isLCrystalline_point_of_saturatedOrdIdeal hP D U B' f' (fun a ha => by
      change algebraMap B B' (f a) = 0
      rw [show f a = 0 from hf ha, map_zero])
    have e : ρ' = (Matrix.GeneralLinearGroup.map (algebraMap B B')).comp ρ := by
      ext g i j
      rw [hρ' g]
      rfl
    exact e ▸ hcr
end GlobalTheory.OrdLoc
