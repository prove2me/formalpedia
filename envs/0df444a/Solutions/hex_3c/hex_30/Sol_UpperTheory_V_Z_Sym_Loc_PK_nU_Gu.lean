-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PK.nU_Gu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:30.320445+00:00
-- url     : https://prove2.me/submissions/21024acb-bf49-46d9-bd76-d66f69df658e

import Definitions.hex_3f.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_Cond
import Definitions.hex_03.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsFixPOrderPowIffLeAndAssocPow
import Definitions.hex_1b.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsUnitSmulOrderOfMemGs
import Definitions.hex_cd.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_OrderLevelInjectiveOfSmulEq
import Definitions.hex_62.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_NcardUnitTranslatesOrderEqRelIndex
import Definitions.hex_cb.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_FixMlIff
import Theorems.hex_86.hex_cc.Thm_UpperTheory_V_Z_Sym_Loc_PK_int_down
import Theorems.hex_9b.hex_97.Thm_UpperTheory_V_Z_Sym_Loc_PS_nU_val
import Theorems.hex_e1.hex_13.Thm_UpperTheory_V_Z_Sym_Loc_PS_star_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}
variable [IsDomain O] [IsDiscreteValuationRing O] {Δ : K}
namespace UpperTheory.V.Z.Sym.Loc.PK
theorem _root_.solution (L : IsLoc O Δ) {u : (Etau K τ)ˣ} (hu : u ∈ Gu O τ) : ∃ v : Oˣ, algebraMap O K v = (PS.nU u : K) := by
  haveI := L.frac
  have key : ∀ w : (Etau K τ)ˣ, IsIntegral O (w : Etau K τ) → ∃ b : O, algebraMap O K b = (PS.nU w : K) := fun w hw =>
    int_down (τ := τ) L _ (by
      rw [PS.nU_val, algebraMap_norm_eq_mul_star]; exact hw.mul (PS.star_int hw))
  obtain ⟨b, hb⟩ := key u hu.1
  obtain ⟨b', hb'⟩ := key u⁻¹ hu.2
  have h1 : b * b' = 1 := by
    apply IsFractionRing.injective O K
    rw [map_mul, hb, hb', ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]
  exact ⟨Units.mkOfMulEqOne _ _ h1, hb⟩
end UpperTheory.V.Z.Sym.Loc.PK
