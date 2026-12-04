-- Prove2me | solution 1 for GlobalTheory.GenericRatSec.exists_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:51:38.907486+00:00
-- url     : https://prove2.me/submissions/6037afce-b7e8-485e-84b8-c0700ad21562

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_fd.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GlobalFunctionsDvrOpen
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_38.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatSecUnitGenericFibre
import Theorems.hex_4f.hex_5a.Thm_GlobalTheory_GenericRatSec_app_injective
import Theorems.hex_a5.hex_26.Thm_GlobalTheory_GenericRatSec_val_constUnit
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ea.hex_7e.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_84.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullU_res
import Theorems.hex_1a.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_DVR_res_pullU_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_pullU_res
import Theorems.hex_96.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_pullU_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenericRatSec
open ReciprocityTheory.ChartRestriction.G.DVR (res_res' pullU_res res_pullU_eq)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {ϖ : O} {Z : Scheme.{0}} (f : Z ⟶ Spec (.of O)) (hϖ : Irreducible ϖ)
include hϖ
namespace GlobalTheory.GenericRatSec
theorem _root_.solution (W : Z.Opens) (hWV : W ≤ Z.basicOpen (unifOn f ϖ))
    (hle : genericι f ⁻¹ᵁ W ≤ ⊤) [IsIntegral Z] :
    ∃ b : Γ(Z, W)ˣ, pullU (genericι f) W b = res hle (constUnit (genericStr f) (unifUnit ϖ hϖ)) ∧
      ∀ hW : genericPoint Z ∈ W, fnOf W hW b = fnOf ⊤ trivial (unifOn f ϖ) := by
  obtain ⟨b, hb⟩ := exists_pre f hϖ W hWV (res hle (constUnit (genericStr f) (unifUnit ϖ hϖ)))
  refine ⟨b, hb, fun hW => ?_⟩
  have e : (b : Γ(Z, W)) = (Z.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom (unifOn f ϖ) := by
    apply app_injective f hϖ W hWV
    refine (congrArg Units.val hb).trans ?_
    show ((genericFibre f).presheaf.map (homOfLE hle).op).hom
      ((constUnit (genericStr f) (unifUnit ϖ hϖ) : Γ(genericFibre f, ⊤)ˣ) : Γ(genericFibre f, ⊤)) = _
    rw [val_constUnit f hϖ]
    exact (congrArg (fun t => t.hom (unifOn f ϖ))
      (Scheme.Hom.naturality (genericι f) (homOfLE (le_top : W ≤ ⊤)).op)).symm
  rw [e]
  exact Z.presheaf.germ_res_apply (homOfLE le_top) _ hW _
end GlobalTheory.GenericRatSec
