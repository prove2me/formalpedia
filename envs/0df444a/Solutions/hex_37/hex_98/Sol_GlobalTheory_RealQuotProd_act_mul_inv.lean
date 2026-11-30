-- Prove2me | solution 1 for GlobalTheory.RealQuotProd.act_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:51:09.194268+00:00
-- url     : https://prove2.me/submissions/3aa50697-d538-4a1c-a9f1-a1a5a7eec630

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_DualExponentDensity
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_a9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFintypeProd
import Definitions.hex_5c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryQuotientIntegralProdOverPlaces
import Theorems.hex_41.hex_17.Thm_GlobalTheory_RealQuotProd_act_mul
import Theorems.hex_b1.hex_34.Thm_GlobalTheory_RealQuotProd_act_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RealQuotProd
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.RealQuotProd
theorem _root_.solution {a : UpqT P Q} {x : ActionCoordinates.Wsp P Q} (ha : ActionCoordinates.act a x = x) (g : UpqT P Q) :
    ActionCoordinates.act (a * g)⁻¹ x = ActionCoordinates.act g⁻¹ x := by
  have : ActionCoordinates.act a⁻¹ x = x := by
    conv_lhs => rw [← ha]
    rw [← act_mul, inv_mul_cancel, act_one]
  rw [_root_.mul_inv_rev, act_mul, this]
end GlobalTheory.RealQuotProd
