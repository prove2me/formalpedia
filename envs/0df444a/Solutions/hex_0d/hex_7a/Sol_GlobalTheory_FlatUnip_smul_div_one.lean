-- Prove2me | solution 1 for GlobalTheory.FlatUnip.smul_div_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:08:32.026346+00:00
-- url     : https://prove2.me/submissions/ee4844d6-ac44-4da8-9150-2e478c98735a

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_07.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFlatMapLocalUnipotentTranslationLaw
import Theorems.hex_aa.hex_9e.Thm_GlobalTheory_FlatUnip_smul_inv_one
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
noncomputable section
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatUnip
variable {D : D7}
namespace GlobalTheory.FlatUnip
theorem _root_.solution {A : Type} [CommRing A] {ρ : ℕ} (η : A) (a b : GL (Fin ρ) A)
    (ha : η • a.val = η • 1) (hb : η • b.val = η • 1) : η • (a * b⁻¹).val = η • 1 := by
  rw [Units.val_mul, ← Matrix.smul_mul, ha, Matrix.smul_mul, Matrix.one_mul, smul_inv_one _ _ hb]
end GlobalTheory.FlatUnip
