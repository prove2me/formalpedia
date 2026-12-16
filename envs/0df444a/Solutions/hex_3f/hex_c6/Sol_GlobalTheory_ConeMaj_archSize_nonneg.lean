-- Prove2me | solution 1 for GlobalTheory.ConeMaj.archSize_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:21:27.520973+00:00
-- url     : https://prove2.me/submissions/3e156e43-3699-4584-958d-bb14dab0d379

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralBoundLtTop
import Definitions.hex_cf.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleStabilizerStatement
import Definitions.hex_5b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleCompareStatement
import Definitions.hex_65.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralIdentity
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeMaj
open GroundTheory.Global GroundTheory.Global.IdeleGroup
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ConeMaj
theorem _root_.solution (x : AE F E) : 0 ≤ archSize F E x := by unfold archSize; positivity
end GlobalTheory.ConeMaj
