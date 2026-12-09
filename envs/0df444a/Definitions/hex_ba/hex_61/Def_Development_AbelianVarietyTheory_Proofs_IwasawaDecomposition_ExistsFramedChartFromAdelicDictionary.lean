-- Prove2me | Definitions.hex_ba.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartFromAdelicDictionary
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartFromAdelicDictionary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T00:11:04.949678+00:00
-- url     : https://prove2.me/theorems/ba61935c-38e2-52a8-8576-d5999118f282
-- title:
--   Exists Framed Chart From Adelic Dictionary
-- statement:
--   Definitions and structural lemmas for Exists Framed Chart From Adelic Dictionary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFramedChartFromAdelicDictionary.lean

import Mathlib
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NeZeroTop
import Definitions.hex_e1.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedPointClassesBijectiveDoubleCosetsStatement
import Definitions.hex_87.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsK1PointCongruentStatement
import Definitions.hex_b4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFramedLevelIffTwoAdelicPointsStatement
import Definitions.hex_ed.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointLatticeIffBaseLatticeDecorated
import Definitions.hex_c2.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStepLevelSmallerAtFinitePlacesStatement
import Definitions.hex_dd.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QbKLeLocLev
import Definitions.hex_de.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StabIffMemConj
import Definitions.hex_06.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAboveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TopCh GlobalTheory.Mem.ColAd Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.TopCh
section SlopeTestRemainingChoices
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end SlopeTestRemainingChoices
section Dense
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [Field K]
  {hc : CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
end Dense
end GlobalTheory.Mem.Col2.TopCh
end


