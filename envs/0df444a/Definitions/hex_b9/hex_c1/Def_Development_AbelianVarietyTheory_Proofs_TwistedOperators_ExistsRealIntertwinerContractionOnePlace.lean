-- Prove2me | Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealIntertwinerContractionOnePlace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealIntertwinerContractionOnePlace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T09:17:54.658929+00:00
-- url     : https://prove2.me/theorems/b9c19d3e-de18-5b24-a62c-899178f78f79
-- title:
--   Exists Real Intertwiner Contraction One Place
-- statement:
--   Definitions and structural lemmas for Exists Real Intertwiner Contraction One Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRealIntertwinerContractionOnePlace.lean

import Mathlib
import Definitions.hex_8c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqMulProdOfPartial
import Definitions.hex_27.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesPureInnerProductsTensorProduct
import Definitions.hex_12.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubstitutionTotalDegreeLe
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealLine
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Chain.RealLine.Semi
open GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} [DecidableEq D.what₂.Tau]
end GlobalTheory.Chain.RealLine.Semi
namespace GlobalTheory.Chain.RealLine.Semi
open GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
end GlobalTheory.Chain.RealLine.Semi
end


