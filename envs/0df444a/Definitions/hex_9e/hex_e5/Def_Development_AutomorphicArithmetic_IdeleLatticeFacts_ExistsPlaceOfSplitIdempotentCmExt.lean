-- Prove2me | Definitions.hex_9e.hex_e5.Def_Development_AutomorphicArithmetic_IdeleLatticeFacts_ExistsPlaceOfSplitIdempotentCmExt
-- name    : Development_AutomorphicArithmetic_IdeleLatticeFacts_ExistsPlaceOfSplitIdempotentCmExt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:37:05.845702+00:00
-- url     : https://prove2.me/theorems/9ee5e434-8cee-5eed-ac49-f9f638445e9f
-- title:
--   Exists Place Of Split Idempotent Cm Ext
-- statement:
--   Definitions and structural lemmas for Exists Place Of Split Idempotent Cm Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IdeleLatticeFacts/ExistsPlaceOfSplitIdempotentCmExt.lean

import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_29.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaB
import Definitions.hex_82.hex_09.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepBI
import Definitions.hex_92.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalLatticeIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory.ThKW PositivityTheory.ThKW.AutEtaA
open UpperTheory.TP.W
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end


