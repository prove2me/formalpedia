-- Prove2me | Definitions.hex_11.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousPlaceAt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousPlaceAt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T16:33:36.429319+00:00
-- url     : https://prove2.me/theorems/115393b7-fc67-5709-8867-ba0ba8953b26
-- title:
--   Continuous Place At
-- statement:
--   Definitions and structural lemmas for Continuous Place At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousPlaceAt.lean

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open MeasureTheory
noncomputable section
namespace GlobalTheory.PlaceCoordsF
variable {F : Type} [Field F] [NumberField F]
def placeAt (v : HeightOneSpectrum (𝓞 F)) (x : Fv F v) : AF F := pairA F 0 (GlobalTheory.AdelicU.singleFin v x)
end GlobalTheory.PlaceCoordsF
namespace GlobalTheory.PlaceCoordsF
end GlobalTheory.PlaceCoordsF


