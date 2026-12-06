-- Prove2me | Definitions.hex_a3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameHypPlanesTorus
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameHypPlanesTorus
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:15:55.493563+00:00
-- url     : https://prove2.me/theorems/a3bfeb7f-542f-5eb0-8395-de6fcebcbce0
-- title:
--   Witt Frame Hyp Planes Torus
-- statement:
--   Definitions and structural lemmas for Witt Frame Hyp Planes Torus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameHypPlanesTorus.lean

import Mathlib
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b2.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerRestrictsToOrthocomp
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.GLTwo
noncomputable section
namespace GlobalTheory.FlagRadDec
open Matrix GlobalTheory.PlaneProj GlobalTheory.IsoPlaneProj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.FlagRadDec
end


