-- Prove2me | Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:08:00.09943+00:00
-- url     : https://prove2.me/theorems/6324ba39-a6f4-5c30-ba71-0a74fd5dcd73
-- title:
--   Hc Parameter EAdd Half Shift Le BSucc
-- statement:
--   Definitions and structural lemmas for Hc Parameter EAdd Half Shift Le BSucc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HcParameterEAddHalfShiftLeBSucc.lean

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_9d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamGeoEqFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ForcedWeights
section Chain
variable {R : Ranks} (P : HCParam R)
def entry : Fin (R.k - 1) ⊕ Fin R.m ⊕ (Fin R.m × Fin R.t) → ℚ
  | .inl i => P.v i
  | .inr (.inl i) => -P.b i
  | .inr (.inr (i, a)) => -P.e i + ((R.t : ℚ) - 1) / 2 - ((a : ℕ) : ℚ)
end Chain
end GlobalTheory.ForcedWeights


