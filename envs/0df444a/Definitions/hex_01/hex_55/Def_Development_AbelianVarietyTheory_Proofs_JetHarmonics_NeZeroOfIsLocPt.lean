-- Prove2me | Definitions.hex_01.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NeZeroOfIsLocPt
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_NeZeroOfIsLocPt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T09:58:19.153618+00:00
-- url     : https://prove2.me/theorems/015500d5-fc57-5eca-b358-379d835e77f1
-- title:
--   Ne Zero Of Is Loc Pt
-- statement:
--   Definitions and structural lemmas for Ne Zero Of Is Loc Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NeZeroOfIsLocPt.lean

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Theorems.hex_c2.hex_61.Thm_Formalism_FourierDecayAlt_P_G3_aux

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
namespace GlobalTheory.TopDensityBound
section aux
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par}
end aux
end GlobalTheory.TopDensityBound


