-- Prove2me | Definitions.hex_93.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelHyperbolicBasisScaled
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelHyperbolicBasisScaled
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:45:51.405949+00:00
-- url     : https://prove2.me/theorems/93315413-12ff-5f96-a657-813a360cf6ba
-- title:
--   Bessel Model Hyperbolic Basis Scaled
-- statement:
--   Definitions and structural lemmas for Bessel Model Hyperbolic Basis Scaled, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselModelHyperbolicBasisScaled.lean

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_fb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProof
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_f8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopTermLem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
namespace GlobalTheory.TypeAsm.FramePf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TypeAsm.FramePf


