-- Prove2me | Definitions.hex_b9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsWignerContractionChainRaising
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsWignerContractionChainRaising
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:16:10.769758+00:00
-- url     : https://prove2.me/theorems/b98c2c64-fff6-59f4-b9ff-1adffbb62087
-- title:
--   Exists Wigner Contraction Chain Raising
-- statement:
--   Definitions and structural lemmas for Exists Wigner Contraction Chain Raising, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsWignerContractionChainRaising.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7b.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Jets_Imports
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AdjointMemCapSpSubA
import Definitions.hex_19.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerStepRaisingUnitaryComplementStatement
import Definitions.hex_7e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WigMapComp
import Definitions.hex_c9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WigMapZeroOfContraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
open Formalism.REAL (qdet GlRel IsHW)
namespace GlobalTheory.WigSh
end GlobalTheory.WigSh


