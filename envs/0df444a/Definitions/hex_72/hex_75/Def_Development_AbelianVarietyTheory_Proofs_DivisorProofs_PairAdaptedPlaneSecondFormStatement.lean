-- Prove2me | Definitions.hex_72.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneSecondFormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneSecondFormStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T12:26:00.623484+00:00
-- url     : https://prove2.me/theorems/72754a87-fd7e-5393-b414-19941871eeeb
-- title:
--   Pair Adapted Plane Second Form Statement
-- statement:
--   Definitions and structural lemmas for Pair Adapted Plane Second Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneSecondFormStatement.lean

import Mathlib
import Definitions.hex_8e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneSecondForm
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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


