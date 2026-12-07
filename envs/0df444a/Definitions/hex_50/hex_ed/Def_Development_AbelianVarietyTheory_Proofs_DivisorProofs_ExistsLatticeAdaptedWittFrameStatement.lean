-- Prove2me | Definitions.hex_50.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeAdaptedWittFrameStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeAdaptedWittFrameStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:52:30.883297+00:00
-- url     : https://prove2.me/theorems/50ed1ad9-f70a-574f-b5c8-b23cd75c5896
-- title:
--   Exists Lattice Adapted Witt Frame Statement
-- statement:
--   Definitions and structural lemmas for Exists Lattice Adapted Witt Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeAdaptedWittFrameStatement.lean

import Mathlib
import Definitions.hex_2d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeAdaptedWittFrame
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)


