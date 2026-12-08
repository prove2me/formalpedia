-- Prove2me | Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHeightAdaptedLatticeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHeightAdaptedLatticeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T02:35:31.061843+00:00
-- url     : https://prove2.me/theorems/74288a03-04de-5782-91dd-b05f69fe84d9
-- title:
--   Iwasawa Height Adapted Lattice Statement
-- statement:
--   Definitions and structural lemmas for Iwasawa Height Adapted Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaHeightAdaptedLatticeStatement.lean

import Mathlib
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHeightAdaptedLattice
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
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


