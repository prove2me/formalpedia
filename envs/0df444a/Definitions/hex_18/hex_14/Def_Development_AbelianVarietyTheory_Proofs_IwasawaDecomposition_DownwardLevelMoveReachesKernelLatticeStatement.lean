-- Prove2me | Definitions.hex_18.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DownwardLevelMoveReachesKernelLatticeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DownwardLevelMoveReachesKernelLatticeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:46:03.069894+00:00
-- url     : https://prove2.me/theorems/1814eeb9-4b6d-575b-8b08-b7d124ff721f
-- title:
--   Downward Level Move Reaches Kernel Lattice Statement
-- statement:
--   Definitions and structural lemmas for Downward Level Move Reaches Kernel Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DownwardLevelMoveReachesKernelLatticeStatement.lean

import Mathlib
import Definitions.hex_b7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DownwardLevelMoveReachesKernelLattice
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct


