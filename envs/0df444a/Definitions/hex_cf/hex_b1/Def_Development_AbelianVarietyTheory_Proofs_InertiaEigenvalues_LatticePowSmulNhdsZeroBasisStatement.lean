-- Prove2me | Definitions.hex_cf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticePowSmulNhdsZeroBasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticePowSmulNhdsZeroBasisStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:03:05.014057+00:00
-- url     : https://prove2.me/theorems/cfb1ba56-b37e-5380-9843-504a06c4fdf2
-- title:
--   Lattice Pow Smul Nhds Zero Basis Statement
-- statement:
--   Definitions and structural lemmas for Lattice Pow Smul Nhds Zero Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticePowSmulNhdsZeroBasisStatement.lean

import Mathlib
import Definitions.hex_d9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticePowSmulNhdsZeroBasis
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Filter Topology
open scoped TensorProduct


