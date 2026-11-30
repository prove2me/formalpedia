-- Prove2me | Definitions.hex_0f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicCongruenceSelfDualOfPrincipalLatticeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicCongruenceSelfDualOfPrincipalLatticeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T21:40:01.944159+00:00
-- url     : https://prove2.me/theorems/0fedb03a-f0d1-5ea8-8ce2-8647f8345621
-- title:
--   Adelic Congruence Self Dual Of Principal Lattice Statement
-- statement:
--   Definitions and structural lemmas for Adelic Congruence Self Dual Of Principal Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicCongruenceSelfDualOfPrincipalLatticeStatement.lean

import Mathlib
import Definitions.hex_25.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicCongruenceSelfDualOfPrincipalLattice
import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_e1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2 Formalism.L2.Theta Formalism.L2.Pj
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar


