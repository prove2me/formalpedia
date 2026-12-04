-- Prove2me | Definitions.hex_fb.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedLatticeColumnLatticeMulIffStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedLatticeColumnLatticeMulIffStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:41:32.968081+00:00
-- url     : https://prove2.me/theorems/fb6c37bd-1400-569e-a2f8-19afdd1394e3
-- title:
--   Mem Completed Lattice Column Lattice Mul Iff Statement
-- statement:
--   Definitions and structural lemmas for Mem Completed Lattice Column Lattice Mul Iff Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCompletedLatticeColumnLatticeMulIffStatement.lean

import Mathlib
import Definitions.hex_fa.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedLatticeColumnLatticeMulIff
import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar


