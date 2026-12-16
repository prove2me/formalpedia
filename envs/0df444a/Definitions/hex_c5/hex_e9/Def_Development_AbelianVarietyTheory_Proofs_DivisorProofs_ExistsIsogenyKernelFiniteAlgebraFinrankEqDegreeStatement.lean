-- Prove2me | Definitions.hex_c5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsogenyKernelFiniteAlgebraFinrankEqDegreeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsogenyKernelFiniteAlgebraFinrankEqDegreeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:12:54.785777+00:00
-- url     : https://prove2.me/theorems/c5e95729-9b8e-5097-a5ee-f9c3c176cd20
-- title:
--   Exists Isogeny Kernel Finite Algebra Finrank Eq Degree Statement
-- statement:
--   Definitions and structural lemmas for Exists Isogeny Kernel Finite Algebra Finrank Eq Degree Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsogenyKernelFiniteAlgebraFinrankEqDegreeStatement.lean

import Mathlib
import Definitions.hex_fd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsogenyKernelFiniteAlgebraFinrankEqDegree
import Mathlib
import Definitions.hex_af.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankQuotKerIdealDvd
import Definitions.hex_72.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFlatFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.AV.KerPart
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.MonObj
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory


