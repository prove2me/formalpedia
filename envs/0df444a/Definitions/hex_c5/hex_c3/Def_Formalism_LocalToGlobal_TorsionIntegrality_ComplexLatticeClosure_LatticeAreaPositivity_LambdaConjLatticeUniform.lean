-- Prove2me | Definitions.hex_c5.hex_c3.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_LambdaConjLatticeUniform
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_LambdaConjLatticeUniform
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:28:55.319684+00:00
-- url     : https://prove2.me/theorems/c5c3cb7f-98c5-5a2f-812e-8b6e4aa98307
-- title:
--   Lambda Conj Lattice Uniform
-- statement:
--   Definitions and structural lemmas for Lambda Conj Lattice Uniform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/LambdaConjLatticeUniform.lean

import Definitions.hex_0d.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LamConjLat0
import Definitions.hex_91.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_Bridge
import Definitions.hex_b4.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_UniqInvHolds
import Definitions.hex_52.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ConjugateSets_Status
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Th1.F2
open NumberField
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
end Formalism.L2.Th1.F2


