-- Prove2me | Definitions.hex_28.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PDetCoLift
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_PDetCoLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:05:29.541655+00:00
-- url     : https://prove2.me/theorems/28d33554-8de8-5bcc-a097-9ff19eae48a0
-- title:
--   PDet Co Lift
-- statement:
--   Definitions and structural lemmas for PDet Co Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/PDetCoLift.lean

import Mathlib
import Definitions.hex_f3.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_CommonModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.GalOfCusp TensorProduct Module
open UpperTheory.Gal.crystallineComparison


