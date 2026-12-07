-- Prove2me | Definitions.hex_07.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutCocyclesLocallyConstantKilledByUniformiserPow
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutCocyclesLocallyConstantKilledByUniformiserPow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:40:01.610493+00:00
-- url     : https://prove2.me/theorems/07e34e31-d2ce-5409-b430-1de7dfebf23e
-- title:
--   Cut Cocycles Locally Constant Killed By Uniformiser Pow
-- statement:
--   Definitions and structural lemmas for Cut Cocycles Locally Constant Killed By Uniformiser Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CutCocyclesLocallyConstantKilledByUniformiserPow.lean

import Mathlib
import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_18.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOneMem
import Definitions.hex_1a.hex_6b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_HasPresCutCocycleLocalCoefficient
import Definitions.hex_90.hex_dd.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsCocycleTorsionOfHasPres
import Definitions.hex_91.hex_d3.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ContinuousLocalCoefficientRepTwist
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodORingOfIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module TensorProduct GlobalTheory.UseLoc.Cases


