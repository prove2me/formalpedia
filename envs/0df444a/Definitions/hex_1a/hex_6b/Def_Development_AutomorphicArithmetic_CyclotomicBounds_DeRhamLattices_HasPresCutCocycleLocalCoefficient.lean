-- Prove2me | Definitions.hex_1a.hex_6b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_HasPresCutCocycleLocalCoefficient
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_HasPresCutCocycleLocalCoefficient
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:25:06.093279+00:00
-- url     : https://prove2.me/theorems/1a6b484f-ecba-533c-b385-b9cebc28baed
-- title:
--   Has Pres Cut Cocycle Local Coefficient
-- statement:
--   Definitions and structural lemmas for Has Pres Cut Cocycle Local Coefficient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/HasPresCutCocycleLocalCoefficient.lean

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_18.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOneMem
import Definitions.hex_53.hex_01.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_HasPres
import Definitions.hex_1f.hex_36.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsLinearMapSpanBaseChangeOfSemilinear
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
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
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module TensorProduct GlobalTheory.UseLoc.Cases UpperTheory.KN


