-- Prove2me | Definitions.hex_21.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedReadOfTrivialTwistCoboundaryOnSubgro
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedReadOfTrivialTwistCoboundaryOnSubgro
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:24:50.120142+00:00
-- url     : https://prove2.me/theorems/21421987-f808-5ab4-a06b-988ea773ba63
-- title:
--   Is Unramified Read Of Trivial Twist Coboundary On Subgro
-- statement:
--   Definitions and structural lemmas for Is Unramified Read Of Trivial Twist Coboundary On Subgro, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnramifiedReadOfTrivialTwistCoboundaryOnSubgro.lean

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_18.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOneMem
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
namespace GlobalTheory.UseLoc.Cases
section Gen
variable {G : Type} [Group G] {O LL : Type} [CommRing O] [Field LL] [Algebra O LL]
end Gen
end GlobalTheory.UseLoc.Cases


