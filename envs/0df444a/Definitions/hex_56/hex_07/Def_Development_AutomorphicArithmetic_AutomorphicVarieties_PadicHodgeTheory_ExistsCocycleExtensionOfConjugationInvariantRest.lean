-- Prove2me | Definitions.hex_56.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsCocycleExtensionOfConjugationInvariantRest
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsCocycleExtensionOfConjugationInvariantRest
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:39:37.832195+00:00
-- url     : https://prove2.me/theorems/5607c823-0a6e-5de8-ae1f-516ee9f2a6de
-- title:
--   Exists Cocycle Extension Of Conjugation Invariant Rest
-- statement:
--   Definitions and structural lemmas for Exists Cocycle Extension Of Conjugation Invariant Rest, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsCocycleExtensionOfConjugationInvariantRest.lean

import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module Topology UpperTheory.V.Loc UpperTheory.V.U3
theorem zm_mem {G : Type} [Group G] (H : Subgroup G) (g : G) (q : G ⧸ H) :
    (g • q).out⁻¹ * (g * q.out) ∈ H := by
  rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  rfl
noncomputable def zm_h {G : Type} [Group G] (H : Subgroup G) (g : G) (q : G ⧸ H) : H :=
  ⟨(g • q).out⁻¹ * (g * q.out), zm_mem H g q⟩


