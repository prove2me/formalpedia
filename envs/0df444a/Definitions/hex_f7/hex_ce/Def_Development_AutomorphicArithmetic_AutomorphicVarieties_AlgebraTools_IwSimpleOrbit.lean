-- Prove2me | Definitions.hex_f7.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwSimpleOrbit
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwSimpleOrbit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:15:28.622112+00:00
-- url     : https://prove2.me/theorems/f7ceabcf-df83-461a-828f-501d408ff118
-- title:
--   Iw Simple Orbit
-- statement:
--   Definitions and structural lemmas for Iw Simple Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwSimpleOrbit.lean

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
section SlopeTestRemainingChoices
noncomputable def elem {R : Type} [CommRing R] {n : ℕ} {i j : Fin n} (h : i ≠ j) (a : R) : GL (Fin n) R :=
  ⟨1 + single i j a, 1 - single i j a,
    by simp [add_mul, mul_sub, single_mul_single_of_ne _ _ _ _ h.symm],
    by simp [sub_mul, mul_add, single_mul_single_of_ne _ _ _ _ h.symm]⟩
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
end SlopeTestRemainingChoices


