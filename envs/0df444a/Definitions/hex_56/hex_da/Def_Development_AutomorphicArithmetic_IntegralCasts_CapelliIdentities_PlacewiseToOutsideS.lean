-- Prove2me | Definitions.hex_56.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PlacewiseToOutsideS
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PlacewiseToOutsideS
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:33:46.065966+00:00
-- url     : https://prove2.me/theorems/56da2aac-d2bc-4bcb-9853-da6f15a8b1c3
-- title:
--   Placewise To Outside S
-- statement:
--   Definitions and structural lemmas for Placewise To Outside S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PlacewiseToOutsideS.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.PlacewiseToOutsideS.cubeSign :
    {ι : Type} → [LinearOrder ι] → Finset ι → ι → ℤ :=
    fun {ι : Type} [LinearOrder ι] (t : Finset ι) (i : ι) ↦ (-1 : ℤ) ^ {x ∈ t | x < i}.card
noncomputable def UpperTheory.Reformulated.B.PlacewiseToOutsideS.wd :
    {k : Type} →
      [inst : Field k] →
        {ι : Type} →
          [LinearOrder ι] →
            {E : Type} →
              [inst_2 : AddCommGroup E] →
                [inst_3 : _root_.Module k E] → (ι → Module.End k E) → (Finset ι → E) →ₗ[k] Finset ι → E :=
    fun {k : Type} [Field k] {ι : Type} [LinearOrder ι] {E : Type} [AddCommGroup E] [_root_.Module k E]
        (w : ι → Module.End k E) ↦
      LinearMap.pi fun (t : Finset ι) ↦ ∑ i ∈ t, UpperTheory.Reformulated.B.PlacewiseToOutsideS.cubeSign t i • w i ∘ₗ LinearMap.proj (t.erase i)


