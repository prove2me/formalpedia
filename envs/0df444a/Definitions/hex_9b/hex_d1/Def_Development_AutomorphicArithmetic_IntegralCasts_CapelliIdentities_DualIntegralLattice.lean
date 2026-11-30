-- Prove2me | Definitions.hex_9b.hex_d1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DualIntegralLattice
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DualIntegralLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:27:32.356739+00:00
-- url     : https://prove2.me/theorems/9bd14b60-9546-4356-95a3-19e5c58e5b73
-- title:
--   Dual Integral Lattice
-- statement:
--   Definitions and structural lemmas for Dual Integral Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DualIntegralLattice.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
theorem UpperTheory.Reformulated.B.DualIntegralLattice.aux2 :
    ∀ (E : Type) [inst : Field E] [inst_1 : NumberField E], (Algebra.traceForm ℚ E).Nondegenerate := by
  intro E _ _
  exact traceForm_nondegenerate ℚ E
noncomputable def UpperTheory.Reformulated.B.DualIntegralLattice.dualInt :
    (E : Type) →
      [inst : Field E] → [inst_1 : NumberField E] → Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers E) → E :=
    fun (E : Type) [Field E] [NumberField E] (k : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers E)) ↦
      ((Algebra.traceForm ℚ E).dualBasis (UpperTheory.Reformulated.B.DualIntegralLattice.aux2 E) (NumberField.integralBasis E) :
          Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers E) → E)
        k


