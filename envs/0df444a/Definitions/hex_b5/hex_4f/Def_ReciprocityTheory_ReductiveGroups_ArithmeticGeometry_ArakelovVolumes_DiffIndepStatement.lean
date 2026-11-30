-- Prove2me | Definitions.hex_b5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_DiffIndepStatement
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_DiffIndepStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:32:25.180081+00:00
-- url     : https://prove2.me/theorems/b54f1bf5-39a1-55a8-b19f-6a2dc99a88c2
-- title:
--   Diff Indep Statement
-- statement:
--   Definitions and structural lemmas for Diff Indep Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/DiffIndepStatement.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.AR
def DiffIndepStatement.{u, v} : Prop :=
  ∀ (K : Type u) (Ω : Type v) [Field K] [Field Ω] [Algebra K Ω] [CharZero K] (D : ℕ)
    (x : Fin D → Ω),
    LinearIndependent Ω (fun k => KaehlerDifferential.D K Ω (x k)) → AlgebraicIndependent K x
def DiffBasisStatement.{u, v} : Prop :=
  ∀ (K : Type u) (Ω : Type v) [Field K] [Field Ω] [Algebra K Ω] [CharZero K] (D : ℕ)
    (x : Fin D → Ω),
    (⊤ : IntermediateField K Ω).FG → Algebra.trdeg K Ω = D →
    LinearIndependent Ω (fun k => KaehlerDifferential.D K Ω (x k)) →
    FiniteDimensional (IntermediateField.adjoin K (Set.range x)) Ω ∧
      Algebra.IsSeparable (IntermediateField.adjoin K (Set.range x)) Ω
end ReciprocityTheory.ChartRestriction.G.AR


