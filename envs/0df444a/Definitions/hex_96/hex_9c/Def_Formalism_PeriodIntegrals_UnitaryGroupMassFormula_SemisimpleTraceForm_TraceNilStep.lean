-- Prove2me | Definitions.hex_96.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_TraceNilStep
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_TraceNilStep
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T17:13:06.731665+00:00
-- url     : https://prove2.me/theorems/969c2ede-667a-4465-93f3-67a32d3fb5bf
-- title:
--   Trace Nil Step
-- statement:
--   Definitions and structural lemmas for Trace Nil Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemisimpleTraceForm/TraceNilStep.lean

import Mathlib
import Definitions.hex_8c.hex_80.Def_Formalism_PeriodIntegrals_SSAscent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI.SSAscent.UnitaryGroupMassFormula
open PI.SSAscent
def TrNondeg {k : Type} [Field k] {a : ℕ} (A : Subalgebra k (Matrix (Fin a) (Fin a) k)) : Prop :=
  ∀ x ∈ A, (∀ y ∈ A, Matrix.trace (x * y) = 0) → x = 0
def imAlg {Γ : Type} [Group Γ] {k : Type} [Field k] {a : ℕ} (ρ : Γ →* GL (Fin a) k) :
    Subalgebra k (Matrix (Fin a) (Fin a) k) :=
  Algebra.adjoin k (Set.range fun g => (ρ g : Matrix (Fin a) (Fin a) k))
def TraceNilStep : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : ℕ) (M : Matrix (Fin a) (Fin a) K),
    (∀ m : ℕ, 0 < m → Matrix.trace (M ^ m) = 0) → IsNilpotent M
def AscendStep : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (a : ℕ) (S : Set (Matrix (Fin a) (Fin a) K)),
    TrNondeg (Algebra.adjoin K S) →
      TrNondeg (Algebra.adjoin L ((algebraMap K L).mapMatrix '' S))
def DownStep : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (Γ : Type) [Group Γ] (a : ℕ) (ρ : Γ →* GL (Fin a) K),
    IsSSRep ρ → TrNondeg (imAlg ρ)
def UpStep : Prop :=
  ∀ (k : Type) [Field k] (Γ : Type) [Group Γ] (a : ℕ) (ρ : Γ →* GL (Fin a) k),
    TrNondeg (imAlg ρ) → IsSSRep ρ
end PI.SSAscent.UnitaryGroupMassFormula


