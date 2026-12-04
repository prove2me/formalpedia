-- Prove2me | Definitions.hex_75.hex_d5.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementEig
-- name    : Formalism_LocalToGlobal_AlgebraicTheory_StatementEig
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T15:45:28.256671+00:00
-- url     : https://prove2.me/theorems/75d58e52-76cb-565b-b32d-dbfb4093ffd7
-- title:
--   Statement Eig
-- statement:
--   Definitions and structural lemmas for Statement Eig, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/StatementEig.lean

import Definitions.hex_87.hex_36.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain
namespace Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL)
open Formalism.L2.Th1.GD (InMul frameM)
open Formalism.L2.Col (Fields Sp)
open Formalism.L2.Ker (Amb DVar)
open Classical in

def EigenFrameDual : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]), ¬ (p : ℤ) ∣ NumberField.discr E →
  ∀ τ₀ : E →+* ℂ, ∃ r : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → ℂ_[p], (∀ i, ‖r i‖ ≤ 1) ∧
    ∀ φ : E →+* ℂ, ∑ i, r i * ι (φ ((NumberField.RingOfIntegers.basis E i : 𝓞 E) : E)) = if φ = τ₀ then 1 else 0
def vecE {X : Fields} (σ₀ : X.K →+* ℂ) {a b : ℕ} (r : X.E) (β : Fin b) (α : Fin a) : DVar X.Tau a b → ℂ :=
  fun k => if k.2.1 = β ∧ k.2.2 = α then X.embC σ₀ k.1 r else 0
def KerFrame : Prop :=
  ∀ (X : Fields) (A : Amb X) (a b : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b))
    (L : PeriodPair) (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]),
    ¬ (p : ℤ) ∣ NumberField.discr X.E → Function.Injective (X.embC A.σ₀) → (∀ τ, ‖ι (A.cD τ)‖ ≤ 1) →
    (∃ n₀ : ℕ, ¬ p ∣ n₀ ∧ ∀ (r : 𝓞 X.E) (β : Fin b) (α : Fin a),
      InMul L (lamF A N N') ((n₀ : ℂ) • vecE A.σ₀ (r : X.E) β α)) →
    ∃ (J : Type) (_ : Fintype J) (v : J → DVar X.Tau a b → ℂ) (M : J → DVar X.Tau a b → ℂ_[p]),
      (∀ j, InMul L (lamF A N N') (v j)) ∧ (∀ j k, ‖M j k‖ ≤ 1) ∧
      ∀ i k, frameM (ι : ℂ →+* ℂ_[p]) v M i k = if i = k then ι (A.cD k.1) else 0
end Formalism.L2.AlgTh


