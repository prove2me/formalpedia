-- Prove2me | Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
-- name    : Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:34:14.493939+00:00
-- url     : https://prove2.me/theorems/ef1b7511-6a27-448f-b9dc-b52d51fa5907
-- title:
--   Symmetrization
-- statement:
--   Definitions and structural lemmas for Symmetrization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
namespace Formalism.CohomologicalDescent.Symmetrization
section JM
variable {A R : Type*} [Ring A] [Fintype R] [DecidableEq R]
def positionTransposition (ε : ℕ → R → R → A) (i j : ℕ) : A := ∑ b, ∑ b', ε i b b' * ε j b' b
variable (ε : ℕ → R → R → A) (H1 : ∀ j, GlRel (ε j))
  (H2 : ∀ i j, i ≠ j → ∀ a b c d, Commute (ε i a b) (ε j c d))
end JM
end Formalism.CohomologicalDescent.Symmetrization
open Polynomial
namespace Formalism.CohomologicalDescent.Symmetrization
section B
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]
def factorGenerator (EM : R → R → Module.End k M) (n : ℕ) : ℕ → R → R → Module.End k (Tens R P M n)
  | 0, a, b => onM k (EM a b)
  | (j + 1), a, b => if h : j < n then unitY k ⟨j, h⟩ a b else 0
noncomputable def evalAtCentral (t : k) : (Module.End k (Tens R P M n))[X] →+* Module.End k (Tens R P M n) :=
  Polynomial.eval₂RingHom' (RingHom.id _) (t • 1) (fun a => by
    show a * (t • (1 : Module.End k (Tens R P M n))) = (t • (1 : Module.End k (Tens R P M n))) * a
    simp)
end B
end Formalism.CohomologicalDescent.Symmetrization
open Polynomial
namespace Formalism.CohomologicalDescent.Symmetrization
section Ops
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
end Ops
section Set1
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  (S : HidaSetting k V P R)
variable [Fintype P] [Fintype R]
end Set1
section Set2
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)
end Set2
section Set3
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)
def leviRemainder (n : ℕ) (v0 : R × P) (z : Tens R P S.W (n + 1)) : Tens R P S.W n :=
  ∑ β, diagX k S.w v0.2 β (contr k 0 (v0.1, β) z) - ∑ b, diagY k S.EW b v0.1 (contr k 0 (b, v0.2) z)
def raisingRemainder (n : ℕ) (v : R × P) (z : Tens R P S.W (n + 1)) : Tens R P S.W n :=
  ∑ j, contr k j v (S.w • z - Om k S.EW j z) -
    ∑ j, ∑ l ∈ Finset.univ.filter (j < ·),
      (contr k j v (permY k (Equiv.swap j l) z) + contr k l v (permY k (Equiv.swap j l) z))
def firstPositionRemainder (n : ℕ) (v : R × P) (z : Tens R P S.W (n + 1)) : Tens R P S.W n :=
  contr k 0 v (S.w • z - Om k S.EW 0 z) -
    ∑ t : Fin n, (contr k 0 v (permY k (Equiv.swap 0 t.succ) z) +
      contr k t.succ v (permY k (Equiv.swap 0 t.succ) z))
def tailRemainder (n : ℕ) (v : R × P) (z : Tens R P S.W (n + 1)) : Tens R P S.W n :=
  ∑ j : Fin n, contr k j.succ v (S.w • z - Om k S.EW j.succ z) -
    ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·),
      (contr k j.succ v (permY k (Equiv.swap j.succ l.succ) z) +
        contr k l.succ v (permY k (Equiv.swap j.succ l.succ) z))
def flippedLetterTerm (n : ℕ) (v0 : R × P) (z : Tens R P S.W (n + 1)) (t : Fin n) : Tens R P S.W n :=
  fun g => z (Fin.cons (v0.1, (g t).2) (Function.update g t ((g t).1, v0.2)))
end Set3
section Set4
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)
end Set4
end Formalism.CohomologicalDescent.Symmetrization
open Polynomial
namespace Formalism.CohomologicalDescent.Symmetrization
section
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]
end
def permExtendLast {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  finSuccEquivLast.trans ((Equiv.optionCongr σ).trans finSuccEquivLast.symm)
end Formalism.CohomologicalDescent.Symmetrization
open Polynomial
namespace Formalism.CohomologicalDescent.Symmetrization
section Comb
variable {ι : Type*} {n : ℕ}
variable [DecidableEq ι]
variable [Fintype ι]
end Comb
section Lin
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [DecidableEq R] [DecidableEq P] [Fintype R]
  [Fintype P] {n : ℕ}
end Lin
section Fld
variable {k V P R : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R]
end Fld
end Formalism.CohomologicalDescent.Symmetrization
open Polynomial
namespace Formalism.CohomologicalDescent.Symmetrization
def stabilizerSubring {K Y : Type*} [CommRing K] [AddCommGroup Y] [Module K Y] (abelian₂ : AddSubgroup Y) :
    Subring (Module.End K Y) where
  carrier := {T | ∀ z ∈ abelian₂, T z ∈ abelian₂}
  mul_mem' := fun ha hb z hz => ha _ (hb z hz)
  one_mem' := fun _ hz => hz
  add_mem' := fun ha hb z hz => abelian₂.add_mem (ha z hz) (hb z hz)
  zero_mem' := fun _ _ => abelian₂.zero_mem
  neg_mem' := fun ha z hz => abelian₂.neg_mem (ha z hz)
section
variable {K R P M : Type*} [CommRing K] [AddCommGroup M] [Module K M] [DecidableEq R] [DecidableEq P] [Fintype R]
  {n : ℕ}
end
section
variable {K R P M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [DecidableEq R] [DecidableEq P]
  [Fintype R] [Fintype P] {n : ℕ}
noncomputable def descendToCoinvariants (T : Module.End K (Tens R P M n)) : Module.End K (Sym (R × P) n → M) :=
  ((n.factorial : K)⁻¹) • (toSym K ∘ₗ T ∘ₗ NmS K)
end
end Formalism.CohomologicalDescent.Symmetrization
open Polynomial
namespace Formalism.CohomologicalDescent.Symmetrization
section Beta
variable {R P : Type*} [DecidableEq R] [DecidableEq P]
def letterRoot (v : R × P) : P ⊕ R → ℤ := Pi.single (Sum.inl v.2) 1 - Pi.single (Sum.inr v.1) 1
def weightOfMultiset (s : Multiset (R × P)) : P ⊕ R → ℤ :=
  Sum.elim (fun α => (Multiset.countP (fun v : R × P => v.2 = α) s : ℤ))
    (fun b => -(Multiset.countP (fun v : R × P => v.1 = b) s : ℤ))
end Beta
section Wt
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
end Wt
end Formalism.CohomologicalDescent.Symmetrization
open Polynomial
namespace Formalism.CohomologicalDescent.Symmetrization
end Formalism.CohomologicalDescent.Symmetrization
open Polynomial
namespace Formalism.CohomologicalDescent.Symmetrization
end Formalism.CohomologicalDescent.Symmetrization
open Polynomial
namespace Formalism.CohomologicalDescent.Symmetrization
end Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
end Formalism.CohomologicalDescent.Symmetrization


