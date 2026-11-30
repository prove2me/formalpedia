-- Prove2me | Definitions.hex_94.hex_e5.Def_Formalism_MahlerMeasure_IsIntegral
-- name    : Formalism_MahlerMeasure_IsIntegral
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T20:11:50.416889+00:00
-- url     : https://prove2.me/theorems/94e58df7-15e9-479d-95a0-984635a14d5d
-- title:
--   Is Integral
-- statement:
--   Definitions and structural lemmas for Is Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/IsIntegral.lean

import Definitions.hex_59.hex_20.Def_Formalism_MahlerMeasure_GoodCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.GM.M
open MvPolynomial Finset
def IsIntegral' {σ : Type} (p : ℕ) [Fact p.Prime] (u : MvPolynomial σ ℚ_[p]) : Prop :=
  ∀ m, ‖u.coeff m‖ ≤ 1
def LevelDecomp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (σ : Type) (r : ℕ) (w e : Fin r → σ), Function.Injective w → Function.Injective e →
    (∀ c d, w c ≠ e d) →
    ∀ (o n : ℕ) (u : MvPolynomial σ ℚ_[p]), Formalism.GM.BiHom w e o n u →
      (∃ v : ℕ → MvPolynomial σ ℚ_[p],
        (∀ l, Formalism.GM.tieF w e (v l) = 0 ∧ Formalism.GM.BiHom w e (o - l) (n - l) (v l)) ∧
        u = ∑ l ∈ range (min o n + 1), (Formalism.GM.tieE w e ^ l) (v l)) ∧
      (∀ v v' : ℕ → MvPolynomial σ ℚ_[p],
        (∀ l, Formalism.GM.tieF w e (v l) = 0 ∧ Formalism.GM.BiHom w e (o - l) (n - l) (v l)) →
        (∀ l, Formalism.GM.tieF w e (v' l) = 0 ∧ Formalism.GM.BiHom w e (o - l) (n - l) (v' l)) →
        ∑ l ∈ range (min o n + 1), (Formalism.GM.tieE w e ^ l) (v l) =
          ∑ l ∈ range (min o n + 1), (Formalism.GM.tieE w e ^ l) (v' l) →
        ∀ l ≤ min o n, v l = v' l) ∧
      (∀ (l l' : ℕ) (a b : MvPolynomial σ ℚ_[p]), l ≠ l' →
        Formalism.GM.tieF w e a = 0 → Formalism.GM.BiHom w e (o - l) (n - l) a → l ≤ min o n →
        Formalism.GM.tieF w e b = 0 → Formalism.GM.BiHom w e (o - l') (n - l') b → l' ≤ min o n →
        fock p ((Formalism.GM.tieE w e ^ l) a) ((Formalism.GM.tieE w e ^ l') b) = 0)
def PhiInt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (σ : Type) (r : ℕ) (w e : Fin r → σ), Function.Injective w → Function.Injective e →
    (∀ c d, w c ≠ e d) → 1 ≤ r →
    ∀ (o n z : ℕ) (u : MvPolynomial σ ℚ_[p]), IsIntegral' p u →
      IsIntegral' p (((p : ℚ_[p]) ^ ((r + 1) * (Nat.log p (o + n + r + z) + 1))) • Formalism.GM.tiePhi w e o n z u)
end Formalism.GM.M


