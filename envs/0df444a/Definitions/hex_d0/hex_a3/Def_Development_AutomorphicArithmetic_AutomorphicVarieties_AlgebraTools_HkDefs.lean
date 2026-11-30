-- Prove2me | Definitions.hex_d0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDefs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDefs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:59:18.29231+00:00
-- url     : https://prove2.me/theorems/d0a365bc-7b38-4c5e-a292-199c666f4c6f
-- title:
--   Hk Defs
-- statement:
--   Definitions and structural lemmas for Hk Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HkDefs.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Equiv
namespace UpperTheory.V.AlgebraTools.Hk
variable (R : Type) [CommRing R] (n : ℕ)
def pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
def De : MvPolynomial (Fin n) R := ∏ p ∈ pairs n, (X p.2 - X p.1)
variable {R} in

def NN (q : R) : MvPolynomial (Fin n) R := ∏ p ∈ pairs n, (X p.2 - C q * X p.1)
variable {R n}
def alt (x : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R := ∑ w : Perm (Fin n), Perm.sign w • rename w x
open Classical in

def dd (x : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  if h : ∃ y, De R n * y = alt x then h.choose else 0
def invSet (w : Perm (Fin n)) : Finset (Fin n × Fin n) := (pairs n).filter fun p => w⁻¹ p.2 < w⁻¹ p.1
def invN (w : Perm (Fin n)) : ℕ := (invSet w).card
variable (n) in

def poin (q : R) : R := ∑ w : Perm (Fin n), q ^ invN w
def IsDual {ι : Type} [Fintype ι] (a b : ι → MvPolynomial (Fin n) R) : Prop :=
  ∀ w : Perm (Fin n), ∑ i, a i * rename w (b i) = if w = 1 then De R n else 0
structure Bern (n : ℕ) (q : R) (H : Type) [Ring H] [Algebra R H] where
  th : MvPolynomial (Fin n) R →ₐ[R] H
  T : Perm (Fin n) → H
  T_one : T 1 = 1
  T_mul : ∀ a b : Fin n, a.val + 1 = b.val → ∀ w : Perm (Fin n), w⁻¹ a < w⁻¹ b → T (swap a b * w) = T (swap a b) * T w
  T_sq : ∀ a b : Fin n, a.val + 1 = b.val → T (swap a b) * T (swap a b) = (q - 1) • T (swap a b) + q • (1 : H)
  comm : ∀ a b : Fin n, a.val + 1 = b.val → ∀ j, j ≠ a → j ≠ b → T (swap a b) * th (X j) = th (X j) * T (swap a b)
  relA : ∀ a b : Fin n, a.val + 1 = b.val →
    T (swap a b) * th (X a) = th (X b) * T (swap a b) + (q - 1) • th (X a)
  relB : ∀ a b : Fin n, a.val + 1 = b.val →
    T (swap a b) * th (X b) = th (X a) * T (swap a b) - (q - 1) • th (X a)
namespace Bern
variable {q : R} {H : Type} [Ring H] [Algebra R H] (b : Bern n q H)
def one : H := ∑ w, b.T w
def Faithful : Prop := ∀ x, b.th x * b.one = 0 → x = 0
def sph (V : Type) [AddCommGroup V] [Module R V] [Module H V] [IsScalarTower R H V] : Submodule R V where
  carrier := {v | ∀ a c : Fin n, a.val + 1 = c.val → b.T (swap a c) • v = q • v}
  add_mem' hu hv a c h := by rw [smul_add, hu a c h, hv a c h, smul_add]
  zero_mem' _ _ _ := by rw [smul_zero, smul_zero]
  smul_mem' r v hv a c h := by
    rw [← algebraMap_smul H r v, ← mul_smul, ← Algebra.commutes, mul_smul, hv a c h, algebraMap_smul, algebraMap_smul,
      smul_comm]
end Bern
def Bern.std (R : Type) [CommRing R] (n : ℕ) : Bern n (1 : R) (Module.End R (MvPolynomial (Fin n) R)) where
  th := Algebra.lsmul R R _
  T w := (rename w).toLinearMap
  T_one := LinearMap.ext fun x => by simp
  T_mul a b _ w _ := LinearMap.ext fun x => by simp [rename_rename]
  T_sq a b _ := LinearMap.ext fun x => by
    simp [rename_rename, Function.comp_def]
    first | exact rename_id_apply x | exact AlgHom.congr_fun rename_id x
  comm a b _ j ha hb := LinearMap.ext fun x => by simp [swap_apply_of_ne_of_ne ha hb]
  relA a b _ := LinearMap.ext fun x => by simp
  relB a b _ := LinearMap.ext fun x => by simp
end UpperTheory.V.AlgebraTools.Hk
end


