-- Prove2me | Definitions.hex_b5.hex_dd.Def_WeilConjectures_Etale_TateBases
-- name    : WeilConjectures_Etale_TateBases
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:29.333846+00:00
-- url     : https://prove2.me/theorems/b5ddf9e3-d48e-591b-bb7b-eac0d94453e7
-- title:
--   Compatible bases of the ℓ-power torsion of an ℓ-divisible abelian group
-- statement:
--   Let $A$ be an abelian group, $\ell$ a prime, `tors A m` $=A[m]$ (a $\mathbb Z/m$-module, instance `module_zmod_tors`), and `mulL ν`: $A[\ell^{\nu+2}]\to A[\ell^{\nu+1}]$, $x\mapsto\ell x$.
--   - `IsTateBasis ν b`: $\sum n_jb_j=0$ iff $\ell^{\nu+1}\mid n_j$ for all $j$. If $A[\ell^{\nu+1}]$ has $\ell^{r(\nu+1)}$ elements, such a family of size $r$ gives an isomorphism $(\mathbb Z/\ell^{\nu+1})^r\cong A[\ell^{\nu+1}]$.
--   - If $A$ is $\ell$-divisible and $|A[\ell^{\nu+1}]|=\ell^{r(\nu+1)}$ for all $\nu$, `tateBasis` is a compatible system of such bases ($\ell b^{(\nu+1)}_j=b^{(\nu)}_j$) and `tateEquiv ν`: $A[\ell^{\nu+1}]\cong(\mathbb Z/\ell^{\nu+1})^r$, compatible with `mulL` and reduction.
-- source:
--   Auxiliary material of this formalization (abelian groups (Tate modules)), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compatible bases of the ℓ-power torsion of an ℓ-divisible abelian group -/

noncomputable section

open scoped BigOperators

namespace WeilConjectures.Etale

variable {A : Type*} [AddCommGroup A] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The `m`-torsion subgroup of `A`. -/
abbrev tors (A : Type*) [AddCommGroup A] (m : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom (α := A) m).ker

lemma mem_tors {m : ℕ} {x : A} : x ∈ tors A m ↔ m • x = 0 := by
  simp [tors]

/-- The `m`-torsion of `A` is a `ℤ/m`-module. -/
instance module_zmod_tors (m : ℕ) [NeZero m] : Module (ZMod m) (tors A m) :=
  AddCommGroup.zmodModule (n := m) fun x ↦ Subtype.ext (mem_tors.1 x.2)

/-- Multiplication by `ℓ`, `A[ℓ^(ν+2)] → A[ℓ^(ν+1)]`. -/
def mulL (ν : ℕ) : tors A (ℓ ^ (ν + 1 + 1)) →+ tors A (ℓ ^ (ν + 1)) where
  toFun x := ⟨ℓ • (x : A), by
    rw [mem_tors, ← mul_nsmul, ← pow_succ']
    exact mem_tors.1 x.2⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

omit [Fact ℓ.Prime] in
@[simp] lemma coe_mulL (ν : ℕ) (x : tors A (ℓ ^ (ν + 1 + 1))) : (mulL ℓ ν x : A) = ℓ • (x : A) :=
  rfl

/-- `∑ n_j b_j = 0` exactly when `ℓ^(ν+1)` divides every `n_j`. -/
def IsTateBasis {r : ℕ} (ν : ℕ) (b : Fin r → A) : Prop :=
  ∀ n : Fin r → ℤ, ∑ j, n j • b j = 0 ↔ ∀ j, (ℓ : ℤ) ^ (ν + 1) ∣ n j

variable {ℓ}

lemma lc_intCast {m : ℕ} [NeZero m] {r : ℕ} (b : Fin r → tors A m) (n : Fin r → ℤ) :
    ((Fintype.linearCombination (ZMod m) b (fun j ↦ (n j : ZMod m)) : tors A m) : A) =
      ∑ j, n j • (b j : A) := by
  rw [Fintype.linearCombination_apply, AddSubgroup.val_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Int.cast_smul_eq_zsmul, AddSubgroup.coe_zsmul]

lemma bijective_of_isTateBasis {r ν : ℕ} (b : Fin r → tors A (ℓ ^ (ν + 1)))
    (hb : IsTateBasis ℓ ν fun j ↦ (b j : A))
    (hcard : Nat.card (tors A (ℓ ^ (ν + 1))) = ℓ ^ (r * (ν + 1))) :
    Function.Bijective (Fintype.linearCombination (ZMod (ℓ ^ (ν + 1))) b) := by
  have hinj : Function.Injective (Fintype.linearCombination (ZMod (ℓ ^ (ν + 1))) b) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : v = fun j ↦ (((v j).val : ℤ) : ZMod (ℓ ^ (ν + 1))) := funext fun j ↦ by simp
    rw [hv'] at hv
    have h0 := congrArg Subtype.val hv
    rw [lc_intCast] at h0
    have := (hb _).1 h0
    funext j
    rw [hv']
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast this j)
  have hfin : Finite (tors A (ℓ ^ (ν + 1))) := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
  have := Fintype.ofFinite (tors A (ℓ ^ (ν + 1)))
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard, ← pow_mul,
    mul_comm]

lemma isTateBasis_succ {r ν : ℕ} {b b' : Fin r → A} (hb : IsTateBasis ℓ ν b)
    (hb' : ∀ j, ℓ • b' j = b j) (htors : ∀ j, ℓ ^ (ν + 1 + 1) • b' j = 0) :
    IsTateBasis ℓ (ν + 1) b' := by
  intro n
  constructor
  · intro h
    have h1 : ∑ j, n j • b j = 0 := by
      have := congrArg (ℓ • ·) h
      simp only [smul_zero, Finset.smul_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hb', smul_comm]
    obtain ⟨w, hw⟩ : ∃ w : Fin r → ℤ, ∀ j, n j = (ℓ : ℤ) ^ (ν + 1) * w j :=
      ⟨fun j ↦ ((hb n).1 h1 j).choose, fun j ↦ ((hb n).1 h1 j).choose_spec⟩
    have h2 : ∑ j, ((ℓ : ℤ) ^ ν * w j) • b j = 0 := by
      rw [← h]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hw j, ← hb', mul_comm, mul_smul, mul_comm, mul_smul, pow_succ, mul_smul,
        natCast_zsmul]
    intro j
    obtain ⟨u, hu⟩ := (hb _).1 h2 j
    have hℓ : (ℓ : ℤ) ^ ν ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero)
    have hwu : w j = ℓ * u := by
      apply mul_left_cancel₀ hℓ
      rw [hu, pow_succ]
      ring
    exact ⟨u, by rw [hw j, hwu]; ring⟩
  · intro h
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    obtain ⟨u, hu⟩ := h j
    rw [hu, mul_comm, mul_smul]
    have : ((ℓ : ℤ) ^ (ν + 1 + 1)) • b' j = 0 := by
      rw [← Nat.cast_pow, natCast_zsmul, htors]
    rw [this, smul_zero]

lemma exists_isTateBasis_zero {r : ℕ} (hcard : Nat.card (tors A (ℓ ^ (0 + 1))) = ℓ ^ (r * (0 + 1))) :
    ∃ b : Fin r → tors A (ℓ ^ (0 + 1)), IsTateBasis ℓ 0 fun j ↦ (b j : A) := by
  have hℓ : Fact (ℓ ^ (0 + 1)).Prime := ⟨by simpa using (Fact.out : ℓ.Prime)⟩
  have hfin : Finite (tors A (ℓ ^ (0 + 1))) := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
  have : Module.Finite (ZMod (ℓ ^ (0 + 1))) (tors A (ℓ ^ (0 + 1))) := Module.Finite.of_finite
  have hrank : Module.finrank (ZMod (ℓ ^ (0 + 1))) (tors A (ℓ ^ (0 + 1))) = r := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod (ℓ ^ (0 + 1))) (V := tors A (ℓ ^ (0 + 1)))
    rw [hcard, Nat.card_zmod, ← pow_mul] at h
    have := Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le h
    simp only [zero_add, mul_one, one_mul] at this
    exact this.symm
  let B := Module.finBasisOfFinrankEq (ZMod (ℓ ^ (0 + 1))) (tors A (ℓ ^ (0 + 1))) hrank
  refine ⟨B, fun n ↦ ?_⟩
  have key : (∑ j, n j • ((B j : tors A _) : A) = 0) ↔
      (fun j ↦ (n j : ZMod (ℓ ^ (0 + 1)))) = 0 := by
    constructor
    · intro h
      have h1 : Fintype.linearCombination (ZMod (ℓ ^ (0 + 1))) (fun j ↦ B j)
          (fun j ↦ (n j : ZMod (ℓ ^ (0 + 1)))) = 0 :=
        Subtype.ext (by rw [lc_intCast]; exact h)
      rw [Fintype.linearCombination_apply] at h1
      exact funext (Fintype.linearIndependent_iff.1 B.linearIndependent _ h1)
    · intro h
      rw [← lc_intCast, h, map_zero]
      rfl
  rw [key, funext_iff]
  simp only [Pi.zero_apply]
  exact forall_congr' fun j ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _)

variable (hdiv : ∀ y : A, ∃ x, ℓ • x = y) {r : ℕ}
  (hcard : ∀ ν, Nat.card (tors A (ℓ ^ (ν + 1))) = ℓ ^ (r * (ν + 1)))

include hdiv hcard in

/-- A compatible system of bases of the `ℓ^(ν+1)`-torsion. -/
def tateBasis : ∀ ν, {b : Fin r → tors A (ℓ ^ (ν + 1)) // IsTateBasis ℓ ν fun j ↦ (b j : A)}
  | 0 => ⟨(exists_isTateBasis_zero (hcard 0)).choose, (exists_isTateBasis_zero (hcard 0)).choose_spec⟩
  | ν + 1 =>
    let b := tateBasis ν
    have hb' : ∀ j, ℓ • (hdiv (b.1 j)).choose = b.1 j := fun j ↦ (hdiv _).choose_spec
    have ht : ∀ j, ℓ ^ (ν + 1 + 1) • (hdiv (b.1 j)).choose = 0 := fun j ↦ by
      rw [pow_succ, mul_nsmul', hb']
      exact mem_tors.1 (b.1 j).2
    ⟨fun j ↦ ⟨(hdiv (b.1 j)).choose, mem_tors.2 (ht j)⟩, isTateBasis_succ b.2 hb' ht⟩

lemma tateBasis_succ (ν : ℕ) (j : Fin r) :
    ℓ • ((tateBasis hdiv hcard (ν + 1)).1 j : A) = (tateBasis hdiv hcard ν).1 j :=
  (hdiv _).choose_spec

/-- `A[ℓ^(ν+1)] ≃ (ℤ/ℓ^(ν+1))^r`, compatible with multiplication by `ℓ`. -/
def tateEquiv (ν : ℕ) : tors A (ℓ ^ (ν + 1)) ≃+ (Fin r → ZMod (ℓ ^ (ν + 1))) :=
  (LinearEquiv.ofBijective _ (bijective_of_isTateBasis _ (tateBasis hdiv hcard ν).2
    (hcard ν))).symm.toAddEquiv

lemma tateEquiv_symm_apply (ν : ℕ) (v : Fin r → ZMod (ℓ ^ (ν + 1))) :
    (tateEquiv hdiv hcard ν).symm v =
      Fintype.linearCombination (ZMod (ℓ ^ (ν + 1))) (tateBasis hdiv hcard ν).1 v :=
  rfl

theorem tateEquiv_mulL (ν : ℕ) (x : tors A (ℓ ^ (ν + 1 + 1))) (j : Fin r) :
    tateEquiv hdiv hcard ν (mulL ℓ ν x) j = redZ ν (tateEquiv hdiv hcard (ν + 1) x j) := by
  set v := tateEquiv hdiv hcard (ν + 1) x
  let n : Fin r → ℤ := fun j ↦ ((v j).val : ℤ)
  have hv : v = fun j ↦ (n j : ZMod (ℓ ^ (ν + 1 + 1))) := funext fun j ↦ by simp [n]
  have hx : x = (tateEquiv hdiv hcard (ν + 1)).symm v := by simp [v]
  have hred : (fun j ↦ redZ ν (v j)) = fun j ↦ (n j : ZMod (ℓ ^ (ν + 1))) :=
    funext fun j ↦ by rw [hv, map_intCast]
  have key : mulL ℓ ν x = (tateEquiv hdiv hcard ν).symm (fun j ↦ redZ ν (v j)) := by
    apply Subtype.ext
    rw [hred, tateEquiv_symm_apply, lc_intCast, coe_mulL, hx, hv, tateEquiv_symm_apply, lc_intCast,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_comm, tateBasis_succ]
  rw [key, AddEquiv.apply_symm_apply]

end WeilConjectures.Etale


