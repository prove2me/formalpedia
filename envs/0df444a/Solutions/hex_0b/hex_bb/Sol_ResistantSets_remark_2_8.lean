-- Prove2me | solution 1 for ResistantSets.remark_2_8
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T16:46:31.97468+00:00
-- url     : https://prove2.me/submissions/5c0d5a80-464c-4ddd-a046-0d1241e5a620

import Mathlib
import Definitions.hex_95.hex_c9.Def_ResistantSets_IsResistant
import Definitions.hex_3c.hex_81.Def_ResistantSets_Rk1
import Definitions.hex_0f.hex_42.Def_ResistantSets_R5

/-!
Remark 2.8: `R_{k,1}` (`k ≥ 1`) and `R₅` are resistant.

Lemma P: if `S₁ ⊆ {0,1}ᵐ` and its complement are resistant, so is `T = S₁ ∗ {0}`.
Twist by `X = (u, t)`. If `X ∈ T`, `0` is the only minimal point of `T △ X`. Otherwise
`e_last ∈ T △ X`, so a minimal point with last coordinate `1` is `e_last`; a minimal point with
last coordinate `0` is `(y, 0)` with `y` minimal in `S' △ u`, where `S' = S₁` (`t = 0`) or
`S̄₁` (`t = 1`). Two distinct minimal points meeting in a coordinate are then both of the second
kind and contradict resistance of `S'`.
`{0, 1} △ u = {u, ū}`: distinct points are disjoint. Its complement twisted by `u` contains `0`
unless `u ∈ {0, 1}`, and then it contains every `eᵢ` (`m ≥ 2`), so each minimal point is a
unit vector. `R` and `R̄` (in `{0,1}⁴`) are resistant by a kernel check over Bool quadruples.
-/

namespace ResistantSets.Common
open ResistantSets

theorem rs_mem_twist {n : ℕ} (S : Finset (Fin n → Bool)) (x y : Fin n → Bool) :
    y ∈ twist S x ↔ vxor y x ∈ S := by
  unfold twist
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
    have : vxor (vxor z x) x = z := by funext j; simp [vxor]
    rwa [this]
  · intro h
    exact Finset.mem_image.2 ⟨vxor y x, h, by funext j; simp [vxor]⟩

@[simp] theorem rs_vxor_apply {n : ℕ} (x y : Fin n → Bool) (j : Fin n) :
    vxor x y j = xor (x j) (y j) := rfl

@[simp] theorem rs_unitVec_apply {n : ℕ} (i j : Fin n) : unitVec i j = decide (j = i) := rfl

theorem rs_isMinimalPoint_twist {n : ℕ} (S : Finset (Fin n → Bool)) (x a : Fin n → Bool) :
    IsMinimalPoint (twist S x) a ↔
      vxor a x ∈ S ∧ ∀ c, vxor c x ∈ S → (∀ i, c i = true → a i = true) → c = a := by
  unfold IsMinimalPoint
  simp only [rs_mem_twist]

/-- If `0 ∈ S △ x`, a minimal point of `S △ x` is `0`. -/
theorem rs_minimalPoint_eq_zero {n : ℕ} (S : Finset (Fin n → Bool)) (x a : Fin n → Bool)
    (h0 : x ∈ S) (ha : IsMinimalPoint (twist S x) a) : a = fun _ => false := by
  rw [rs_isMinimalPoint_twist] at ha
  exact (ha.2 (fun _ => false) (by convert h0 using 1; funext j; simp) (by simp)).symm

/-- Membership in `S₁ ∗ {0}`. -/
theorem rs_mem_reflProd_zero {m : ℕ} (S₁ : Finset (Fin m → Bool)) (z : Fin (m + 1) → Bool) :
    z ∈ reflProd (n₂ := 1) S₁ {fun _ => false} ↔ (Fin.init z ∈ S₁ ↔ z (Fin.last m) = false) := by
  unfold reflProd
  have hl : (fun j : Fin 1 => z (Fin.natAdd m j)) ∈ ({fun _ => false} : Finset (Fin 1 → Bool)) ↔
      z (Fin.last m) = false := by
    rw [Finset.mem_singleton]
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext j; rw [Subsingleton.elim j 0]; exact h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl]
  change ((Fin.init z ∈ S₁ ∧ _) ∨ (Fin.init z ∉ S₁ ∧ ¬ _)) ↔ _
  tauto

/-- Lemma P: if `S₁` and its complement are resistant, so is the reflective product `S₁ ∗ {0}`
(first proved in remark_2_8). -/
theorem rs_reflProd_zero_resistant {m : ℕ} (S₁ : Finset (Fin m → Bool))
    (h₁ : IsResistant S₁) (h₂ : IsResistant S₁ᶜ) :
    IsResistant (reflProd (n₂ := 1) S₁ {fun _ => false}) := by
  intro X a b ha hb hab i hi
  by_cases hX : X ∈ reflProd (n₂ := 1) S₁ {fun _ => false}
  · have := congrFun (rs_minimalPoint_eq_zero _ X a hX ha) i
    simp [this] at hi
  have hT : ∀ c : Fin (m + 1) → Bool, c (Fin.last m) = false →
      (vxor c X ∈ reflProd (n₂ := 1) S₁ {fun _ => false} ↔
        (vxor (Fin.init c) (Fin.init X) ∈ S₁ ↔ X (Fin.last m) = false)) := by
    intro c hc
    rw [rs_mem_reflProd_zero]
    have : Fin.init (vxor c X) = vxor (Fin.init c) (Fin.init X) := rfl
    rw [this]; simp [hc]
  have hXT : ¬ (Fin.init X ∈ S₁ ↔ X (Fin.last m) = false) := by
    rwa [rs_mem_reflProd_zero] at hX
  have he : vxor (unitVec (Fin.last m)) X ∈ reflProd (n₂ := 1) S₁ {fun _ => false} := by
    rw [rs_mem_reflProd_zero]
    have h1 : Fin.init (vxor (unitVec (Fin.last m)) X) = Fin.init X := by
      funext j; simp [Fin.init, (Fin.castSucc_lt_last j).ne]
    rw [h1]; simp only [rs_vxor_apply, rs_unitVec_apply, decide_true]
    cases ht : X (Fin.last m) <;> simp_all
  -- a minimal point with last coordinate true is `e_last`
  have hlast : ∀ p, IsMinimalPoint (twist (reflProd (n₂ := 1) S₁ {fun _ => false}) X) p →
      p (Fin.last m) = true → p = unitVec (Fin.last m) := by
    intro p hp hpL
    rw [rs_isMinimalPoint_twist] at hp
    refine (hp.2 _ he ?_).symm
    intro j hj; simp at hj; subst hj; exact hpL
  have hfalse : ∀ p, IsMinimalPoint (twist (reflProd (n₂ := 1) S₁ {fun _ => false}) X) p →
      p i = true → p (Fin.last m) = false := by
    intro p hp hpi
    by_contra h
    have hpe := hlast p hp (by simpa using h)
    have hiL : i = Fin.last m := by rw [hpe] at hpi; simpa using hpi
    subst hiL
    exact hab ((hlast a ha hi.1).trans (hlast b hb hi.2).symm)
  have haL := hfalse a ha hi.1
  have hbL := hfalse b hb hi.2
  have hiL : i ≠ Fin.last m := by intro h; rw [h] at hi; simp [haL] at hi
  obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hiL
  obtain ⟨S', hS', hS'res⟩ : ∃ S' : Finset (Fin m → Bool),
      (∀ y, y ∈ S' ↔ (y ∈ S₁ ↔ X (Fin.last m) = false)) ∧ IsResistant S' := by
    cases X (Fin.last m)
    · exact ⟨S₁, by simp, h₁⟩
    · exact ⟨S₁ᶜ, by simp, h₂⟩
  have hres : ∀ p, IsMinimalPoint (twist (reflProd (n₂ := 1) S₁ {fun _ => false}) X) p →
      p (Fin.last m) = false → IsMinimalPoint (twist S' (Fin.init X)) (Fin.init p) := by
    intro p hp hpL
    rw [rs_isMinimalPoint_twist] at hp ⊢
    refine ⟨(hS' _).2 ((hT p hpL).1 hp.1), fun c' hc' hle => ?_⟩
    have hcL : (Fin.snoc c' false : Fin (m + 1) → Bool) (Fin.last m) = false := by simp
    have := hp.2 (Fin.snoc c' false) ((hT _ hcL).2 (by simpa using (hS' _).1 hc')) (by
      intro j hj
      refine Fin.lastCases ?_ (fun j' hj' => ?_) j hj
      · intro h; simp at h
      · exact hle j' (by simpa using hj'))
    rw [← this]; simp
  exact hS'res (Fin.init X) _ _ (hres a ha haL) (hres b hb hbL) (by
    intro h; apply hab
    rw [← Fin.snoc_init_self a, ← Fin.snoc_init_self b, h, haL, hbL]) i' hi

/-- `{0, 1}` is resistant: distinct points of `{0, 1} △ x = {x, x̄}` are disjoint. -/
theorem rs_zeroOne_resistant {m : ℕ} :
    IsResistant ({fun _ => false, fun _ => true} : Finset (Fin m → Bool)) := by
  intro x a b ha hb hab i hi
  have key : ∀ p, IsMinimalPoint (twist {fun _ => false, fun _ => true} x) p →
      (∀ j, p j = x j) ∨ (∀ j, p j = !x j) := by
    intro p hp
    rw [rs_isMinimalPoint_twist] at hp
    rcases Finset.mem_insert.1 hp.1 with h | h
    · left; intro j; have := congrFun h j; cases hpj : p j <;> cases hxj : x j <;> simp_all
    · right; intro j; have := congrFun (Finset.mem_singleton.1 h) j
      cases hpj : p j <;> cases hxj : x j <;> simp_all
  rcases key a ha with h1 | h1 <;> rcases key b hb with h2 | h2
  · exact hab (funext fun j => (h1 j).trans (h2 j).symm)
  · have := hi.1; have := hi.2; rw [h1 i] at *; rw [h2 i] at *; simp_all
  · have := hi.1; have := hi.2; rw [h1 i] at *; rw [h2 i] at *; simp_all
  · exact hab (funext fun j => (h1 j).trans (h2 j).symm)

/-- The complement of `{0, 1}` in `{0,1}ᵐ`, `m ≥ 2`, is resistant: twisted by `x`, it contains
`0` unless `x ∈ {0, 1}`, and then it contains every unit vector. -/
theorem rs_zeroOne_compl_resistant {m : ℕ} (hm : 2 ≤ m) :
    IsResistant ({fun _ => false, fun _ => true} : Finset (Fin m → Bool))ᶜ := by
  intro x a b ha hb hab i hi
  by_cases h0 : x ∈ ({fun _ => false, fun _ => true} : Finset (Fin m → Bool))ᶜ
  · have := congrFun (rs_minimalPoint_eq_zero _ x a h0 ha) i
    simp [this] at hi
  have hx : (∀ j, x j = false) ∨ (∀ j, x j = true) := by
    rw [Finset.mem_compl, not_not, Finset.mem_insert, Finset.mem_singleton] at h0
    rcases h0 with h | h
    · left; intro j; exact congrFun h j
    · right; intro j; exact congrFun h j
  obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
  have he : vxor (unitVec i) x ∈ ({fun _ => false, fun _ => true} : Finset (Fin m → Bool))ᶜ := by
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> have h1 := congrFun h i <;> have h2 := congrFun h j <;>
      rcases hx with hx | hx <;> simp [hx, hj] at h1 h2
  have hunit : ∀ p, IsMinimalPoint
      (twist ({fun _ => false, fun _ => true} : Finset (Fin m → Bool))ᶜ x) p → p i = true → p = unitVec i := by
    intro p hp hpi
    rw [rs_isMinimalPoint_twist] at hp
    refine (hp.2 _ he ?_).symm
    intro k hk; simp at hk; subst hk; exact hpi
  exact hab ((hunit a ha hi.1).trans (hunit b hb hi.2).symm)

/-- `R` as a Bool function of a point of `{0,1}⁴`: at most one change between neighbours. -/
def rs_rfourB (y : Fin 4 → Bool) : Bool :=
  let c0 := y 0 != y 1; let c1 := y 1 != y 2; let c2 := y 2 != y 3
  !(c0 && c1) && !(c0 && c2) && !(c1 && c2)

theorem rs_forall_fin4 {P : (Fin 4 → Bool) → Prop} :
    (∀ x, P x) ↔ ∀ b0 b1 b2 b3 : Bool, P ![b0, b1, b2, b3] := by
  constructor
  · intro h b0 b1 b2 b3; exact h _
  · intro h x
    have : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
    rw [this]; exact h _ _ _ _

theorem rs_mem_rfour (y : Fin 4 → Bool) : y ∈ Rfour ↔ rs_rfourB y = true := by
  simp only [Rfour, Finset.mem_filter, Finset.mem_univ, true_and]
  revert y
  rw [rs_forall_fin4]
  decide +kernel

theorem rs_rfour_resistant : IsResistant Rfour := by
  unfold IsResistant
  simp only [rs_isMinimalPoint_twist, rs_mem_rfour]
  simp only [rs_forall_fin4]
  decide +kernel

theorem rs_rfour_compl_resistant : IsResistant Rfourᶜ := by
  unfold IsResistant
  simp only [rs_isMinimalPoint_twist, Finset.mem_compl, rs_mem_rfour]
  simp only [rs_forall_fin4]
  decide +kernel

end ResistantSets.Common

open ResistantSets ResistantSets.Common in
theorem solution :
    (∀ k : ℕ, 1 ≤ k → ResistantSets.IsResistant (ResistantSets.Rk1 k)) ∧
      ResistantSets.IsResistant ResistantSets.R5 :=
  ⟨fun k hk => rs_reflProd_zero_resistant _ rs_zeroOne_resistant
      (rs_zeroOne_compl_resistant (by omega)),
    rs_reflProd_zero_resistant _ rs_rfour_resistant rs_rfour_compl_resistant⟩
