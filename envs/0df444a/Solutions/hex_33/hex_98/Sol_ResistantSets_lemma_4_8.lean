-- Prove2me | solution 1 for ResistantSets.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T16:26:08.104167+00:00
-- url     : https://prove2.me/submissions/e0ec016a-14d0-4598-902a-a28a4c82bfc3

import Mathlib
import Definitions.hex_18.hex_c0.Def_ResistantSets_twist
import Definitions.hex_95.hex_c9.Def_ResistantSets_IsResistant
import Definitions.hex_ad.hex_bb.Def_ResistantSets_IsValidPair

/-!
Informal proof. Put T = S △ x, so z ∈ T ↔ z △ x ∈ S, and p = y △ x, a minimal point of T.
0 ∉ T and eᵢ ∉ T. The pair claims reduce to minimality of p or p △ eᵢ in T △ eᵢ.
* pᵢ = 1: p △ eᵢ ≤ p, so p △ eᵢ ∉ T, i.e. y △ eᵢ ∉ S. For c ∈ T △ eᵢ below p △ eᵢ,
  c △ eᵢ ∈ T lies below p, so equals p. This is (ii).
* pᵢ = 0: Remark 4.7: every z ∈ T below p + eᵢ with zᵢ = 1 equals p + eᵢ (take a minimal
  z' ≤ z; if z'ᵢ = 0 then z' = p; else z' ≠ p, and resistance makes z' disjoint from p, so
  z' = eᵢ ∉ T). Then p + eᵢ ∈ T gives (i), otherwise (ii).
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

@[simp] theorem rs_cmpl_apply {n : ℕ} (x : Fin n → Bool) (j : Fin n) : cmpl x j = !x j := rfl

@[simp] theorem rs_chi_apply {n : ℕ} (C : Finset (Fin n)) (j : Fin n) :
    chi C j = decide (j ∈ C) := rfl

theorem rs_vxor_comm {n : ℕ} (x y : Fin n → Bool) : vxor x y = vxor y x := by
  funext j; simp [Bool.xor_comm]

theorem rs_vxor_assoc {n : ℕ} (x y z : Fin n → Bool) :
    vxor (vxor x y) z = vxor x (vxor y z) := by
  funext j; simp

@[simp] theorem rs_vxor_vxor_cancel {n : ℕ} (x y : Fin n → Bool) : vxor (vxor x y) y = x := by
  funext j; simp

@[simp] theorem rs_vxor_self {n : ℕ} (x : Fin n → Bool) : vxor x x = fun _ => false := by
  funext j; simp

@[simp] theorem rs_vxor_zero {n : ℕ} (x : Fin n → Bool) : vxor x (fun _ => false) = x := by
  funext j; simp

theorem rs_cmpl_eq_vxor {n : ℕ} (x : Fin n → Bool) : cmpl x = vxor x (fun _ => true) := by
  funext j; simp

/-- The support order on `{0,1}ⁿ` is the pointwise order of `Fin n → Bool`. -/
theorem rs_le_iff {n : ℕ} (c a : Fin n → Bool) : c ≤ a ↔ ∀ i, c i = true → a i = true := by
  simp only [Pi.le_def, Bool.le_iff_imp]

theorem rs_isMinimalPoint_iff {n : ℕ} (T : Finset (Fin n → Bool)) (a : Fin n → Bool) :
    IsMinimalPoint T a ↔ Minimal (· ∈ T) a := by
  unfold IsMinimalPoint
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun c hc hca => (h c hc ((rs_le_iff c a).1 hca)).ge⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun c hc hca => le_antisymm ((rs_le_iff c a).2 hca) (h hc ((rs_le_iff c a).2 hca))⟩

/-- Every point of a set of `{0,1}ⁿ` lies above a minimal point of that set. -/
theorem rs_exists_minimalPoint_le {n : ℕ} (T : Finset (Fin n → Bool)) (a : Fin n → Bool)
    (ha : a ∈ T) : ∃ b, IsMinimalPoint T b ∧ ∀ i, b i = true → a i = true := by
  obtain ⟨b, hba, hb⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ T) a ha
  exact ⟨b, (rs_isMinimalPoint_iff T b).2 hb, (rs_le_iff b a).1 hba⟩

/-- Minimal points of `S △ x`, stated without the image. -/
theorem rs_isMinimalPoint_twist {n : ℕ} (S : Finset (Fin n → Bool)) (x a : Fin n → Bool) :
    IsMinimalPoint (twist S x) a ↔
      vxor a x ∈ S ∧ ∀ c, vxor c x ∈ S → (∀ i, c i = true → a i = true) → c = a := by
  unfold IsMinimalPoint
  simp only [rs_mem_twist]

end ResistantSets.Common

open ResistantSets ResistantSets.Common in
theorem solution {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n → Bool)) (hS : IsResistant S)
    (x y : Fin n → Bool) (hxy : ResistantSets.IsValidPair S x y) (i : Fin n)
    (hi : vxor x (unitVec i) ∉ S) :
    Xor (vxor y (unitVec i) ∈ S ∧
        ResistantSets.IsValidPair S (vxor x (unitVec i)) (vxor y (unitVec i)))
      (vxor y (unitVec i) ∉ S ∧ ResistantSets.IsValidPair S (vxor x (unitVec i)) y) := by
  obtain ⟨hx, hy, hmin⟩ := hxy
  set p := vxor y x with hp
  have hmin' := (rs_isMinimalPoint_twist S x p).1 hmin
  obtain ⟨hpT, hpmin⟩ := hmin'
  set e := unitVec i
  -- pair facts in terms of p
  have key1 : vxor (vxor y e) (vxor x e) = p := by
    funext j; simp [p]; cases y j <;> cases x j <;> cases e j <;> rfl
  have key2 : vxor y (vxor x e) = vxor p e := by
    funext j; simp [p]
  have twx : ∀ c, vxor c (vxor x e) = vxor (vxor c e) x := by
    intro c; funext j; simp; cases c j <;> cases x j <;> cases e j <;> rfl
  have hyeS : vxor y e ∈ S ↔ vxor (vxor p e) x ∈ S := by
    have : vxor (vxor p e) x = vxor y e := by
      funext j; simp [p]; cases y j <;> cases x j <;> cases e j <;> rfl
    rw [this]
  -- exclusivity is immediate; reduce to one implication each way
  suffices H : (vxor y e ∈ S → IsMinimalPoint (twist S (vxor x e)) p) ∧
      (vxor y e ∉ S → IsMinimalPoint (twist S (vxor x e)) (vxor p e)) by
    by_cases hA : vxor y e ∈ S
    · exact Or.inl ⟨⟨hA, hi, hA, by rw [key1]; exact H.1 hA⟩, fun h => h.1 hA⟩
    · exact Or.inr ⟨⟨hA, hi, hy, by rw [key2]; exact H.2 hA⟩, fun h => hA h.1⟩
  have he_apply : ∀ j, e j = decide (j = i) := fun j => rfl
  by_cases hpi : p i = true
  · -- p_i = 1: y △ eᵢ ∉ S
    have hnot : vxor y e ∉ S := by
      intro hA
      have := hpmin (vxor p e) (hyeS.1 hA) (by
        intro j hj; by_cases hji : j = i
        · subst hji; exact hpi
        · simpa [he_apply, hji] using hj)
      have h2 := congrFun this i
      simp [he_apply] at h2
    refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
    rw [rs_isMinimalPoint_twist]
    refine ⟨by rw [twx]; simpa using hpT, fun c hc hcle => ?_⟩
    rw [twx] at hc
    have := hpmin (vxor c e) hc (by
      intro j hj; by_cases hji : j = i
      · subst hji; exact hpi
      · have := hcle j; simp [he_apply, hji] at hj this ⊢; exact this hj)
    rw [← this]; simp
  · -- p_i = 0
    have hpi0 : p i = false := by simpa using hpi
    have he_notT : vxor e x ∉ S := by
      rw [rs_vxor_comm]; exact hi
    -- Remark 4.7
    have claim : ∀ z, vxor z x ∈ S → (∀ j, z j = true → (vxor p e) j = true) → z i = true →
        z = vxor p e := by
      intro z hz hzle hzi
      obtain ⟨z', hz'min, hz'le⟩ := rs_exists_minimalPoint_le (twist S x) z
        ((rs_mem_twist S x z).2 hz)
      by_cases hz'i : z' i = true
      · exfalso
        have hne : z' ≠ p := by intro h; rw [h] at hz'i; simp [hpi0] at hz'i
        have hdis := hS x z' p hz'min hmin hne
        have hz'e : z' = e := by
          funext j; by_cases hji : j = i
          · subst hji; simp [he_apply, hz'i]
          · have h1 := hdis j
            have h2 := hzle j; have h3 := hz'le j
            simp [he_apply, hji] at h2 ⊢
            cases hz' : z' j
            · rfl
            · exact absurd ⟨hz', h2 (h3 hz')⟩ h1
        have := ((rs_isMinimalPoint_twist S x z').1 hz'min).1
        rw [hz'e] at this; exact he_notT this
      · have hz'p : z' = p := by
          have hz'm := ((rs_isMinimalPoint_twist S x z').1 hz'min).1
          exact hpmin z' hz'm (by
            intro j hj; by_cases hji : j = i
            · subst hji; exact absurd hj hz'i
            · have := hzle j (hz'le j hj); simpa [he_apply, hji] using this)
        funext j; by_cases hji : j = i
        · subst hji; simp [he_apply, hzi, hpi0]
        · have h1 := hzle j; have h2 := hz'le j
          rw [hz'p] at h2
          simp [he_apply, hji] at h1 ⊢
          cases hzj : z j
          · cases hpj : p j
            · rfl
            · rw [h2 hpj] at hzj; exact absurd hzj (by simp)
          · exact (h1 hzj).symm
    constructor
    · intro hA
      rw [rs_isMinimalPoint_twist]
      refine ⟨by rw [twx]; exact hyeS.1 hA, fun c hc hcle => ?_⟩
      rw [twx] at hc
      have hci : c i = false := by
        cases h : c i
        · rfl
        · rw [hcle i h] at hpi0; exact absurd hpi0 (by simp)
      have := claim (vxor c e) hc (by
        intro j hj; by_cases hji : j = i
        · subst hji; simp [he_apply, hpi0]
        · simp [he_apply, hji] at hj ⊢; exact hcle j hj) (by simp [he_apply, hci])
      have := congrArg (fun w => vxor w e) this
      simpa using this
    · intro hA
      rw [rs_isMinimalPoint_twist]
      refine ⟨by rw [twx]; simpa using hpT, fun c hc hcle => ?_⟩
      rw [twx] at hc
      by_cases hci : c i = true
      · have := hpmin (vxor c e) hc (by
          intro j hj; by_cases hji : j = i
          · subst hji; simp [he_apply, hci] at hj
          · have := hcle j; simp [he_apply, hji] at hj this ⊢; exact this hj)
        rw [← this]; simp
      · exfalso
        have hci0 : c i = false := by simpa using hci
        have := claim (vxor c e) hc (by
          intro j hj; by_cases hji : j = i
          · subst hji; simp [he_apply, hpi0]
          · simp [he_apply, hji] at hj ⊢; have := hcle j hj; simpa [he_apply, hji] using this)
          (by simp [he_apply, hci0])
        have hcp : c = p := by
          have := congrArg (fun w => vxor w e) this
          simpa using this
        rw [hcp] at hc
        exact hA (hyeS.2 hc)
