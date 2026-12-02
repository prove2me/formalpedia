-- Prove2me | solution 1 for LefebvreVariations.cap_set_dim_four_le_twenty
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T09:01:38.294156+00:00
-- url     : https://prove2.me/submissions/e24482fd-c28c-43f2-9c27-1e80ef68c92d

import Mathlib

open Finset

section CapHelpers

private lemma zmod3_three_mul (x : ZMod 3) : x + x + x = 0 := by
  have h : ∀ y : ZMod 3, y + y + y = 0 := by decide
  exact h x

private lemma zmod3_sq_eq_one {x : ZMod 3} (hx : x ≠ 0) : x * x = 1 := by
  have h : ∀ y : ZMod 3, y ≠ 0 → y * y = 1 := by decide
  exact h x hx

private abbrev IsCap {n : ℕ} (S : Finset (Fin n → ZMod 3)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y + z = 0 → x = y

private lemma isCap_subset {n : ℕ} {S T : Finset (Fin n → ZMod 3)} (hST : S ⊆ T)
    (hT : IsCap T) : IsCap S :=
  fun x hx y hy z hz h => hT x (hST hx) y (hST hy) z (hST hz) h

private lemma isCap_image_affine {n : ℕ} (S : Finset (Fin n → ZMod 3))
    (L : (Fin n → ZMod 3) ≃+ (Fin n → ZMod 3)) (b : Fin n → ZMod 3)
    (hS : IsCap S) : IsCap (S.image (fun x => L x + b)) := by
  intro x' hx' y' hy' z' hz' hsum
  rcases mem_image.mp hx' with ⟨x, hx, rfl⟩
  rcases mem_image.mp hy' with ⟨y, hy, rfl⟩
  rcases mem_image.mp hz' with ⟨z, hz, rfl⟩
  have hsum' : L (x + y + z) = 0 := by
    have hb3 : b + b + b = 0 := funext fun i => zmod3_three_mul (b i)
    have heq : (L x + b) + (L y + b) + (L z + b) = L (x + y + z) + (b + b + b) := by
      simp only [map_add]; abel
    rw [heq, hb3, add_zero] at hsum
    exact hsum
  have hxyz : x + y + z = 0 := L.injective (hsum'.trans (map_zero L).symm)
  rw [hS x hx y hy z hz hxyz]

private lemma card_image_affine {n : ℕ} (S : Finset (Fin n → ZMod 3))
    (L : (Fin n → ZMod 3) ≃+ (Fin n → ZMod 3)) (b : Fin n → ZMod 3) :
    (S.image (fun x => L x + b)).card = S.card :=
  card_image_of_injective S fun _ _ h => L.injective (add_right_cancel h)

private lemma card_image_add_const {n : ℕ} (S : Finset (Fin n → ZMod 3))
    (b : Fin n → ZMod 3) :
    (S.image (fun x => x + b)).card = S.card :=
  card_image_of_injective S (add_left_injective b)

private lemma card_image_addEquiv {n : ℕ} (S : Finset (Fin n → ZMod 3))
    (L : (Fin n → ZMod 3) ≃+ (Fin n → ZMod 3)) :
    (S.image (fun x => L x)).card = S.card :=
  card_image_of_injective S L.injective

private lemma isCap_image_addEquiv {n : ℕ} (S : Finset (Fin n → ZMod 3))
    (L : (Fin n → ZMod 3) ≃+ (Fin n → ZMod 3)) (hS : IsCap S) :
    IsCap (S.image (fun x => L x)) := by
  have h := isCap_image_affine S L 0 hS
  simpa using h

private noncomputable def coordEquiv {n : ℕ} (ℓ : Fin (n + 1) → ZMod 3) (hℓ : ℓ ≠ 0) :
    { L : (Fin (n + 1) → ZMod 3) ≃+ (Fin (n + 1) → ZMod 3) //
      ∀ x, (L x) (Fin.last n) = ∑ i, ℓ i * x i } := by
  classical
  have hex : ∃ k : Fin (n + 1), ℓ k ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (funext h)
  let k := Classical.choose hex
  have hk : ℓ k ≠ 0 := Classical.choose_spec hex
  let sw := Equiv.swap k (Fin.last n)
  let ℓ' : Fin (n + 1) → ZMod 3 := fun i => ℓ (sw i)
  have hℓ' : ℓ' (Fin.last n) ≠ 0 := by
    dsimp [ℓ', sw]; rwa [Equiv.swap_apply_right]
  have hsq : ℓ' (Fin.last n) * ℓ' (Fin.last n) = 1 := zmod3_sq_eq_one hℓ'
  let Pswap : (Fin (n + 1) → ZMod 3) ≃+ (Fin (n + 1) → ZMod 3) :=
    { toFun := fun x i => x (sw i)
      invFun := fun y i => y (sw i)
      left_inv := fun x => funext fun i => by simp [sw]
      right_inv := fun y => funext fun i => by simp [sw]
      map_add' := fun x y => by ext i; rfl }
  let fwd : (Fin (n + 1) → ZMod 3) → (Fin (n + 1) → ZMod 3) := fun x i =>
    if i = Fin.last n then ∑ j, ℓ' j * x j else x i
  let bwd : (Fin (n + 1) → ZMod 3) → (Fin (n + 1) → ZMod 3) := fun y i =>
    if i = Fin.last n then
      ℓ' (Fin.last n) * (y (Fin.last n) - ∑ j : Fin n, ℓ' j.castSucc * y j.castSucc)
    else y i
  let Ψ : (Fin (n + 1) → ZMod 3) ≃+ (Fin (n + 1) → ZMod 3) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => by
        ext i
        dsimp [fwd, bwd]
        by_cases hi : i = Fin.last n
        · subst hi
          rw [if_pos rfl, if_pos rfl]
          have hsum_cast : (∑ j : Fin n, ℓ' j.castSucc * if j.castSucc = Fin.last n then
              ∑ m, ℓ' m * x m else x j.castSucc) =
              ∑ j : Fin n, ℓ' j.castSucc * x j.castSucc := by
            refine sum_congr rfl fun j _ => ?_
            rw [if_neg (Fin.castSucc_lt_last j).ne]
          rw [hsum_cast, Fin.sum_univ_castSucc]
          calc ℓ' (Fin.last n) * (∑ i : Fin n, ℓ' i.castSucc * x i.castSucc +
                  ℓ' (Fin.last n) * x (Fin.last n) - ∑ j : Fin n, ℓ' j.castSucc * x j.castSucc)
              = (ℓ' (Fin.last n) * ℓ' (Fin.last n)) * x (Fin.last n) := by ring
            _ = x (Fin.last n) := by rw [hsq, one_mul]
        · rw [if_neg hi, if_neg hi]
      right_inv := fun y => by
        ext i
        dsimp [fwd, bwd]
        by_cases hi : i = Fin.last n
        · subst hi
          rw [if_pos rfl, Fin.sum_univ_castSucc]
          have h1 : (∑ j : Fin n, ℓ' j.castSucc * if j.castSucc = Fin.last n then
              ℓ' (Fin.last n) * (y (Fin.last n) - ∑ m : Fin n, ℓ' m.castSucc * y m.castSucc)
              else y j.castSucc) = ∑ j : Fin n, ℓ' j.castSucc * y j.castSucc := by
            refine sum_congr rfl fun j _ => ?_
            rw [if_neg (Fin.castSucc_lt_last j).ne]
          rw [h1, if_pos rfl]
          calc ∑ j : Fin n, ℓ' j.castSucc * y j.castSucc +
                  ℓ' (Fin.last n) * (ℓ' (Fin.last n) *
                    (y (Fin.last n) - ∑ m : Fin n, ℓ' m.castSucc * y m.castSucc))
              = ∑ j : Fin n, ℓ' j.castSucc * y j.castSucc +
                  (ℓ' (Fin.last n) * ℓ' (Fin.last n)) *
                    (y (Fin.last n) - ∑ m : Fin n, ℓ' m.castSucc * y m.castSucc) := by ring
            _ = y (Fin.last n) := by rw [hsq]; ring
        · rw [if_neg hi, if_neg hi]
      map_add' := fun x y => by
        ext i
        dsimp [fwd]
        by_cases hi : i = Fin.last n
        · rw [if_pos hi, if_pos hi, if_pos hi, ← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          simp only [mul_add]
        · rw [if_neg hi, if_neg hi, if_neg hi] }
  refine ⟨Pswap.trans Ψ, fun x => ?_⟩
  change fwd (fun i => x (sw i)) (Fin.last n) = ∑ i, ℓ i * x i
  dsimp [fwd]
  rw [if_pos rfl]
  refine Equiv.sum_comp sw (fun i => ℓ i * x i)

private lemma cap_2d_le_four (S : Finset (Fin 2 → ZMod 3)) (hS : IsCap S) : S.card ≤ 4 := by
  by_contra hlt
  have h5 : 5 ≤ S.card := by omega
  obtain ⟨s, hs, hs5⟩ := exists_subset_card_eq h5
  have hsCap : IsCap s := isCap_subset hs hS
  obtain ⟨a₀, ha₀⟩ := card_pos.mp (by omega : 0 < s.card)
  let s₀ := s.image (fun x => x + (-a₀))
  have hs₀Cap : IsCap s₀ := isCap_image_affine s (AddEquiv.refl _) (-a₀) hsCap
  have hs₀Card : s₀.card = 5 := by rw [card_image_add_const, hs5]
  have h0_mem : (0 : Fin 2 → ZMod 3) ∈ s₀ := mem_image.mpr ⟨a₀, ha₀, add_neg_cancel a₀⟩
  have hne_pair : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → ¬(v ∈ s₀ ∧ -v ∈ s₀) := by
    intro v hv0 ⟨hv, hnv⟩
    exact hv0 (hs₀Cap 0 h0_mem v hv (-v) hnv (by simp)).symm
  let L1 : Finset (Fin 2 → ZMod 3) := {![1, 0], ![2, 0]}
  let L2 : Finset (Fin 2 → ZMod 3) := {![0, 1], ![0, 2]}
  let L3 : Finset (Fin 2 → ZMod 3) := {![1, 1], ![2, 2]}
  let L4 : Finset (Fin 2 → ZMod 3) := {![1, 2], ![2, 1]}
  have hz3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  have hx_cases : ∀ x : Fin 2 → ZMod 3, x ≠ 0 → x ∈ L1 ∨ x ∈ L2 ∨ x ∈ L3 ∨ x ∈ L4 := by
    intro x hx0
    have hxvec : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
    rcases hz3 (x 0) with h0 | h0 | h0 <;> rcases hz3 (x 1) with h1 | h1 | h1 <;>
      rw [← hxvec, h0, h1] at hx0 ⊢
    · exact absurd (by decide : (![0, 0] : Fin 2 → ZMod 3) = 0) hx0
    · simp [L2]
    · simp [L2]
    · simp [L1]
    · simp [L3]
    · simp [L4]
    · simp [L1]
    · simp [L4]
    · simp [L3]
  have hc1 : (s₀ ∩ L1).card ≤ 1 := by
    by_contra hgt
    have hL1c : L1.card = 2 := card_pair (by decide)
    have heq : s₀ ∩ L1 = L1 := eq_of_subset_of_card_le inter_subset_right (by omega)
    have ha : ![1, 0] ∈ s₀ := (mem_inter.mp (heq ▸ (by simp [L1] : ![1, 0] ∈ L1))).1
    have hb : ![2, 0] ∈ s₀ := (mem_inter.mp (heq ▸ (by simp [L1] : ![2, 0] ∈ L1))).1
    exact hne_pair ![1, 0] (by decide) ⟨ha, by convert hb using 1; decide⟩
  have hc2 : (s₀ ∩ L2).card ≤ 1 := by
    by_contra hgt
    have hL2c : L2.card = 2 := card_pair (by decide)
    have heq : s₀ ∩ L2 = L2 := eq_of_subset_of_card_le inter_subset_right (by omega)
    have ha : ![0, 1] ∈ s₀ := (mem_inter.mp (heq ▸ (by simp [L2] : ![0, 1] ∈ L2))).1
    have hb : ![0, 2] ∈ s₀ := (mem_inter.mp (heq ▸ (by simp [L2] : ![0, 2] ∈ L2))).1
    exact hne_pair ![0, 1] (by decide) ⟨ha, by convert hb using 1; decide⟩
  have hc3 : (s₀ ∩ L3).card ≤ 1 := by
    by_contra hgt
    have hL3c : L3.card = 2 := card_pair (by decide)
    have heq : s₀ ∩ L3 = L3 := eq_of_subset_of_card_le inter_subset_right (by omega)
    have ha : ![1, 1] ∈ s₀ := (mem_inter.mp (heq ▸ (by simp [L3] : ![1, 1] ∈ L3))).1
    have hb : ![2, 2] ∈ s₀ := (mem_inter.mp (heq ▸ (by simp [L3] : ![2, 2] ∈ L3))).1
    exact hne_pair ![1, 1] (by decide) ⟨ha, by convert hb using 1; decide⟩
  have hc4 : (s₀ ∩ L4).card ≤ 1 := by
    by_contra hgt
    have hL4c : L4.card = 2 := card_pair (by decide)
    have heq : s₀ ∩ L4 = L4 := eq_of_subset_of_card_le inter_subset_right (by omega)
    have ha : ![1, 2] ∈ s₀ := (mem_inter.mp (heq ▸ (by simp [L4] : ![1, 2] ∈ L4))).1
    have hb : ![2, 1] ∈ s₀ := (mem_inter.mp (heq ▸ (by simp [L4] : ![2, 1] ∈ L4))).1
    exact hne_pair ![1, 2] (by decide) ⟨ha, by convert hb using 1; decide⟩
  have hsum4 : (s₀.erase 0).card ≤
      (s₀ ∩ L1).card + (s₀ ∩ L2).card + (s₀ ∩ L3).card + (s₀ ∩ L4).card := by
    have hsub : s₀.erase 0 ⊆ (s₀ ∩ L1) ∪ (s₀ ∩ L2) ∪ (s₀ ∩ L3) ∪ (s₀ ∩ L4) := by
      intro x hx
      have hxs : x ∈ s₀ := (mem_erase.mp hx).2
      rcases hx_cases x (mem_erase.mp hx).1 with h | h | h | h <;>
        simp only [mem_union, mem_inter] <;> tauto
    calc (s₀.erase 0).card
        ≤ ((s₀ ∩ L1) ∪ (s₀ ∩ L2) ∪ (s₀ ∩ L3) ∪ (s₀ ∩ L4)).card := card_le_card hsub
      _ ≤ ((s₀ ∩ L1) ∪ (s₀ ∩ L2) ∪ (s₀ ∩ L3)).card + (s₀ ∩ L4).card := card_union_le _ _
      _ ≤ ((s₀ ∩ L1) ∪ (s₀ ∩ L2)).card + (s₀ ∩ L3).card + (s₀ ∩ L4).card := by
          gcongr; exact card_union_le _ _
      _ ≤ (s₀ ∩ L1).card + (s₀ ∩ L2).card + (s₀ ∩ L3).card + (s₀ ∩ L4).card := by
          gcongr; exact card_union_le _ _
  have heq4 : (s₀.erase 0).card = 4 := by rw [card_erase_of_mem h0_mem, hs₀Card]
  obtain ⟨x1, hx1⟩ := card_pos.mp (by omega : 0 < (s₀ ∩ L1).card)
  obtain ⟨x2, hx2⟩ := card_pos.mp (by omega : 0 < (s₀ ∩ L2).card)
  obtain ⟨x3, hx3⟩ := card_pos.mp (by omega : 0 < (s₀ ∩ L3).card)
  obtain ⟨x4, hx4⟩ := card_pos.mp (by omega : 0 < (s₀ ∩ L4).card)
  rcases mem_inter.mp hx1 with ⟨hx1s, hx1L⟩
  rcases mem_inter.mp hx2 with ⟨hx2s, hx2L⟩
  rcases mem_inter.mp hx3 with ⟨hx3s, hx3L⟩
  rcases mem_inter.mp hx4 with ⟨hx4s, hx4L⟩
  have hno3 : ∀ a b c : Fin 2 → ZMod 3, a ∈ s₀ → b ∈ s₀ → c ∈ s₀ →
      a + b + c = 0 → a ≠ b → False := fun a b c ha hb hc hs hne =>
    hne (hs₀Cap a ha b hb c hc hs)
  simp only [L1, L2, L3, L4, mem_insert, mem_singleton] at hx1L hx2L hx3L hx4L
  rcases hx1L with rfl | rfl <;> rcases hx2L with rfl | rfl <;>
    rcases hx3L with rfl | rfl <;> rcases hx4L with rfl | rfl
  · exact hno3 ![1, 0] ![1, 1] ![1, 2] hx1s hx3s hx4s (by decide) (by decide)
  · exact hno3 ![0, 1] ![1, 1] ![2, 1] hx2s hx3s hx4s (by decide) (by decide)
  · exact hno3 ![1, 0] ![0, 1] ![2, 2] hx1s hx2s hx3s (by decide) (by decide)
  · exact hno3 ![1, 0] ![0, 1] ![2, 2] hx1s hx2s hx3s (by decide) (by decide)
  · exact hno3 ![1, 0] ![1, 1] ![1, 2] hx1s hx3s hx4s (by decide) (by decide)
  · exact hno3 ![1, 0] ![0, 2] ![2, 1] hx1s hx2s hx4s (by decide) (by decide)
  · exact hno3 ![0, 2] ![2, 2] ![1, 2] hx2s hx3s hx4s (by decide) (by decide)
  · exact hno3 ![1, 0] ![0, 2] ![2, 1] hx1s hx2s hx4s (by decide) (by decide)
  · exact hno3 ![2, 0] ![0, 1] ![1, 2] hx1s hx2s hx4s (by decide) (by decide)
  · exact hno3 ![0, 1] ![1, 1] ![2, 1] hx2s hx3s hx4s (by decide) (by decide)
  · exact hno3 ![2, 0] ![0, 1] ![1, 2] hx1s hx2s hx4s (by decide) (by decide)
  · exact hno3 ![2, 0] ![2, 2] ![2, 1] hx1s hx3s hx4s (by decide) (by decide)
  · exact hno3 ![2, 0] ![0, 2] ![1, 1] hx1s hx2s hx3s (by decide) (by decide)
  · exact hno3 ![2, 0] ![0, 2] ![1, 1] hx1s hx2s hx3s (by decide) (by decide)
  · exact hno3 ![0, 2] ![2, 2] ![1, 2] hx2s hx3s hx4s (by decide) (by decide)
  · exact hno3 ![2, 0] ![2, 2] ![2, 1] hx1s hx3s hx4s (by decide) (by decide)

private def std2D : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0], ![0, 1], ![1, 1]}

private def shear2D_12 : (Fin 2 → ZMod 3) ≃+ (Fin 2 → ZMod 3) :=
  { toFun := fun x => ![-x 0, x 0 + x 1]
    invFun := fun y => ![-y 0, y 0 + y 1]
    left_inv := fun x => by ext i; fin_cases i <;> simp
    right_inv := fun y => by ext i; fin_cases i <;> simp
    map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring }

private def shear2D_21 : (Fin 2 → ZMod 3) ≃+ (Fin 2 → ZMod 3) :=
  { toFun := fun x => ![x 0 + x 1, -x 1]
    invFun := fun y => ![y 0 + y 1, -y 1]
    left_inv := fun x => by ext i; fin_cases i <;> simp
    right_inv := fun y => by ext i; fin_cases i <;> simp
    map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring }

private lemma shear2D_12_img :
    ({0, ![1, 0], ![0, 1], ![1, 2]} : Finset (Fin 2 → ZMod 3)).image
      (fun y => shear2D_12 y + ![1, 0]) = std2D := by
  simp only [image_insert, image_singleton, std2D]
  have p0 : shear2D_12 0 + ![1, 0] = ![1, 0] := by decide
  have p1 : shear2D_12 ![1, 0] + ![1, 0] = ![0, 1] := by decide
  have p2 : shear2D_12 ![0, 1] + ![1, 0] = ![1, 1] := by decide
  have p3 : shear2D_12 ![1, 2] + ![1, 0] = ![0, 0] := by decide
  rw [p0, p1, p2, p3]; ext z; simp only [mem_insert, mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [true_or, or_true])

private lemma shear2D_21_img :
    ({0, ![1, 0], ![0, 1], ![2, 1]} : Finset (Fin 2 → ZMod 3)).image
      (fun y => shear2D_21 y + ![0, 1]) = std2D := by
  simp only [image_insert, image_singleton, std2D]
  have p0 : shear2D_21 0 + ![0, 1] = ![0, 1] := by decide
  have p1 : shear2D_21 ![1, 0] + ![0, 1] = ![1, 1] := by decide
  have p2 : shear2D_21 ![0, 1] + ![0, 1] = ![1, 0] := by decide
  have p3 : shear2D_21 ![2, 1] + ![0, 1] = ![0, 0] := by decide
  rw [p0, p1, p2, p3]; ext z; simp only [mem_insert, mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp only [true_or, or_true])

private lemma cap_2d_four_equiv_std (S : Finset (Fin 2 → ZMod 3)) (hS : IsCap S)
    (hcard : S.card = 4) :
    ∃ (L : (Fin 2 → ZMod 3) ≃+ (Fin 2 → ZMod 3)) (b : Fin 2 → ZMod 3),
      S.image (fun x => L x + b) = std2D := by
  obtain ⟨a₀, ha₀⟩ := card_pos.mp (by omega : 0 < S.card)
  let S₀ := S.image (fun x => x + (-a₀))
  have hS₀ : IsCap S₀ := isCap_image_affine S (AddEquiv.refl _) (-a₀) hS
  have hS₀c : S₀.card = 4 := by rw [card_image_add_const, hcard]
  have h0m : (0 : Fin 2 → ZMod 3) ∈ S₀ := mem_image.mpr ⟨a₀, ha₀, add_neg_cancel a₀⟩
  have h1pos : 0 < (S₀.erase 0).card := by rw [card_erase_of_mem h0m, hS₀c]; omega
  obtain ⟨u, hu_er⟩ := card_pos.mp h1pos
  have hu0 : u ≠ 0 := (mem_erase.mp hu_er).1
  have hu : u ∈ S₀ := (mem_erase.mp hu_er).2
  have h2pos : 0 < ((S₀.erase 0).erase u).card := by
    rw [card_erase_of_mem hu_er, card_erase_of_mem h0m, hS₀c]; omega
  obtain ⟨v, hv_er⟩ := card_pos.mp h2pos
  have hvu : v ≠ u := (mem_erase.mp hv_er).1
  have hv0 : v ≠ 0 := (mem_erase.mp (mem_erase.mp hv_er).2).1
  have hv : v ∈ S₀ := (mem_erase.mp (mem_erase.mp hv_er).2).2
  have hvnu : v ≠ -u := by
    intro h
    exact hu0 (hS₀ 0 h0m u hu v hv (by rw [h]; simp)).symm
  have hdet : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    intro h
    have hz3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    have hcol : ∃ k : ZMod 3, v = k • u := by
      by_cases hu00 : u 0 = 0
      · have hu01 : u 1 ≠ 0 := fun h1 => hu0 (by ext i; fin_cases i <;> [exact hu00; exact h1])
        have hv00 : v 0 = 0 := by
          have hsq := zmod3_sq_eq_one hu01
          have h0 : u 1 * v 0 = 0 := by rw [hu00, zero_mul, zero_sub, neg_eq_zero] at h; exact h
          have := congrArg (u 1 * ·) h0
          simpa [← mul_assoc, hsq] using this
        refine ⟨v 1 * u 1, ?_⟩
        have hsq := zmod3_sq_eq_one hu01
        ext i; fin_cases i
        · simp [hu00, hv00]
        · simp [mul_assoc, hsq]
      · refine ⟨v 0 * u 0, ?_⟩
        have hsq := zmod3_sq_eq_one hu00
        have heq : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.mp h
        ext i; fin_cases i
        · simp [mul_assoc, hsq]
        · calc v 1 = (u 0 * u 0) * v 1 := by rw [hsq, one_mul]
            _ = u 0 * (u 0 * v 1) := by ring
            _ = u 0 * (u 1 * v 0) := by rw [heq]
            _ = (v 0 * u 0) * u 1 := by ring
    rcases hcol with ⟨k, hk⟩
    rcases hz3 k with rfl | rfl | rfl
    · exact hv0 (by simpa using hk)
    · exact hvu (by simpa using hk)
    · exact hvnu (by
        rw [hk]; ext i
        change (2 : ZMod 3) * u i = -u i
        exact (by decide : ∀ z : ZMod 3, 2 * z = -z) (u i))
  let d := u 0 * v 1 - u 1 * v 0
  have hd2 : d * d = 1 := zmod3_sq_eq_one hdet
  let L₁ : (Fin 2 → ZMod 3) ≃+ (Fin 2 → ZMod 3) :=
    { toFun := fun x => ![d * (v 1 * x 0 - v 0 * x 1), d * (-u 1 * x 0 + u 0 * x 1)]
      invFun := fun y => ![u 0 * y 0 + v 0 * y 1, u 1 * y 0 + v 1 * y 1]
      left_inv := fun x => by
        ext i; fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        · calc u 0 * (d * (v 1 * x 0 - v 0 * x 1)) + v 0 * (d * (-u 1 * x 0 + u 0 * x 1))
              = d * (u 0 * v 1 - u 1 * v 0) * x 0 := by ring
            _ = x 0 := by change (d * d) * x 0 = x 0; rw [hd2, one_mul]
        · calc u 1 * (d * (v 1 * x 0 - v 0 * x 1)) + v 1 * (d * (-u 1 * x 0 + u 0 * x 1))
              = d * (u 0 * v 1 - u 1 * v 0) * x 1 := by ring
            _ = x 1 := by change (d * d) * x 1 = x 1; rw [hd2, one_mul]
      right_inv := fun y => by
        ext i; fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        · calc d * (v 1 * (u 0 * y 0 + v 0 * y 1) - v 0 * (u 1 * y 0 + v 1 * y 1))
              = (d * d) * y 0 := by dsimp [d]; ring
            _ = y 0 := by rw [hd2, one_mul]
        · calc d * (-u 1 * (u 0 * y 0 + v 0 * y 1) + u 0 * (u 1 * y 0 + v 1 * y 1))
              = (d * d) * y 1 := by dsimp [d]; ring
            _ = y 1 := by rw [hd2, one_mul]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring }
  let S₁ := S₀.image (fun x => L₁ x)
  have hS₁ : IsCap S₁ := isCap_image_addEquiv S₀ L₁ hS₀
  have hS₁c : S₁.card = 4 := by rw [card_image_addEquiv, hS₀c]
  have h0_1 : (0 : Fin 2 → ZMod 3) ∈ S₁ := mem_image.mpr ⟨0, h0m, map_zero L₁⟩
  have hu_1 : ![1, 0] ∈ S₁ := mem_image.mpr ⟨u, hu, by
    ext i; fin_cases i
    · change d * (v 1 * u 0 - v 0 * u 1) = 1
      calc d * (v 1 * u 0 - v 0 * u 1) = d * d := by dsimp [d]; ring
        _ = 1 := hd2
    · change d * (-u 1 * u 0 + u 0 * u 1) = 0; ring⟩
  have hv_1 : ![0, 1] ∈ S₁ := mem_image.mpr ⟨v, hv, by
    ext i; fin_cases i
    · change d * (v 1 * v 0 - v 0 * v 1) = 0; ring
    · change d * (-u 1 * v 0 + u 0 * v 1) = 1
      calc d * (-u 1 * v 0 + u 0 * v 1) = d * d := by dsimp [d]; ring
        _ = 1 := hd2⟩
  have hw_ex : ∃ w ∈ S₁, w ≠ 0 ∧ w ≠ ![1, 0] ∧ w ≠ ![0, 1] := by
    let sub3 : Finset (Fin 2 → ZMod 3) := {0, ![1, 0], ![0, 1]}
    have hcard_lt : (S₁ \ sub3).card > 0 := by
      have hle : (S₁ ∩ sub3).card ≤ sub3.card := card_le_card inter_subset_right
      have hsub3 : sub3.card ≤ 3 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
      have : S₁.card = (S₁ \ sub3).card + (S₁ ∩ sub3).card := (card_sdiff_add_card_inter S₁ sub3).symm
      omega
    obtain ⟨w, hw⟩ := card_pos.mp hcard_lt
    rcases mem_sdiff.mp hw with ⟨hwS, hwnot⟩
    simp only [sub3, mem_insert, mem_singleton, not_or] at hwnot
    exact ⟨w, hwS, hwnot.1, hwnot.2.1, hwnot.2.2⟩
  obtain ⟨w, hwS, hw0, hw1, hw2⟩ := hw_ex
  have hw_cases : w = ![1, 1] ∨ w = ![1, 2] ∨ w = ![2, 1] := by
    have hz3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    have hw_vec : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
    rcases hz3 (w 0) with h0 | h0 | h0 <;> rcases hz3 (w 1) with h1 | h1 | h1
    · exact absurd (by rw [← hw_vec, h0, h1]; decide) hw0
    · exact absurd (by rw [← hw_vec, h0, h1]) hw2
    · exact absurd (hS₁ 0 h0_1 ![0, 1] hv_1 w hwS (by rw [← hw_vec, h0, h1]; decide)) (by decide)
    · exact absurd (by rw [← hw_vec, h0, h1]) hw1
    · exact Or.inl (by rw [← hw_vec, h0, h1])
    · exact Or.inr (Or.inl (by rw [← hw_vec, h0, h1]))
    · exact absurd (hS₁ 0 h0_1 ![1, 0] hu_1 w hwS (by rw [← hw_vec, h0, h1]; decide)) (by decide)
    · exact Or.inr (Or.inr (by rw [← hw_vec, h0, h1]))
    · exact absurd (hS₁ ![1, 0] hu_1 ![0, 1] hv_1 w hwS (by rw [← hw_vec, h0, h1]; decide)) (by decide)
  have hS₁_eq : ∀ z, w = z → S₁ = {0, ![1, 0], ![0, 1], z} := fun z hzw => by
    subst hzw
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    · have h3card : ({0, ![1, 0], ![0, 1]} : Finset (Fin 2 → ZMod 3)).card = 3 := by
        have hn1 : (![1, 0] : Fin 2 → ZMod 3) ∉ ({![0, 1]} : Finset (Fin 2 → ZMod 3)) := by
          simp only [mem_singleton]; decide
        have hn0 : (0 : Fin 2 → ZMod 3) ∉ ({![1, 0], ![0, 1]} : Finset (Fin 2 → ZMod 3)) := by
          simp only [mem_insert, mem_singleton, not_or]; exact ⟨by decide, by decide⟩
        rw [card_insert_of_notMem hn0, card_insert_of_notMem hn1, card_singleton]
      have hwnot3 : w ∉ ({0, ![1, 0], ![0, 1]} : Finset (Fin 2 → ZMod 3)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hw0, hw1, hw2⟩
      have hinsert : ({0, ![1, 0], ![0, 1], w} : Finset (Fin 2 → ZMod 3)).card = 4 := by
        have hperm : ({0, ![1, 0], ![0, 1], w} : Finset (Fin 2 → ZMod 3)) =
            insert w {0, ![1, 0], ![0, 1]} := by
          ext t; simp [mem_insert, mem_singleton]; tauto
        rw [hperm, card_insert_of_notMem hwnot3, h3card]
      omega
  rcases hw_cases with rfl | rfl | rfl
  · refine ⟨L₁, L₁ (-a₀), ?_⟩
    have himg : S.image (fun x => L₁ x + L₁ (-a₀)) = S₁ := by
      ext y; simp only [S₁, S₀, mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x + (-a₀), ⟨x, hx, rfl⟩, map_add L₁ x (-a₀)⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, (map_add L₁ x (-a₀)).symm⟩
    rw [himg, hS₁_eq _ rfl]
    have h0 : (0 : Fin 2 → ZMod 3) = ![0, 0] := by decide
    simp only [std2D, h0]
  · let L := L₁.trans shear2D_12
    let b := L (-a₀) + ![1, 0]
    refine ⟨L, b, ?_⟩
    have himg : S.image (fun x => L x + b) = S₁.image (fun y => shear2D_12 y + ![1, 0]) := by
      ext z; simp only [S₁, S₀, mem_image, L, b, AddEquiv.trans_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨L₁ (x + (-a₀)), ⟨x + (-a₀), ⟨x, hx, rfl⟩, rfl⟩, by
          rw [map_add L₁, map_add shear2D_12]; abel⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, by rw [map_add L₁, map_add shear2D_12]; abel⟩
    rw [himg, hS₁_eq _ rfl]
    exact shear2D_12_img
  · let L := L₁.trans shear2D_21
    let b := L (-a₀) + ![0, 1]
    refine ⟨L, b, ?_⟩
    have himg : S.image (fun x => L x + b) = S₁.image (fun y => shear2D_21 y + ![0, 1]) := by
      ext z; simp only [S₁, S₀, mem_image, L, b, AddEquiv.trans_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨L₁ (x + (-a₀)), ⟨x + (-a₀), ⟨x, hx, rfl⟩, rfl⟩, by
          rw [map_add L₁, map_add shear2D_21]; abel⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, by rw [map_add L₁, map_add shear2D_21]; abel⟩
    rw [himg, hS₁_eq _ rfl]
    exact shear2D_21_img

private lemma cap_hyperplane_slice_le {n M : ℕ} (S : Finset (Fin (n + 1) → ZMod 3)) (hS : IsCap S)
    (ℓ : Fin (n + 1) → ZMod 3) (hℓ : ℓ ≠ 0) (t : ZMod 3)
    (hbound : ∀ T : Finset (Fin n → ZMod 3), IsCap T → T.card ≤ M) :
    (S.filter (fun x => ∑ i, ℓ i * x i = t)).card ≤ M := by
  obtain ⟨L, hL⟩ := coordEquiv ℓ hℓ
  let S' := (S.filter (fun x => ∑ i, ℓ i * x i = t)).image (fun x => L x)
  have hS'cap : IsCap S' :=
    isCap_image_addEquiv _ L (isCap_subset (filter_subset _ _) hS)
  have hS'card : S'.card = (S.filter (fun x => ∑ i, ℓ i * x i = t)).card :=
    card_image_addEquiv _ L
  let b : Fin (n + 1) → ZMod 3 := fun i => if i = Fin.last n then -t else 0
  let S'' := S'.image (fun y => y + b)
  have hS''cap : IsCap S'' := isCap_image_affine S' (AddEquiv.refl _) b hS'cap
  have hS''card : S''.card = S'.card := card_image_add_const S' b
  have hlast0 : ∀ z ∈ S'', z (Fin.last n) = 0 := by
    intro z hz
    rcases mem_image.mp hz with ⟨y, hy, rfl⟩
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    have hx_eq : ∑ i, ℓ i * x i = t := (mem_filter.mp hx).2
    simp [b, hL x, hx_eq]
  let proj : (Fin (n + 1) → ZMod 3) → (Fin n → ZMod 3) := fun z i => z i.castSucc
  let T := S''.image proj
  have hTinj : Set.InjOn proj S'' := by
    intro y₁ hy₁ y₂ hy₂ heq
    ext i
    induction i using Fin.lastCases with
    | last => exact (hlast0 y₁ hy₁).trans (hlast0 y₂ hy₂).symm
    | cast j => exact congrFun heq j
  have hTcard : T.card = S''.card := card_image_of_injOn hTinj
  have hTcap : IsCap T := by
    intro a ha b' hb' c hc hsum
    rcases mem_image.mp ha with ⟨y₁, hy₁, rfl⟩
    rcases mem_image.mp hb' with ⟨y₂, hy₂, rfl⟩
    rcases mem_image.mp hc with ⟨y₃, hy₃, rfl⟩
    have hsum' : y₁ + y₂ + y₃ = 0 := by
      ext i
      induction i using Fin.lastCases with
      | last =>
        simp only [Pi.add_apply, Pi.zero_apply, hlast0 y₁ hy₁, hlast0 y₂ hy₂, hlast0 y₃ hy₃, add_zero]
      | cast j => exact congrFun hsum j
    exact congrArg proj (hS''cap y₁ hy₁ y₂ hy₂ y₃ hy₃ hsum')
  rw [← hS'card, ← hS''card, ← hTcard]
  exact hbound T hTcap

private def nonzeroVecs (n : ℕ) : Finset (Fin n → ZMod 3) :=
  (univ : Finset (Fin n → ZMod 3)).erase 0

private lemma nonzeroVecs_card (n : ℕ) : (nonzeroVecs n).card = 3 ^ n - 1 := by
  dsimp [nonzeroVecs]
  rw [card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma nonzeroVecs_ne_zero {n : ℕ} {ℓ : Fin n → ZMod 3} (hℓ : ℓ ∈ nonzeroVecs n) : ℓ ≠ 0 :=
  (mem_erase.mp hℓ).1

private lemma ortho_nonzero_card {n : ℕ} (v : Fin n → ZMod 3) (hv : v ≠ 0) :
    ((nonzeroVecs n).filter fun ℓ => ∑ i, ℓ i * v i = 0).card = 3 ^ (n - 1) - 1 := by
  have hex : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hsq : v i₀ * v i₀ = 1 := zmod3_sq_eq_one hi₀
  let S' := {j : Fin n // j ≠ i₀}
  let H : Finset (Fin n → ZMod 3) := univ.filter fun ℓ => ∑ i, ℓ i * v i = 0
  have hH0 : (0 : Fin n → ZMod 3) ∈ H := by simp [H]
  have heq_filter : (nonzeroVecs n).filter (fun ℓ => ∑ i, ℓ i * v i = 0) = H.erase 0 := by
    ext ℓ; simp only [H, nonzeroVecs, mem_filter, mem_erase, mem_univ, true_and]; tauto
  have hH_card : H.card = 3 ^ (n - 1) := by
    let phi : (S' → ZMod 3) → (Fin n → ZMod 3) := fun g i =>
      if h : i = i₀ then -(v i₀ * ∑ j : S', g j * v j.1) else g ⟨i, h⟩
    have hphi_mem : ∀ g : S' → ZMod 3, phi g ∈ H := fun g => by
      simp only [H, mem_filter, mem_univ, true_and]
      have hsplit := Finset.add_sum_erase (univ : Finset (Fin n)) (fun i => phi g i * v i) (mem_univ i₀)
      have hrest : ∑ i ∈ univ.erase i₀, phi g i * v i = ∑ j : S', g j * v j.1 := by
        refine sum_bij (fun i hi => ⟨i, (mem_erase.mp hi).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro ⟨j, hj⟩ _; exact ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, rfl⟩
        · intro i hi; simp [phi, (mem_erase.mp hi).1]
      have hi₀_term : phi g i₀ * v i₀ = -(∑ j : S', g j * v j.1) := by
        simp only [phi, dif_pos rfl]
        calc -(v i₀ * ∑ j : S', g j * v j.1) * v i₀
            = -((v i₀ * v i₀) * ∑ j : S', g j * v j.1) := by ring
          _ = -(∑ j : S', g j * v j.1) := by rw [hsq, one_mul]
      rw [← hsplit, hrest, hi₀_term, neg_add_cancel]
    have hcard_H : H.card = (univ : Finset (S' → ZMod 3)).card := by
      refine (card_bij (fun g _ => phi g) (fun g _ => hphi_mem g) ?_ ?_).symm
      · intro g₁ _ g₂ _ h
        ext ⟨j, hj⟩
        have hj' := congrFun h j
        simpa [phi, dif_neg hj] using hj'
      · intro ℓ hℓ
        refine ⟨fun j => ℓ j.1, mem_univ _, ?_⟩
        ext i
        by_cases hi : i = i₀
        · subst hi
          have hsum0 : ∑ k, ℓ k * v k = 0 := (mem_filter.mp hℓ).2
          have hsplit := Finset.add_sum_erase (univ : Finset (Fin n)) (fun k => ℓ k * v k) (mem_univ i)
          have hrest : ∑ k ∈ univ.erase i, ℓ k * v k = ∑ j : S', ℓ j.1 * v j.1 := by
            refine sum_bij (fun k hk => ⟨k, (mem_erase.mp hk).1⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro _ _ _ _ h; exact congrArg Subtype.val h
            · intro ⟨j, hj⟩ _; exact ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, rfl⟩
            · intro _ _; rfl
          rw [← hsplit, hrest] at hsum0
          have hmul : ℓ i * v i = -(∑ j : S', ℓ j.1 * v j.1) := eq_neg_of_add_eq_zero_left hsum0
          simp only [phi, dif_pos rfl]
          calc -(v i * ∑ j : S', ℓ j.1 * v j.1)
              = v i * (-(∑ j : S', ℓ j.1 * v j.1)) := by ring
            _ = v i * (ℓ i * v i) := by rw [hmul]
            _ = (v i * v i) * ℓ i := by ring
            _ = ℓ i := by rw [hsq, one_mul]
        · simp [phi, dif_neg hi]
    have hS'card : Fintype.card S' = n - 1 := by
      rw [Fintype.card_subtype]
      have hfil : (univ : Finset (Fin n)).filter (fun j => j ≠ i₀) = univ.erase i₀ := by
        ext j; simp [and_comm]
      rw [hfil, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
    rw [hcard_H, card_univ, Fintype.card_fun, ZMod.card, hS'card]
  rw [heq_filter, card_erase_of_mem hH0, hH_card]

private def dec3 (k : ℕ) : Fin 3 → ZMod 3 :=
  ![((k % 3 : ℕ) : ZMod 3), (((k / 3) % 3 : ℕ) : ZMod 3), (((k / 9) % 3 : ℕ) : ZMod 3)]

private def enc3 (v : Fin 3 → ZMod 3) : Fin 27 :=
  ⟨(v 0).val + 3 * (v 1).val + 9 * (v 2).val, by
    have h0 := (v 0).val_lt; have h1 := (v 1).val_lt; have h2 := (v 2).val_lt; omega⟩

private lemma dec3_enc3 (v : Fin 3 → ZMod 3) : dec3 (enc3 v).1 = v := by
  have hall : ∀ a b c : ZMod 3, dec3 (enc3 ![a, b, c]).1 = ![a, b, c] := by decide
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv]
  exact hall (v 0) (v 1) (v 2)

private lemma slice_second_moment {n : ℕ} (S : Finset (Fin n → ZMod 3))
    (D : Finset (Fin n → ZMod 3)) (c : ℕ)
    (hc : ∀ v : Fin n → ZMod 3, v ≠ 0 → (D.filter fun ℓ => ∑ i, ℓ i * v i = 0).card = c) :
    ∑ ℓ ∈ D, ∑ t : ZMod 3,
        (S.filter fun x => ∑ i, ℓ i * x i = t).card *
          ((S.filter fun x => ∑ i, ℓ i * x i = t).card - 1) =
      c * S.card * (S.card - 1) := by
  have hinner : ∀ ℓ ∈ D, ∑ t : ZMod 3,
      (S.filter fun x => ∑ i, ℓ i * x i = t).card *
        ((S.filter fun x => ∑ i, ℓ i * x i = t).card - 1) =
      ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ∑ i, ℓ i * (p.1 i - p.2 i) = 0).card := by
    intro ℓ _
    have hsub : ∀ t : ZMod 3,
        (S.filter fun x => ∑ i, ℓ i * x i = t).card *
          ((S.filter fun x => ∑ i, ℓ i * x i = t).card - 1) =
        (((S.filter fun x => ∑ i, ℓ i * x i = t) ×ˢ (S.filter fun x => ∑ i, ℓ i * x i = t)).filter
          fun p => p.1 ≠ p.2).card := by
      intro t
      let St := S.filter fun x => ∑ i, ℓ i * x i = t
      change St.card * (St.card - 1) = ((St ×ˢ St).filter fun p => p.1 ≠ p.2).card
      have hdiag : ((St ×ˢ St).filter fun p => p.1 = p.2).card = St.card := by
        refine card_bij (fun p _ => p.1) ?_ ?_ ?_
        · rintro ⟨a, b⟩ hp
          exact (mem_product.mp (mem_filter.mp hp).1).1
        · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
          have e1 := (mem_filter.mp h1).2
          have e2 := (mem_filter.mp h2).2
          exact Prod.ext heq (e1.symm.trans (heq.trans e2))
        · intro a ha
          exact ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
      have htot := card_filter_add_card_filter_not (s := St ×ˢ St) (fun p => p.1 = p.2)
      rw [card_product, hdiag] at htot
      simp only [← ne_eq] at htot
      have hle : St.card ≤ St.card * St.card := Nat.le_mul_self _
      have : St.card * (St.card - 1) + St.card = St.card * St.card := by
        cases hc0 : St.card with
        | zero => simp
        | succ m => rw [Nat.succ_sub_one, Nat.mul_succ]
      omega
    simp_rw [hsub]
    rw [← card_biUnion]
    · congr 1
      ext ⟨x, y⟩
      simp only [mem_biUnion, mem_univ, mem_filter, mem_product, true_and]
      constructor
      · rintro ⟨t, ⟨⟨hx, hxt⟩, ⟨hy, hyt⟩⟩, hne⟩
        refine ⟨⟨hx, hy⟩, hne, ?_⟩
        calc ∑ i, ℓ i * (x i - y i) = ∑ i, ℓ i * x i - ∑ i, ℓ i * y i := by
              rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => by ring
          _ = t - t := by rw [hxt, hyt]
          _ = 0 := sub_self t
      · rintro ⟨⟨hx, hy⟩, hne, hdiff⟩
        refine ⟨∑ i, ℓ i * x i, ⟨⟨hx, rfl⟩, ⟨hy, ?_⟩⟩, hne⟩
        have hd : ∑ i, ℓ i * x i - ∑ i, ℓ i * y i = 0 := by
          calc ∑ i, ℓ i * x i - ∑ i, ℓ i * y i = ∑ i, ℓ i * (x i - y i) := by
                rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => by ring
            _ = 0 := hdiff
        exact (sub_eq_zero.mp hd).symm
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [mem_filter, mem_product] at h1 h2
      exact hne (h1.1.1.2.symm.trans h2.1.1.2)
  rw [sum_congr rfl hinner]
  have hswap : ∑ ℓ ∈ D, ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ∑ i, ℓ i * (p.1 i - p.2 i) = 0).card =
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2),
        (D.filter fun ℓ => ∑ i, ℓ i * (p.1 i - p.2 i) = 0).card := by
    simp_rw [card_filter]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 ≠ p.2 <;> simp [hp]
  rw [hswap]
  have hconst : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2),
      (D.filter fun ℓ => ∑ i, ℓ i * (p.1 i - p.2 i) = 0).card = c := by
    intro ⟨x, y⟩ hp
    have hne : x ≠ y := (mem_filter.mp hp).2
    exact hc (x - y) (sub_ne_zero.mpr hne)
  rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
  have hpairs : ((S ×ˢ S).filter fun p => p.1 ≠ p.2).card = S.card * (S.card - 1) := by
    have hdiag : ((S ×ˢ S).filter fun p => p.1 = p.2).card = S.card := by
      refine card_bij (fun p _ => p.1) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp; exact (mem_product.mp (mem_filter.mp hp).1).1
      · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
        exact Prod.ext heq ((mem_filter.mp h1).2.symm.trans (heq.trans (mem_filter.mp h2).2))
      · intro a ha; exact ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
    have htot := card_filter_add_card_filter_not (s := S ×ˢ S) (fun p => p.1 = p.2)
    rw [card_product, hdiag] at htot
    simp only [← ne_eq] at htot
    have : S.card * (S.card - 1) + S.card = S.card * S.card := by
      cases hs : S.card with | zero => simp | succ m => rw [Nat.succ_sub_one, Nat.mul_succ]
    omega
  rw [hpairs]; ring

private lemma cap_3d_le_nine (S : Finset (Fin 3 → ZMod 3)) (hS : IsCap S) : S.card ≤ 9 := by
  by_contra hlt
  have h10 : 10 ≤ S.card := by omega
  obtain ⟨T, hTS, hT10⟩ := exists_subset_card_eq h10
  have hTCap : IsCap T := isCap_subset hTS hS
  have hmom := slice_second_moment T (nonzeroVecs 3) 8 fun v hv =>
    (ortho_nonzero_card v hv).trans (by norm_num)
  have hslice_le : ∀ ℓ ∈ nonzeroVecs 3, ∀ t : ZMod 3,
      (T.filter fun x => ∑ i, ℓ i * x i = t).card ≤ 4 := fun ℓ hℓ t =>
    cap_hyperplane_slice_le T hTCap ℓ (nonzeroVecs_ne_zero hℓ) t cap_2d_le_four
  have hℓ_bound : ∀ ℓ ∈ nonzeroVecs 3, ∑ t : ZMod 3,
      (T.filter fun x => ∑ i, ℓ i * x i = t).card *
        ((T.filter fun x => ∑ i, ℓ i * x i = t).card - 1) ≤ 26 := by
    intro ℓ hℓ
    set c0 := (T.filter fun x => ∑ i, ℓ i * x i = 0).card
    set c1 := (T.filter fun x => ∑ i, ℓ i * x i = 1).card
    set c2 := (T.filter fun x => ∑ i, ℓ i * x i = 2).card
    have hsum_c : c0 + c1 + c2 = 10 := by
      have hpart : T = (T.filter fun x => ∑ i, ℓ i * x i = 0) ∪
          (T.filter fun x => ∑ i, ℓ i * x i = 1) ∪
          (T.filter fun x => ∑ i, ℓ i * x i = 2) := by
        ext x; simp only [mem_union, mem_filter]
        constructor
        · intro hx
          rcases (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2) (∑ i, ℓ i * x i) with h | h | h
          · exact Or.inl (Or.inl ⟨hx, h⟩)
          · exact Or.inl (Or.inr ⟨hx, h⟩)
          · exact Or.inr ⟨hx, h⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      have hd01 : Disjoint (T.filter fun x => ∑ i, ℓ i * x i = 0)
          (T.filter fun x => ∑ i, ℓ i * x i = 1) := by
        rw [Finset.disjoint_left]; intro x h0 h1
        have := (mem_filter.mp h0).2.symm.trans (mem_filter.mp h1).2
        exact absurd this (by decide)
      have hd012 : Disjoint ((T.filter fun x => ∑ i, ℓ i * x i = 0) ∪
          (T.filter fun x => ∑ i, ℓ i * x i = 1)) (T.filter fun x => ∑ i, ℓ i * x i = 2) := by
        rw [Finset.disjoint_left]; intro x h01 h2
        rcases mem_union.mp h01 with h0 | h1
        · exact absurd ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h2).2) (by decide)
        · exact absurd ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2) (by decide)
      have hc := congrArg card hpart
      rw [card_union_of_disjoint hd012, card_union_of_disjoint hd01, hT10] at hc
      exact hc.symm
    have h0 : c0 ≤ 4 := hslice_le ℓ hℓ 0
    have h1 : c1 ≤ 4 := hslice_le ℓ hℓ 1
    have h2 : c2 ≤ 4 := hslice_le ℓ hℓ 2
    have hsum3 : (∑ t : ZMod 3, (T.filter fun x => ∑ i, ℓ i * x i = t).card *
        ((T.filter fun x => ∑ i, ℓ i * x i = t).card - 1)) =
        c0 * (c0 - 1) + c1 * (c1 - 1) + c2 * (c2 - 1) := by
      have : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
      rw [this, sum_insert (by decide), sum_insert (by decide), sum_singleton]
      dsimp [c0, c1, c2]; ring
    rw [hsum3]
    interval_cases c0 <;> interval_cases c1 <;> interval_cases c2 <;> omega
  have hsum_le : ∑ ℓ ∈ nonzeroVecs 3, ∑ t : ZMod 3,
      (T.filter fun x => ∑ i, ℓ i * x i = t).card *
        ((T.filter fun x => ∑ i, ℓ i * x i = t).card - 1) ≤ 26 * 26 := by
    calc _ ≤ ∑ _ℓ ∈ nonzeroVecs 3, 26 := sum_le_sum hℓ_bound
      _ = (nonzeroVecs 3).card * 26 := by rw [sum_const, smul_eq_mul]
      _ = 26 * 26 := by rw [nonzeroVecs_card 3]; norm_num
  rw [hmom, hT10] at hsum_le
  omega

private def Cstd : Finset (Fin 3 → ZMod 3) :=
  {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0],
   ![0, 1, 1], ![1, 0, 1], ![1, 2, 1], ![2, 1, 1], ![0, 0, 2]}

private lemma cap_3d_eq_Cstd (S3 : Finset (Fin 3 → ZMod 3)) (hS3cap : IsCap S3)
    (hS3card : S3.card = 9)
    (h002_S3 : ![0, 0, 2] ∈ S3)
    (h000_S3 : ![0, 0, 0] ∈ S3) (h100_S3 : ![1, 0, 0] ∈ S3)
    (h010_S3 : ![0, 1, 0] ∈ S3) (h110_S3 : ![1, 1, 0] ∈ S3)
    (hS3_z0_card : (S3.filter fun y => y 2 = 0).card = 4)
    (hS3_z2_card : (S3.filter fun y => y 2 = 2).card = 1) :
    S3 = Cstd := by
  have hS3_z1_card : (S3.filter fun y => y 2 = 1).card = 4 := by
    have hpart : S3 = (S3.filter fun y => y 2 = 0) ∪ (S3.filter fun y => y 2 = 1) ∪
        (S3.filter fun y => y 2 = 2) := by
      ext y; simp only [mem_union, mem_filter]
      constructor
      · intro hy
        rcases (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2) (y 2) with h | h | h
        · exact Or.inl (Or.inl ⟨hy, h⟩)
        · exact Or.inl (Or.inr ⟨hy, h⟩)
        · exact Or.inr ⟨hy, h⟩
      · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
    have hd01 : Disjoint (S3.filter fun y => y 2 = 0) (S3.filter fun y => y 2 = 1) := by
      rw [Finset.disjoint_left]; intro y h0 h1
      exact absurd ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h1).2) (by decide)
    have hd012 : Disjoint ((S3.filter fun y => y 2 = 0) ∪ (S3.filter fun y => y 2 = 1))
        (S3.filter fun y => y 2 = 2) := by
      rw [Finset.disjoint_left]; intro y h01 h2
      rcases mem_union.mp h01 with h0 | h1
      · exact absurd ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h2).2) (by decide)
      · exact absurd ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2) (by decide)
    have hc := congrArg card hpart
    rw [card_union_of_disjoint hd012, card_union_of_disjoint hd01,
      hS3card, hS3_z0_card, hS3_z2_card] at hc
    omega
  have h_not_001 : ![0, 0, 1] ∉ S3 := fun h => by
    exact absurd (hS3cap ![0, 0, 0] h000_S3 ![0, 0, 2] h002_S3 ![0, 0, 1] h (by decide)) (by decide)
  have h_not_201 : ![2, 0, 1] ∉ S3 := fun h => by
    exact absurd (hS3cap ![1, 0, 0] h100_S3 ![0, 0, 2] h002_S3 ![2, 0, 1] h (by decide)) (by decide)
  have h_not_021 : ![0, 2, 1] ∉ S3 := fun h => by
    exact absurd (hS3cap ![0, 1, 0] h010_S3 ![0, 0, 2] h002_S3 ![0, 2, 1] h (by decide)) (by decide)
  have h_not_221 : ![2, 2, 1] ∉ S3 := fun h => by
    exact absurd (hS3cap ![1, 1, 0] h110_S3 ![0, 0, 2] h002_S3 ![2, 2, 1] h (by decide)) (by decide)
  have h_sub5 : S3.filter (fun y => y 2 = 1) ⊆
      {![0, 1, 1], ![1, 0, 1], ![1, 1, 1], ![1, 2, 1], ![2, 1, 1]} := by
    intro y hy
    rcases mem_filter.mp hy with ⟨hyS3, hy2⟩
    have hz3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    have hyvec : ![y 0, y 1, 1] = y := by ext i; fin_cases i <;> simp [hy2]
    rcases hz3 (y 0) with h0 | h0 | h0 <;> rcases hz3 (y 1) with h1 | h1 | h1 <;>
      rw [← hyvec, h0, h1] at hyS3 ⊢
    · exact absurd hyS3 h_not_001
    · simp
    · exact absurd hyS3 h_not_021
    · simp
    · simp
    · simp
    · exact absurd hyS3 h_not_201
    · simp
    · exact absurd hyS3 h_not_221
  have h_not_111 : ![1, 1, 1] ∉ S3 := by
    intro h111
    let S1f := S3.filter fun y => y 2 = 1
    let pair1 : Finset (Fin 3 → ZMod 3) := {![0, 1, 1], ![2, 1, 1]}
    let pair2 : Finset (Fin 3 → ZMod 3) := {![1, 0, 1], ![1, 2, 1]}
    have hA : (S1f ∩ pair1).card ≤ 1 := by
      by_contra hgt
      have hp1c : pair1.card = 2 := card_pair (by decide)
      have heq : S1f ∩ pair1 = pair1 := eq_of_subset_of_card_le inter_subset_right (by omega)
      have ha : ![0, 1, 1] ∈ S3 :=
        (mem_filter.mp (mem_inter.mp (heq ▸ (by simp [pair1] : ![0, 1, 1] ∈ pair1))).1).1
      have hb : ![2, 1, 1] ∈ S3 :=
        (mem_filter.mp (mem_inter.mp (heq ▸ (by simp [pair1] : ![2, 1, 1] ∈ pair1))).1).1
      exact absurd (hS3cap ![0, 1, 1] ha ![2, 1, 1] hb ![1, 1, 1] h111 (by decide)) (by decide)
    have hB : (S1f ∩ pair2).card ≤ 1 := by
      by_contra hgt
      have hp2c : pair2.card = 2 := card_pair (by decide)
      have heq : S1f ∩ pair2 = pair2 := eq_of_subset_of_card_le inter_subset_right (by omega)
      have ha : ![1, 0, 1] ∈ S3 :=
        (mem_filter.mp (mem_inter.mp (heq ▸ (by simp [pair2] : ![1, 0, 1] ∈ pair2))).1).1
      have hb : ![1, 2, 1] ∈ S3 :=
        (mem_filter.mp (mem_inter.mp (heq ▸ (by simp [pair2] : ![1, 2, 1] ∈ pair2))).1).1
      exact absurd (hS3cap ![1, 0, 1] ha ![1, 2, 1] hb ![1, 1, 1] h111 (by decide)) (by decide)
    have hsub_u : S1f.card ≤ ((S1f ∩ pair1) ∪ (S1f ∩ pair2) ∪ {![1, 1, 1]}).card := by
      refine card_le_card fun y hy => ?_
      have hy5 := h_sub5 hy
      simp only [mem_insert, mem_singleton, mem_union, mem_inter, pair1, pair2] at hy5 ⊢
      rcases hy5 with rfl | rfl | rfl | rfl | rfl <;>
        simp only [hy, true_and, true_or, or_true]
    have hle3 : S1f.card ≤ (S1f ∩ pair1).card + (S1f ∩ pair2).card +
        ({![1, 1, 1]} : Finset (Fin 3 → ZMod 3)).card := by
      refine hsub_u.trans ((card_union_le _ _).trans ?_)
      exact Nat.add_le_add_right (card_union_le _ _) _
    have hc4 : S1f.card = 4 := hS3_z1_card
    simp only [card_singleton] at hle3
    omega
  have hS3_z1 : {![0, 1, 1], ![1, 0, 1], ![1, 2, 1], ![2, 1, 1]} ⊆ S3 := by
    have hsub4 : S3.filter (fun y => y 2 = 1) ⊆
        {![0, 1, 1], ![1, 0, 1], ![1, 2, 1], ![2, 1, 1]} := by
      intro y hy
      have hy5 := h_sub5 hy
      simp only [mem_insert, mem_singleton] at hy5 ⊢
      rcases hy5 with rfl | rfl | hy111 | rfl | rfl
      · simp only [true_or]
      · simp only [true_or, or_true]
      · exact absurd (hy111 ▸ (mem_filter.mp hy).1) h_not_111
      · simp only [true_or, or_true]
      · simp only [or_true]
    have heq4 := eq_of_subset_of_card_le hsub4 (by
      rw [hS3_z1_card]
      exact (card_insert_le _ _).trans
        (Nat.add_le_add_right ((card_insert_le _ _).trans
          (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1))
    intro y hy
    rw [← heq4] at hy
    exact (mem_filter.mp hy).1
  have hCstd_sub : Cstd ⊆ S3 := by
    intro y hy
    simp only [Cstd, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h000_S3
    · exact h100_S3
    · exact h010_S3
    · exact h110_S3
    · exact hS3_z1 (by simp)
    · exact hS3_z1 (by simp)
    · exact hS3_z1 (by simp)
    · exact hS3_z1 (by simp)
    · exact h002_S3
  have hCstd_ge9 : 9 ≤ Cstd.card := by
    have himg : Cstd.image (fun x => (enc3 x).1) = ({0, 1, 3, 4, 10, 12, 14, 16, 18} : Finset ℕ) := by
      simp only [Cstd, image_insert, image_singleton]
      have e0 : (enc3 ![0, 0, 0]).1 = 0 := by decide
      have e1 : (enc3 ![1, 0, 0]).1 = 1 := by decide
      have e3 : (enc3 ![0, 1, 0]).1 = 3 := by decide
      have e4 : (enc3 ![1, 1, 0]).1 = 4 := by decide
      have e12 : (enc3 ![0, 1, 1]).1 = 12 := by decide
      have e10 : (enc3 ![1, 0, 1]).1 = 10 := by decide
      have e16 : (enc3 ![1, 2, 1]).1 = 16 := by decide
      have e14 : (enc3 ![2, 1, 1]).1 = 14 := by decide
      have e18 : (enc3 ![0, 0, 2]).1 = 18 := by decide
      rw [e0, e1, e3, e4, e12, e10, e16, e14, e18]
      decide
    have hc9 : ({0, 1, 3, 4, 10, 12, 14, 16, 18} : Finset ℕ).card = 9 := by decide
    calc 9 = (Cstd.image (fun x => (enc3 x).1)).card := by rw [himg, hc9]
      _ ≤ Cstd.card := card_image_le
  exact (eq_of_subset_of_card_le hCstd_sub (by rw [hS3card]; exact hCstd_ge9)).symm

private lemma cap_3d_nine_equiv_std (S : Finset (Fin 3 → ZMod 3)) (hS : IsCap S)
    (hcard : S.card = 9) :
    ∃ (L : (Fin 3 → ZMod 3) ≃+ (Fin 3 → ZMod 3)) (b : Fin 3 → ZMod 3),
      S.image (fun x => L x + b) = Cstd := by
  have hmom := slice_second_moment S (nonzeroVecs 3) 8 fun v hv =>
    (ortho_nonzero_card v hv).trans (by norm_num)
  rw [hcard] at hmom
  have hslice_le : ∀ ℓ ∈ nonzeroVecs 3, ∀ t : ZMod 3,
      (S.filter fun x => ∑ i, ℓ i * x i = t).card ≤ 4 := fun ℓ hℓ t =>
    cap_hyperplane_slice_le S hS ℓ (nonzeroVecs_ne_zero hℓ) t cap_2d_le_four
  have hex_ell : ∃ ℓ ∈ nonzeroVecs 3, 20 < ∑ t : ZMod 3,
      (S.filter fun x => ∑ i, ℓ i * x i = t).card *
        ((S.filter fun x => ∑ i, ℓ i * x i = t).card - 1) := by
    by_contra h
    push Not at h
    have hle : ∑ ℓ ∈ nonzeroVecs 3, ∑ t : ZMod 3,
        (S.filter fun x => ∑ i, ℓ i * x i = t).card *
          ((S.filter fun x => ∑ i, ℓ i * x i = t).card - 1) ≤ 26 * 20 := by
      calc _ ≤ ∑ _ℓ ∈ nonzeroVecs 3, 20 := sum_le_sum h
        _ = (nonzeroVecs 3).card * 20 := by rw [sum_const, smul_eq_mul]
        _ = 26 * 20 := by rw [nonzeroVecs_card 3]; norm_num
    omega
  obtain ⟨ℓ, hℓ, hgt20⟩ := hex_ell
  have h441 : ∃ t0 t1 t2 : ZMod 3, t0 ≠ t1 ∧ t0 ≠ t2 ∧ t1 ≠ t2 ∧
      (S.filter fun x => ∑ i, ℓ i * x i = t0).card = 4 ∧
      (S.filter fun x => ∑ i, ℓ i * x i = t1).card = 4 ∧
      (S.filter fun x => ∑ i, ℓ i * x i = t2).card = 1 := by
    set c0 := (S.filter fun x => ∑ i, ℓ i * x i = 0).card
    set c1 := (S.filter fun x => ∑ i, ℓ i * x i = 1).card
    set c2 := (S.filter fun x => ∑ i, ℓ i * x i = 2).card
    have hsum_c : c0 + c1 + c2 = 9 := by
      have hpart : S = (S.filter fun x => ∑ i, ℓ i * x i = 0) ∪
          (S.filter fun x => ∑ i, ℓ i * x i = 1) ∪
          (S.filter fun x => ∑ i, ℓ i * x i = 2) := by
        ext x; simp only [mem_union, mem_filter]
        constructor
        · intro hx
          rcases (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2) (∑ i, ℓ i * x i) with h | h | h
          · exact Or.inl (Or.inl ⟨hx, h⟩)
          · exact Or.inl (Or.inr ⟨hx, h⟩)
          · exact Or.inr ⟨hx, h⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      have hd01 : Disjoint (S.filter fun x => ∑ i, ℓ i * x i = 0)
          (S.filter fun x => ∑ i, ℓ i * x i = 1) := by
        rw [Finset.disjoint_left]; intro x h0 h1
        exact absurd ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h1).2) (by decide)
      have hd012 : Disjoint ((S.filter fun x => ∑ i, ℓ i * x i = 0) ∪
          (S.filter fun x => ∑ i, ℓ i * x i = 1)) (S.filter fun x => ∑ i, ℓ i * x i = 2) := by
        rw [Finset.disjoint_left]; intro x h01 h2
        rcases mem_union.mp h01 with h0 | h1
        · exact absurd ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h2).2) (by decide)
        · exact absurd ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2) (by decide)
      have hc := congrArg card hpart
      rw [card_union_of_disjoint hd012, card_union_of_disjoint hd01, hcard] at hc
      exact hc.symm
    have h0 : c0 ≤ 4 := hslice_le ℓ hℓ 0
    have h1 : c1 ≤ 4 := hslice_le ℓ hℓ 1
    have h2 : c2 ≤ 4 := hslice_le ℓ hℓ 2
    have hsum3 : (∑ t : ZMod 3, (S.filter fun x => ∑ i, ℓ i * x i = t).card *
        ((S.filter fun x => ∑ i, ℓ i * x i = t).card - 1)) =
        c0 * (c0 - 1) + c1 * (c1 - 1) + c2 * (c2 - 1) := by
      have : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
      rw [this, sum_insert (by decide), sum_insert (by decide), sum_singleton]
      dsimp [c0, c1, c2]; ring
    rw [hsum3] at hgt20
    have hne01 : (0 : ZMod 3) ≠ 1 := by decide
    have hne02 : (0 : ZMod 3) ≠ 2 := by decide
    have hne12 : (1 : ZMod 3) ≠ 2 := by decide
    have hle20 : ∀ a b : ℕ, a ≤ 3 → b ≤ 3 → a + b = 5 →
        12 + a * (a - 1) + b * (b - 1) ≤ 20 := fun a b ha hb hs => by
      interval_cases a <;> interval_cases b <;> omega
    have hle20_all : ∀ a b c : ℕ, a ≤ 3 → b ≤ 3 → c ≤ 3 → a + b + c = 9 →
        a * (a - 1) + b * (b - 1) + c * (c - 1) ≤ 20 := fun a b c ha hb hc hs => by
      interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
    by_cases hc0eq : c0 = 4
    · by_cases hc1eq : c1 = 4
      · have hc2eq : c2 = 1 := by omega
        exact ⟨0, 1, 2, hne01, hne02, hne12, hc0eq, hc1eq, hc2eq⟩
      · by_cases hc2eq : c2 = 4
        · have hc1' : c1 = 1 := by omega
          exact ⟨0, 2, 1, hne02, hne01, hne12.symm, hc0eq, hc2eq, hc1'⟩
        · have q := hle20 c1 c2 (by omega) (by omega) (by omega)
          rw [hc0eq] at hgt20; omega
    · by_cases hc1eq : c1 = 4
      · by_cases hc2eq : c2 = 4
        · have hc0' : c0 = 1 := by omega
          exact ⟨1, 2, 0, hne12, hne01.symm, hne02.symm, hc1eq, hc2eq, hc0'⟩
        · have q := hle20 c0 c2 (by omega) (by omega) (by omega)
          rw [hc1eq] at hgt20; omega
      · by_cases hc2eq : c2 = 4
        · have q := hle20 c0 c1 (by omega) (by omega) (by omega)
          rw [hc2eq] at hgt20; omega
        · have q := hle20_all c0 c1 c2 (by omega) (by omega) (by omega) hsum_c
          omega
  obtain ⟨t0, t1, t2, h01, h02, h12, hc0, hc1, hc2⟩ := h441
  obtain ⟨L0, hL0⟩ := coordEquiv ℓ (nonzeroVecs_ne_zero hℓ)
  -- Affine scale+shift on coordinate 2 so t0 -> 0, t1 -> 1, t2 -> 2!
  have hdt : t1 - t0 ≠ 0 := sub_ne_zero.mpr h01.symm
  let c : ZMod 3 := (t1 - t0)
  have hc_sq : c * c = 1 := zmod3_sq_eq_one hdt
  have ht2_eq : t2 - t0 = 2 * c := by
    have hall : ∀ a b c' : ZMod 3, a ≠ b → a ≠ c' → b ≠ c' → c' - a = 2 * (b - a) := by decide
    exact hall t0 t1 t2 h01 h02 h12
  let Mz : (Fin 3 → ZMod 3) ≃+ (Fin 3 → ZMod 3) :=
    { toFun := fun y i => if i = 2 then c * y 2 else y i
      invFun := fun y i => if i = 2 then c * y 2 else y i
      left_inv := fun y => by
        ext i; fin_cases i <;> simp [← mul_assoc, hc_sq]
      right_inv := fun y => by
        ext i; fin_cases i <;> simp [← mul_assoc, hc_sq]
      map_add' := fun x y => by
        (ext i; fin_cases i <;> simp); ring }
  let L1 := L0.trans Mz
  let b1 : Fin 3 → ZMod 3 := ![0, 0, -(c * t0)]
  let S1 := S.image (fun x => L1 x + b1)
  have hS1cap : IsCap S1 := isCap_image_affine S L1 b1 hS
  have hS1card : S1.card = 9 := by rw [card_image_affine, hcard]
  have hz_eq : ∀ x, (L1 x + b1) 2 = c * (∑ i, ℓ i * x i - t0) := fun x => by
    have h0 : L0 x 2 = ∑ i, ℓ i * x i := hL0 x
    have hb1_2 : b1 2 = -(c * t0) := rfl
    change (if (2 : Fin 3) = 2 then c * L0 x 2 else L0 x 2) + b1 2 = _
    rw [if_pos rfl, h0, hb1_2]; ring
  have hslice_eq : ∀ t : ZMod 3,
      (S1.filter fun y => y 2 = c * (t - t0)).card =
        (S.filter fun x => ∑ i, ℓ i * x i = t).card := by
    intro t
    refine card_bij (fun y _ => L1.symm (y + (-b1))) ?_ ?_ ?_
    · intro y hy
      rcases mem_filter.mp hy with ⟨hyS1, hy2⟩
      rcases mem_image.mp hyS1 with ⟨x, hxS, rfl⟩
      have hx_eq : L1.symm ((L1 x + b1) + (-b1)) = x := by
        rw [add_neg_cancel_right, L1.symm_apply_apply]
      rw [hx_eq, mem_filter]
      refine ⟨hxS, ?_⟩
      rw [hz_eq x] at hy2
      have := congrArg (c * ·) hy2
      simpa [← mul_assoc, hc_sq] using this
    · intro y₁ _ y₂ _ heq
      have := congrArg L1 heq
      simpa using this
    · intro x hx
      rcases mem_filter.mp hx with ⟨hxS, hxt⟩
      refine ⟨L1 x + b1, mem_filter.mpr ⟨mem_image.mpr ⟨x, hxS, rfl⟩, ?_⟩, ?_⟩
      · rw [hz_eq x, hxt]
      · rw [add_neg_cancel_right, L1.symm_apply_apply]
  have h_s0 : (S1.filter fun y => y 2 = 0).card = 4 := by
    simpa [sub_self, mul_zero] using (hslice_eq t0).trans hc0
  have h_s1 : (S1.filter fun y => y 2 = 1).card = 4 := by
    have hc1_val : c * (t1 - t0) = 1 := hc_sq
    simpa [hc1_val] using (hslice_eq t1).trans hc1
  have h_s2 : (S1.filter fun y => y 2 = 2).card = 1 := by
    have hc2_val : c * (t2 - t0) = 2 := by
      rw [ht2_eq]; calc c * (2 * c) = 2 * (c * c) := by ring
        _ = 2 := by rw [hc_sq, mul_one]
    simpa [hc2_val] using (hslice_eq t2).trans hc2
  obtain ⟨p, hp⟩ := card_eq_one.mp h_s2
  have hp_mem : p ∈ S1.filter fun y => y 2 = 2 := hp ▸ mem_singleton_self p
  have hp2 : p 2 = 2 := (mem_filter.mp hp_mem).2
  let L_sh : (Fin 3 → ZMod 3) ≃+ (Fin 3 → ZMod 3) :=
    { toFun := fun y => ![y 0 + y 2 * p 0, y 1 + y 2 * p 1, y 2]
      invFun := fun y => ![y 0 - y 2 * p 0, y 1 - y 2 * p 1, y 2]
      left_inv := fun y => by ext i; fin_cases i <;> simp
      right_inv := fun y => by ext i; fin_cases i <;> simp
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring }
  let S2 := S1.image fun y => L_sh y
  have hS2cap : IsCap S2 := isCap_image_addEquiv S1 L_sh hS1cap
  have hS2card : S2.card = 9 := by rw [card_image_addEquiv, hS1card]
  have hp_sh : L_sh p = ![0, 0, 2] := by
    ext i; fin_cases i
    · change p 0 + p 2 * p 0 = 0
      rw [hp2]; calc p 0 + 2 * p 0 = p 0 + p 0 + p 0 := by ring
        _ = 0 := zmod3_three_mul (p 0)
    · change p 1 + p 2 * p 1 = 0
      rw [hp2]; calc p 1 + 2 * p 1 = p 1 + p 1 + p 1 := by ring
        _ = 0 := zmod3_three_mul (p 1)
    · exact hp2
  have h002_mem : ![0, 0, 2] ∈ S2 := mem_image.mpr ⟨p, (mem_filter.mp hp_mem).1, hp_sh⟩
  have hS2_0card : (S2.filter fun y => y 2 = 0).card = 4 := by
    rw [← h_s0]
    refine card_bij (fun y _ => L_sh.symm y) ?_ ?_ ?_
    · intro y hy
      rcases mem_filter.mp hy with ⟨hyS2, hy2⟩
      rcases mem_image.mp hyS2 with ⟨z, hzS1, rfl⟩
      rw [L_sh.symm_apply_apply, mem_filter]
      refine ⟨hzS1, ?_⟩
      simpa [L_sh] using hy2
    · intro y₁ _ y₂ _ h; exact L_sh.symm.injective h
    · intro z hz
      rcases mem_filter.mp hz with ⟨hzS1, hz2⟩
      refine ⟨L_sh z, mem_filter.mpr ⟨mem_image.mpr ⟨z, hzS1, rfl⟩, by simpa [L_sh] using hz2⟩,
        L_sh.symm_apply_apply z⟩
  let T0 : Finset (Fin 2 → ZMod 3) := (S2.filter fun y => y 2 = 0).image (fun y => ![y 0, y 1])
  have hT0inj : Set.InjOn (fun y : Fin 3 → ZMod 3 => ![y 0, y 1]) (S2.filter fun y => y 2 = 0) := by
    intro y₁ hy₁ y₂ hy₂ heq
    ext i; fin_cases i
    · exact congrFun heq 0
    · exact congrFun heq 1
    · exact (mem_filter.mp hy₁).2.trans (mem_filter.mp hy₂).2.symm
  have hT0card : T0.card = 4 := by rw [card_image_of_injOn hT0inj, hS2_0card]
  have hT0cap : IsCap T0 := by
    intro a ha b' hb' d hd hsum
    rcases mem_image.mp ha with ⟨y₁, hy₁, rfl⟩
    rcases mem_image.mp hb' with ⟨y₂, hy₂, rfl⟩
    rcases mem_image.mp hd with ⟨y₃, hy₃, rfl⟩
    have h12 := (mem_filter.mp hy₁).2
    have h22 := (mem_filter.mp hy₂).2
    have h32 := (mem_filter.mp hy₃).2
    have hy_sum : y₁ + y₂ + y₃ = 0 := by
      ext i; fin_cases i
      · exact congrFun hsum 0
      · exact congrFun hsum 1
      · simp [h12, h22, h32]
    have hy_eq := hS2cap y₁ (mem_filter.mp hy₁).1 y₂ (mem_filter.mp hy₂).1 y₃ (mem_filter.mp hy₃).1 hy_sum
    rw [hy_eq]
  obtain ⟨L2D, b2D, h2Deq⟩ := cap_2d_four_equiv_std T0 hT0cap hT0card
  let L_lift : (Fin 3 → ZMod 3) ≃+ (Fin 3 → ZMod 3) :=
    { toFun := fun x => ![L2D ![x 0, x 1] 0 + x 2 * b2D 0, L2D ![x 0, x 1] 1 + x 2 * b2D 1, x 2]
      invFun := fun y =>
        let z2 := L2D.symm ![y 0 - y 2 * b2D 0, y 1 - y 2 * b2D 1]
        ![z2 0, z2 1, y 2]
      left_inv := fun x => by
        have hvec : ![L2D ![x 0, x 1] 0 + x 2 * b2D 0 - x 2 * b2D 0,
            L2D ![x 0, x 1] 1 + x 2 * b2D 1 - x 2 * b2D 1] = L2D ![x 0, x 1] := by
          ext i; fin_cases i <;> simp
        ext i; fin_cases i
        · simp only [Matrix.cons_val_zero]
          change (L2D.symm ![L2D ![x 0, x 1] 0 + x 2 * b2D 0 - x 2 * b2D 0,
              L2D ![x 0, x 1] 1 + x 2 * b2D 1 - x 2 * b2D 1]) 0 = x 0
          rw [hvec, L2D.symm_apply_apply]; rfl
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          change (L2D.symm ![L2D ![x 0, x 1] 0 + x 2 * b2D 0 - x 2 * b2D 0,
              L2D ![x 0, x 1] 1 + x 2 * b2D 1 - x 2 * b2D 1]) 1 = x 1
          rw [hvec, L2D.symm_apply_apply]; rfl
        · rfl
      right_inv := fun y => by
        let z2 := L2D.symm ![y 0 - y 2 * b2D 0, y 1 - y 2 * b2D 1]
        have hz2 : ![z2 0, z2 1] = z2 := by ext i; fin_cases i <;> rfl
        ext i; fin_cases i
        · change L2D ![z2 0, z2 1] 0 + y 2 * b2D 0 = y 0
          rw [hz2, L2D.apply_symm_apply]; simp
        · change L2D ![z2 0, z2 1] 1 + y 2 * b2D 1 = y 1
          rw [hz2, L2D.apply_symm_apply]; simp
        · rfl
      map_add' := fun x y => by
        have hadd2 : ![x 0 + y 0, x 1 + y 1] = ![x 0, x 1] + ![y 0, y 1] := by
          ext i; fin_cases i <;> rfl
        ext i; fin_cases i
        · change L2D ![x 0 + y 0, x 1 + y 1] 0 + (x 2 + y 2) * b2D 0 =
            (L2D ![x 0, x 1] 0 + x 2 * b2D 0) + (L2D ![y 0, y 1] 0 + y 2 * b2D 0)
          rw [hadd2, map_add]; dsimp; ring
        · change L2D ![x 0 + y 0, x 1 + y 1] 1 + (x 2 + y 2) * b2D 1 =
            (L2D ![x 0, x 1] 1 + x 2 * b2D 1) + (L2D ![y 0, y 1] 1 + y 2 * b2D 1)
          rw [hadd2, map_add]; dsimp; ring
        · rfl }
  let b_lift : Fin 3 → ZMod 3 := ![b2D 0, b2D 1, 0]
  let S3 := S2.image (fun x => L_lift x + b_lift)
  have hS3cap : IsCap S3 := isCap_image_affine S2 L_lift b_lift hS2cap
  have hS3card : S3.card = 9 := by rw [card_image_affine, hS2card]
  have h002_S3 : ![0, 0, 2] ∈ S3 := mem_image.mpr ⟨![0, 0, 2], h002_mem, by
    have h02 : (![0, 0] : Fin 2 → ZMod 3) = 0 := by decide
    have hL00 : L2D ![0, 0] = ![0, 0] := by rw [h02, map_zero]
    ext i; fin_cases i
    · change L2D ![0, 0] 0 + 2 * b2D 0 + b2D 0 = 0
      rw [hL00]; calc (0 : ZMod 3) + 2 * b2D 0 + b2D 0 = b2D 0 + b2D 0 + b2D 0 := by ring
        _ = 0 := zmod3_three_mul _
    · change L2D ![0, 0] 1 + 2 * b2D 1 + b2D 1 = 0
      rw [hL00]; calc (0 : ZMod 3) + 2 * b2D 1 + b2D 1 = b2D 1 + b2D 1 + b2D 1 := by ring
        _ = 0 := zmod3_three_mul _
    · rfl⟩
  have hS3_z0 : {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0]} ⊆ S3 := by
    intro q hq
    let q2 : Fin 2 → ZMod 3 := ![q 0, q 1]
    have hq2 : q2 ∈ std2D := by
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp [q2, std2D]
    have hq_z : q 2 = 0 := by
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> rfl
    rw [← h2Deq] at hq2
    rcases mem_image.mp hq2 with ⟨u2, hu2T, hu2eq⟩
    rcases mem_image.mp hu2T with ⟨y, hyF, hy_eq⟩
    rcases mem_filter.mp hyF with ⟨hyS2, hy2⟩
    refine mem_image.mpr ⟨y, hyS2, ?_⟩
    have hxy : ![y 0, y 1] = u2 := hy_eq
    ext i; fin_cases i
    · change L2D ![y 0, y 1] 0 + y 2 * b2D 0 + b2D 0 = q 0
      rw [hxy, hy2, zero_mul, add_zero]
      exact congrFun hu2eq 0
    · change L2D ![y 0, y 1] 1 + y 2 * b2D 1 + b2D 1 = q 1
      rw [hxy, hy2, zero_mul, add_zero]
      exact congrFun hu2eq 1
    · change y 2 + 0 = q 2; rw [hy2, add_zero, hq_z]
  have h000_S3 : ![0, 0, 0] ∈ S3 := hS3_z0 (by simp)
  have h100_S3 : ![1, 0, 0] ∈ S3 := hS3_z0 (by simp)
  have h010_S3 : ![0, 1, 0] ∈ S3 := hS3_z0 (by simp)
  have h110_S3 : ![1, 1, 0] ∈ S3 := hS3_z0 (by simp)
  have hS3_z2_card : (S3.filter fun y => y 2 = 2).card = 1 := by
    trans (S1.filter fun y => y 2 = 2).card
    · refine card_bij (fun y _ => L_sh.symm (L_lift.symm (y + (-b_lift)))) ?_ ?_ ?_
      · intro y hy
        rcases mem_filter.mp hy with ⟨hyS3, hy2⟩
        rcases mem_image.mp hyS3 with ⟨x, hxS2, rfl⟩
        rcases mem_image.mp hxS2 with ⟨z, hzS1, rfl⟩
        have hback : L_sh.symm (L_lift.symm ((L_lift (L_sh z) + b_lift) + (-b_lift))) = z := by
          rw [add_neg_cancel_right, L_lift.symm_apply_apply, L_sh.symm_apply_apply]
        rw [hback, mem_filter]
        refine ⟨hzS1, ?_⟩
        simpa [L_lift, b_lift, L_sh] using hy2
      · intro y₁ _ y₂ _ h
        have := congrArg (fun u => L_lift (L_sh u) + b_lift) h
        simpa using this
      · intro z hz
        rcases mem_filter.mp hz with ⟨hzS1, hz2⟩
        refine ⟨L_lift (L_sh z) + b_lift, mem_filter.mpr
            ⟨mem_image.mpr ⟨L_sh z, mem_image.mpr ⟨z, hzS1, rfl⟩, rfl⟩, ?_⟩, ?_⟩
        · simpa [L_lift, b_lift, L_sh] using hz2
        · rw [add_neg_cancel_right, L_lift.symm_apply_apply, L_sh.symm_apply_apply]
    · exact h_s2
  have hS3_z0_card : (S3.filter fun y => y 2 = 0).card = 4 := by
    rw [← hS2_0card]
    refine card_bij (fun y _ => L_lift.symm (y + (-b_lift))) ?_ ?_ ?_
    · intro y hy
      rcases mem_filter.mp hy with ⟨hyS3, hy2⟩
      rcases mem_image.mp hyS3 with ⟨x, hxS2, rfl⟩
      rw [add_neg_cancel_right, L_lift.symm_apply_apply, mem_filter]
      refine ⟨hxS2, ?_⟩
      simpa [L_lift, b_lift] using hy2
    · intro y₁ _ y₂ _ h
      have := congrArg (fun u => L_lift u + b_lift) h
      simpa using this
    · intro x hx
      rcases mem_filter.mp hx with ⟨hxS2, hx2⟩
      refine ⟨L_lift x + b_lift, mem_filter.mpr ⟨mem_image.mpr ⟨x, hxS2, rfl⟩, by
          simpa [L_lift, b_lift] using hx2⟩, ?_⟩
      rw [add_neg_cancel_right, L_lift.symm_apply_apply]
  have hS3_eq_Cstd : S3 = Cstd :=
    cap_3d_eq_Cstd S3 hS3cap hS3card h002_S3 h000_S3 h100_S3 h010_S3 h110_S3 hS3_z0_card hS3_z2_card
  let L_tot := L1.trans (L_sh.trans L_lift)
  let b_tot := L_lift (L_sh b1) + b_lift
  refine ⟨L_tot, b_tot, ?_⟩
  have himg : S.image (fun x => L_tot x + b_tot) = S3 := by
    ext z; simp only [S3, S2, S1, mem_image, L_tot, b_tot, AddEquiv.trans_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨L_sh (L1 x + b1), ⟨L1 x + b1, ⟨x, hx, rfl⟩, rfl⟩, by
        rw [map_add L_sh, map_add L_lift]; abel⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, by rw [map_add L_sh, map_add L_lift]; abel⟩
  rw [himg, hS3_eq_Cstd]

-- Pure-ℕ List disjoint-lines complement check for 3D slice of size 9 + opposite slice of size ≥ 3
private def addIdx (a b : ℕ) : ℕ :=
  ((a % 3 + b % 3) % 3) +
  3 * (((a / 3) % 3 + (b / 3) % 3) % 3) +
  9 * (((a / 9) % 3 + (b / 9) % 3) % 3)

private def negIdx (a : ℕ) : ℕ :=
  ((3 - a % 3) % 3) +
  3 * ((3 - (a / 3) % 3) % 3) +
  9 * ((3 - (a / 9) % 3) % 3)

private def thirdIdx (a b : ℕ) : ℕ := negIdx (addIdx a b)

private lemma zmod3_cast_add_mod (x y : ℕ) :
    (((x + y) % 3 : ℕ) : ZMod 3) = (x : ZMod 3) + (y : ZMod 3) := by
  rw [ZMod.natCast_mod, Nat.cast_add]

private lemma zmod3_cast_neg_mod (x : ℕ) :
    (((3 - x % 3) % 3 : ℕ) : ZMod 3) = -((x % 3 : ℕ) : ZMod 3) := by
  have hx : x % 3 < 3 := Nat.mod_lt x (by decide)
  interval_cases (x % 3) <;> decide

private lemma addIdx_lt (a b : ℕ) : addIdx a b < 27 := by dsimp [addIdx]; omega

private lemma negIdx_lt (a : ℕ) : negIdx a < 27 := by dsimp [negIdx]; omega

private lemma thirdIdx_lt (a b : ℕ) : thirdIdx a b < 27 := by
  dsimp [thirdIdx]; exact negIdx_lt _

private lemma base3_digits (x y z : ℕ) (hx : x < 3) (hy : y < 3) (hz : z < 3) :
    (x + 3 * y + 9 * z) % 3 = x ∧
    ((x + 3 * y + 9 * z) / 3) % 3 = y ∧
    ((x + 3 * y + 9 * z) / 9) % 3 = z := ⟨by omega, by omega, by omega⟩

private lemma base3_reconstruct (k : ℕ) (hk : k < 27) :
    k % 3 + 3 * ((k / 3) % 3) + 9 * ((k / 9) % 3) = k := by omega

private lemma dec3_add (a b : ℕ) : dec3 (addIdx a b) = dec3 a + dec3 b := by
  have hd := base3_digits ((a % 3 + b % 3) % 3) (((a / 3) % 3 + (b / 3) % 3) % 3)
    (((a / 9) % 3 + (b / 9) % 3) % 3)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have h0 : addIdx a b % 3 = (a % 3 + b % 3) % 3 := hd.1
  have h1 : (addIdx a b / 3) % 3 = ((a / 3) % 3 + (b / 3) % 3) % 3 := hd.2.1
  have h2 : (addIdx a b / 9) % 3 = ((a / 9) % 3 + (b / 9) % 3) % 3 := hd.2.2
  ext i; fin_cases i
  · change (((addIdx a b % 3 : ℕ) : ZMod 3)) = ((a % 3 : ℕ) : ZMod 3) + ((b % 3 : ℕ) : ZMod 3)
    rw [h0]; exact zmod3_cast_add_mod _ _
  · change ((((addIdx a b / 3) % 3 : ℕ) : ZMod 3)) = (((a / 3) % 3 : ℕ) : ZMod 3) + (((b / 3) % 3 : ℕ) : ZMod 3)
    rw [h1]; exact zmod3_cast_add_mod _ _
  · change ((((addIdx a b / 9) % 3 : ℕ) : ZMod 3)) = (((a / 9) % 3 : ℕ) : ZMod 3) + (((b / 9) % 3 : ℕ) : ZMod 3)
    rw [h2]; exact zmod3_cast_add_mod _ _

private lemma dec3_neg (a : ℕ) : dec3 (negIdx a) = -(dec3 a) := by
  have hd := base3_digits ((3 - a % 3) % 3) ((3 - (a / 3) % 3) % 3) ((3 - (a / 9) % 3) % 3)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have h0 : negIdx a % 3 = (3 - a % 3) % 3 := hd.1
  have h1 : (negIdx a / 3) % 3 = (3 - (a / 3) % 3) % 3 := hd.2.1
  have h2 : (negIdx a / 9) % 3 = (3 - (a / 9) % 3) % 3 := hd.2.2
  ext i; fin_cases i
  · change (((negIdx a % 3 : ℕ) : ZMod 3)) = -((a % 3 : ℕ) : ZMod 3)
    rw [h0]; exact zmod3_cast_neg_mod _
  · change ((((negIdx a / 3) % 3 : ℕ) : ZMod 3)) = -(((a / 3) % 3 : ℕ) : ZMod 3)
    rw [h1]; exact zmod3_cast_neg_mod _
  · change ((((negIdx a / 9) % 3 : ℕ) : ZMod 3)) = -(((a / 9) % 3 : ℕ) : ZMod 3)
    rw [h2]; exact zmod3_cast_neg_mod _

private lemma dec3_thirdIdx (a b : ℕ) : dec3 a + dec3 b + dec3 (thirdIdx a b) = 0 := by
  dsimp [thirdIdx]; rw [dec3_neg, dec3_add, add_neg_cancel]

private lemma enc3_dec3 (a : Fin 27) : enc3 (dec3 a.1) = a := by
  ext
  change ((a.1 % 3 : ℕ) : ZMod 3).val + 3 * (((a.1 / 3) % 3 : ℕ) : ZMod 3).val +
      9 * (((a.1 / 9) % 3 : ℕ) : ZMod 3).val = a.1
  simp only [ZMod.val_natCast, Nat.mod_mod]
  exact base3_reconstruct a.1 a.2

private def isCstd : ℕ → Bool
  | 0 | 1 | 3 | 4 | 10 | 12 | 14 | 16 | 18 => true
  | _ => false

private def inComp (nu nv y : ℕ) : Bool :=
  let ny := negIdx y
  !isCstd ny && !isCstd (addIdx ny nu) && !isCstd (addIdx ny nv)

private def compList (u v : ℕ) : List ℕ :=
  let nu := negIdx u; let nv := negIdx v
  (List.range 27).filter (inComp nu nv)

private def linesInAux : List ℕ → List ℕ → List (ℕ × ℕ × ℕ)
  | [], _ => []
  | a :: rest, full =>
    (rest.filterMap fun b =>
      let c := thirdIdx a b
      if b < c && full.contains c then some (a, b, c) else none) ++
    linesInAux rest full

private def hasDisjointList (avail : List ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | r + 1, (a, b, c) :: ls =>
    ((avail.contains a && avail.contains b && avail.contains c) &&
      hasDisjointList (avail.filter fun x => x != a && x != b && x != c) r ls) ||
    hasDisjointList avail (r + 1) ls

private def checkPairFast (u v : ℕ) : Bool :=
  let comp := compList u v
  let m := comp.length
  if m ≤ 6 then true
  else hasDisjointList comp (m - 6) (linesInAux comp comp)

private def checkAllBool : Bool :=
  (List.range 27).all fun u =>
    (List.range 27).all fun v =>
      !(0 < u && u < v && v != negIdx u) || checkPairFast u v

private lemma checkAll_ok : checkAllBool = true := by decide

private lemma checkPairFast_of_checkAll {u v : ℕ} (hu : u < 27) (hv : v < 27)
    (hu0 : 0 < u) (huv : u < v) (hneg : v ≠ negIdx u) :
    checkPairFast u v = true := by
  have hall := checkAll_ok
  simp only [checkAllBool, List.all_eq_true, List.mem_range] at hall
  have h1 := hall u hu v hv
  have hc : (0 < u && u < v && v != negIdx u) = true := by
    simp [hu0, huv, hneg]
  rw [hc] at h1
  simpa using h1

private lemma isCstd_spec (k : Fin 27) : isCstd k.1 = true ↔ dec3 k.1 ∈ Cstd := by
  constructor
  · intro h
    rcases k with ⟨k, hk⟩
    simp only [isCstd] at h
    split at h
    · have hd : dec3 0 = ![0, 0, 0] := by decide
      simp [Cstd, hd]
    · have hd : dec3 1 = ![1, 0, 0] := by decide
      simp [Cstd, hd]
    · have hd : dec3 3 = ![0, 1, 0] := by decide
      simp [Cstd, hd]
    · have hd : dec3 4 = ![1, 1, 0] := by decide
      simp [Cstd, hd]
    · have hd : dec3 10 = ![1, 0, 1] := by decide
      simp [Cstd, hd]
    · have hd : dec3 12 = ![0, 1, 1] := by decide
      simp [Cstd, hd]
    · have hd : dec3 14 = ![2, 1, 1] := by decide
      simp [Cstd, hd]
    · have hd : dec3 16 = ![1, 2, 1] := by decide
      simp [Cstd, hd]
    · have hd : dec3 18 = ![0, 0, 2] := by decide
      simp [Cstd, hd]
    · contradiction
  · intro h
    simp only [Cstd, mem_insert, mem_singleton] at h
    rcases h with h | h | h | h | h | h | h | h | h <;>
      have hk := congrArg (fun v => (enc3 v).1) h <;>
      rw [congrArg Fin.val (enc3_dec3 k)] at hk
    · have ev : (enc3 ![0, 0, 0]).1 = 0 := by decide
      rw [hk, ev]; rfl
    · have ev : (enc3 ![1, 0, 0]).1 = 1 := by decide
      rw [hk, ev]; rfl
    · have ev : (enc3 ![0, 1, 0]).1 = 3 := by decide
      rw [hk, ev]; rfl
    · have ev : (enc3 ![1, 1, 0]).1 = 4 := by decide
      rw [hk, ev]; rfl
    · have ev : (enc3 ![0, 1, 1]).1 = 12 := by decide
      rw [hk, ev]; rfl
    · have ev : (enc3 ![1, 0, 1]).1 = 10 := by decide
      rw [hk, ev]; rfl
    · have ev : (enc3 ![1, 2, 1]).1 = 16 := by decide
      rw [hk, ev]; rfl
    · have ev : (enc3 ![2, 1, 1]).1 = 14 := by decide
      rw [hk, ev]; rfl
    · have ev : (enc3 ![0, 0, 2]).1 = 18 := by decide
      rw [hk, ev]; rfl

private lemma linesInAux_sound : ∀ (l full : List ℕ),
    (∀ x ∈ l, x < 27) → l.Pairwise (· < ·) →
    ∀ t ∈ linesInAux l full,
      t.1 < 27 ∧ t.2.1 < 27 ∧ t.2.2 < 27 ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      dec3 t.1 + dec3 t.2.1 + dec3 t.2.2 = 0
  | [], _, _, _, t, ht => by simp [linesInAux] at ht
  | a :: rest, full, hl, hord, t, ht => by
    simp only [linesInAux, List.mem_append, List.mem_filterMap] at ht
    rcases List.pairwise_cons.mp hord with ⟨ha_lt, hrest_ord⟩
    rcases ht with ⟨b, hb_mem, hif⟩ | htail
    · split_ifs at hif with hcond
      simp only [Option.some.injEq] at hif
      subst hif; dsimp only
      have ha27 : a < 27 := hl a (by simp)
      have hb27 : b < 27 := hl b (by simp [hb_mem])
      have hab : a < b := ha_lt b hb_mem
      have hbc : b < thirdIdx a b := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1
      exact ⟨ha27, hb27, thirdIdx_lt a b, by omega, by omega, by omega, dec3_thirdIdx a b⟩
    · exact linesInAux_sound rest full (fun x hx => hl x (by simp [hx])) hrest_ord t htail

private lemma hasDisjointList_sound (ls : List (ℕ × ℕ × ℕ)) :
    ∀ (r : ℕ) (avail : List ℕ) (B : Finset (Fin 3 → ZMod 3)),
      avail.Nodup → IsCap B →
      (∀ t ∈ ls, t.1 < 27 ∧ t.2.1 < 27 ∧ t.2.2 < 27 ∧
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        dec3 t.1 + dec3 t.2.1 + dec3 t.2.2 = 0) →
      (∀ x ∈ B, (enc3 x).1 ∈ avail) →
      hasDisjointList avail r ls = true →
      B.card + r ≤ avail.length := by
  induction ls with
  | nil =>
    intro r avail B _ _ _ hsub hok
    cases r with
    | zero =>
      rw [add_zero]
      have hsub_s : B.image (fun x => (enc3 x).1) ⊆ avail.toFinset := fun k hk => by
        rcases mem_image.mp hk with ⟨x, hx, rfl⟩
        exact List.mem_toFinset.mpr (hsub x hx)
      have hinj : Set.InjOn (fun x => (enc3 x).1) B := fun x _ y _ h => by
        have := congrArg dec3 h
        simpa [dec3_enc3] using this
      calc B.card = (B.image (fun x => (enc3 x).1)).card := (card_image_of_injOn hinj).symm
        _ ≤ avail.toFinset.card := card_le_card hsub_s
        _ ≤ avail.length := List.toFinset_card_le avail
    | succ r => simp [hasDisjointList] at hok
  | cons t rest ih =>
    intro r avail B havail_nd hB hls hsub hok
    cases r with
    | zero =>
      rw [add_zero]
      have hsub_s : B.image (fun x => (enc3 x).1) ⊆ avail.toFinset := fun k hk => by
        rcases mem_image.mp hk with ⟨x, hx, rfl⟩
        exact List.mem_toFinset.mpr (hsub x hx)
      have hinj : Set.InjOn (fun x => (enc3 x).1) B := fun x _ y _ h => by
        have := congrArg dec3 h
        simpa [dec3_enc3] using this
      calc B.card = (B.image (fun x => (enc3 x).1)).card := (card_image_of_injOn hinj).symm
        _ ≤ avail.toFinset.card := card_le_card hsub_s
        _ ≤ avail.length := List.toFinset_card_le avail
    | succ r =>
      rcases t with ⟨a, b, c⟩
      simp only [hasDisjointList, Bool.or_eq_true, Bool.and_eq_true] at hok
      have ht := hls (a, b, c) (by simp)
      have hrest : ∀ t' ∈ rest, _ := fun t' ht' => hls t' (by simp [ht'])
      rcases hok with ⟨⟨⟨ha_c, hb_c⟩, hc_c⟩, hrec⟩ | hskip
      · have ha : a < 27 := ht.1
        have hb : b < 27 := ht.2.1
        have hc : c < 27 := ht.2.2.1
        have hab : a ≠ b := ht.2.2.2.1
        have hac : a ≠ c := ht.2.2.2.2.1
        have hbc : b ≠ c := ht.2.2.2.2.2.1
        have hsum0 : dec3 a + dec3 b + dec3 c = 0 := ht.2.2.2.2.2.2
        let Lpts : Finset (Fin 3 → ZMod 3) := {dec3 a, dec3 b, dec3 c}
        have h_hit_le2 : (B ∩ Lpts).card ≤ 2 := by
          by_contra hgt
          have hle3 : Lpts.card ≤ 3 :=
            (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
          have hge3 : 3 ≤ (B ∩ Lpts).card := by omega
          have hle_inter : Lpts.card ≤ (B ∩ Lpts).card := by omega
          have hsub_all : Lpts ⊆ B :=
            (eq_of_subset_of_card_le inter_subset_right hle_inter) ▸ inter_subset_left
          have heqab := hB (dec3 a) (hsub_all (by simp [Lpts]))
            (dec3 b) (hsub_all (by simp [Lpts])) (dec3 c) (hsub_all (by simp [Lpts])) hsum0
          have henc := congrArg enc3 heqab
          have ha_e : (enc3 (dec3 a)).1 = a := congrArg Fin.val (enc3_dec3 ⟨a, ha⟩)
          have hb_e : (enc3 (dec3 b)).1 = b := congrArg Fin.val (enc3_dec3 ⟨b, hb⟩)
          exact hab (ha_e.symm.trans ((congrArg Fin.val henc).trans hb_e))
        let B' := B \ Lpts
        have hB'cap : IsCap B' := isCap_subset sdiff_subset hB
        have hB'card : B.card ≤ B'.card + 2 := by
          dsimp [B']
          have hsdf := card_sdiff_add_card_inter B Lpts
          omega
        let avail' := avail.filter fun x => x != a && x != b && x != c
        have havail'_nd : avail'.Nodup := havail_nd.filter _
        have hsub' : ∀ x ∈ B', (enc3 x).1 ∈ avail' := fun x hx => by
          rcases mem_sdiff.mp hx with ⟨hxB, hxL⟩
          refine List.mem_filter.mpr ⟨hsub x hxB, ?_⟩
          simp only [Bool.and_eq_true, bne_iff_ne]
          refine ⟨⟨fun hxa => hxL ?_, fun hxb => hxL ?_⟩, fun hxc => hxL ?_⟩
          · rw [← dec3_enc3 x, hxa]; simp [Lpts]
          · rw [← dec3_enc3 x, hxb]; simp [Lpts]
          · rw [← dec3_enc3 x, hxc]; simp [Lpts]
        have hih := ih r avail' B' havail'_nd hB'cap hrest hsub' hrec
        have ha_mem : a ∈ avail := by simpa using ha_c
        have hb_mem : b ∈ avail := by simpa using hb_c
        have hc_mem : c ∈ avail := by simpa using hc_c
        have hsub_abc : ({a, b, c} : Finset ℕ) ⊆ avail.toFinset := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
        have hset_eq : avail'.toFinset = avail.toFinset \ {a, b, c} := by
          ext z
          simp only [avail', List.mem_toFinset, List.mem_filter, mem_sdiff, mem_insert,
            mem_singleton, Bool.and_eq_true, bne_iff_ne]
          tauto
        have hcard3 : ({a, b, c} : Finset ℕ).card = 3 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp [hbc]
          · simp [hab, hac]
        have hlen_eq : avail'.length + 3 = avail.length := by
          rw [← List.toFinset_card_of_nodup havail'_nd,
            ← List.toFinset_card_of_nodup havail_nd, hset_eq, ← hcard3]
          exact card_sdiff_add_card_eq_card hsub_abc
        omega
      · exact ih (r + 1) avail B havail_nd hB hrest hsub hskip

private lemma mem_compList_of_disj (u v y : Fin 3 → ZMod 3)
    (hy : ∀ a ∈ Cstd, y ≠ -(a + 0) ∧ y ≠ -(a + u) ∧ y ≠ -(a + v)) :
    (enc3 y).1 ∈ compList (enc3 u).1 (enc3 v).1 := by
  dsimp [compList]
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (enc3 y).2, ?_⟩
  dsimp [inComp]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  have hny_lt : negIdx (enc3 y).1 < 27 := negIdx_lt _
  have hadd_u_lt : addIdx (negIdx (enc3 y).1) (negIdx (enc3 u).1) < 27 := addIdx_lt _ _
  have hadd_v_lt : addIdx (negIdx (enc3 y).1) (negIdx (enc3 v).1) < 27 := addIdx_lt _ _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro ht
    have haC := (isCstd_spec ⟨negIdx (enc3 y).1, hny_lt⟩).mp ht
    have heq : -y = dec3 (negIdx (enc3 y).1) := by
      rw [dec3_neg, dec3_enc3]
    have h0 := (hy (dec3 (negIdx (enc3 y).1)) haC).1
    rw [← heq, add_zero, neg_neg] at h0
    exact h0 rfl
  · intro ht
    have haC := (isCstd_spec ⟨addIdx (negIdx (enc3 y).1) (negIdx (enc3 u).1), hadd_u_lt⟩).mp ht
    have heq : dec3 (addIdx (negIdx (enc3 y).1) (negIdx (enc3 u).1)) = -y - u := by
      rw [dec3_add, dec3_neg, dec3_neg, dec3_enc3, dec3_enc3]; abel
    have h1 := (hy (dec3 (addIdx (negIdx (enc3 y).1) (negIdx (enc3 u).1))) haC).2.1
    rw [heq] at h1
    exact h1 (by abel)
  · intro ht
    have haC := (isCstd_spec ⟨addIdx (negIdx (enc3 y).1) (negIdx (enc3 v).1), hadd_v_lt⟩).mp ht
    have heq : dec3 (addIdx (negIdx (enc3 y).1) (negIdx (enc3 v).1)) = -y - v := by
      rw [dec3_add, dec3_neg, dec3_neg, dec3_enc3, dec3_enc3]; abel
    have h2 := (hy (dec3 (addIdx (negIdx (enc3 y).1) (negIdx (enc3 v).1))) haC).2.2
    rw [heq] at h2
    exact h2 (by abel)

private lemma cap_4d_complement_le_six (u v : Fin 3 → ZMod 3)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) (huvn : v ≠ -u)
    (B : Finset (Fin 3 → ZMod 3)) (hB : IsCap B)
    (hdisj : ∀ y ∈ B, ∀ a ∈ Cstd, y ≠ -(a + 0) ∧ y ≠ -(a + u) ∧ y ≠ -(a + v)) :
    B.card ≤ 6 := by
  wlog hlt : (enc3 u).1 < (enc3 v).1
  · have huvn' : u ≠ -v := fun h => huvn (by rw [h, neg_neg])
    have hne27 : (enc3 u).1 ≠ (enc3 v).1 := fun h => huv (by
      have := congrArg dec3 h
      simpa [dec3_enc3] using this)
    exact this v u hv0 hu0 huv.symm huvn' B hB
      (fun y hy a ha => let h := hdisj y hy a ha; ⟨h.1, h.2.2, h.2.1⟩) (by omega)
  let u27 := enc3 u
  let v27 := enc3 v
  have hu27 : 0 < u27.1 := by
    by_contra h0
    have hz : u27.1 = 0 := by omega
    have hdec0 : dec3 0 = 0 := by ext i; fin_cases i <;> rfl
    exact hu0 (by have := congrArg dec3 hz; simpa [u27, dec3_enc3, hdec0] using this)
  have huvn27 : v27.1 ≠ negIdx u27.1 := fun h => huvn (by
    have := congrArg dec3 h
    rw [dec3_neg u27.1, dec3_enc3, dec3_enc3] at this
    exact this)
  have hchk := checkPairFast_of_checkAll u27.2 v27.2 hu27 hlt huvn27
  dsimp [checkPairFast] at hchk
  have hsub : ∀ y ∈ B, (enc3 y).1 ∈ compList u27.1 v27.1 := fun y hy =>
    mem_compList_of_disj u v y (hdisj y hy)
  have hnd : (compList u27.1 v27.1).Nodup := List.nodup_range.filter _
  have hord : (compList u27.1 v27.1).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hlt27 : ∀ x ∈ compList u27.1 v27.1, x < 27 := fun x hx =>
    List.mem_range.mp (List.mem_filter.mp hx).1
  split_ifs at hchk with hm
  · have hsub_s : B.image (fun x => (enc3 x).1) ⊆ (compList u27.1 v27.1).toFinset := fun k hk => by
      rcases mem_image.mp hk with ⟨x, hx, rfl⟩
      exact List.mem_toFinset.mpr (hsub x hx)
    have hinj : Set.InjOn (fun x => (enc3 x).1) B := fun x _ y _ h => by
      have := congrArg dec3 h; simpa [dec3_enc3] using this
    calc B.card = (B.image (fun x => (enc3 x).1)).card := (card_image_of_injOn hinj).symm
      _ ≤ (compList u27.1 v27.1).toFinset.card := card_le_card hsub_s
      _ ≤ (compList u27.1 v27.1).length := List.toFinset_card_le _
      _ ≤ 6 := hm
  · have hbound := hasDisjointList_sound _ _ _ _ hnd hB
      (linesInAux_sound (compList u27.1 v27.1) (compList u27.1 v27.1) hlt27 hord) hsub hchk
    omega

private lemma slice_proj3_injOn (A : Finset (Fin 4 → ZMod 3)) (t : ZMod 3) :
    Set.InjOn (fun y : Fin 4 → ZMod 3 => ![y 0, y 1, y 2]) (A.filter fun y => y 3 = t) := by
  intro y₁ hy₁ y₂ hy₂ heq
  ext i; fin_cases i
  · exact congrFun heq 0
  · exact congrFun heq 1
  · exact congrFun heq 2
  · exact (mem_filter.mp hy₁).2.trans (mem_filter.mp hy₂).2.symm

private lemma slice_proj3_cap {A : Finset (Fin 4 → ZMod 3)} (hA : IsCap A) (t : ZMod 3) :
    IsCap ((A.filter fun y => y 3 = t).image fun y => ![y 0, y 1, y 2]) := by
  intro a ha b' hb' d hd hsum
  rcases mem_image.mp ha with ⟨y₁, hy₁, rfl⟩
  rcases mem_image.mp hb' with ⟨y₂, hy₂, rfl⟩
  rcases mem_image.mp hd with ⟨y₃, hy₃, rfl⟩
  have hy_sum : y₁ + y₂ + y₃ = 0 := by
    ext i; fin_cases i
    · exact congrFun hsum 0
    · exact congrFun hsum 1
    · exact congrFun hsum 2
    · change y₁ 3 + y₂ 3 + y₃ 3 = 0
      rw [(mem_filter.mp hy₁).2, (mem_filter.mp hy₂).2, (mem_filter.mp hy₃).2, zmod3_three_mul]
  rw [hA y₁ (mem_filter.mp hy₁).1 y₂ (mem_filter.mp hy₂).1 y₃ (mem_filter.mp hy₃).1 hy_sum]

private lemma slice4_disj_step {A3 : Finset (Fin 4 → ZMod 3)} (hA3 : IsCap A3)
    {a w : Fin 3 → ZMod 3} {y4 : Fin 4 → ZMod 3}
    (ha : (![a 0, a 1, a 2, 0] : Fin 4 → ZMod 3) ∈ A3)
    (hw : (![w 0, w 1, w 2, 2] : Fin 4 → ZMod 3) ∈ A3)
    (hy4 : y4 ∈ A3) (hy3 : y4 3 = 1)
    (heq : (![y4 0, y4 1, y4 2] : Fin 3 → ZMod 3) = -(a + w)) : False := by
  have hsum4 : (![a 0, a 1, a 2, 0] : Fin 4 → ZMod 3) + ![w 0, w 1, w 2, 2] + y4 = 0 := by
    ext i; fin_cases i
    · have h := congrFun heq 0
      change a 0 + w 0 + y4 0 = 0
      change y4 0 = -(a 0 + w 0) at h; rw [h, add_neg_cancel]
    · have h := congrFun heq 1
      change a 1 + w 1 + y4 1 = 0
      change y4 1 = -(a 1 + w 1) at h; rw [h, add_neg_cancel]
    · have h := congrFun heq 2
      change a 2 + w 2 + y4 2 = 0
      change y4 2 = -(a 2 + w 2) at h; rw [h, add_neg_cancel]
    · change (0 : ZMod 3) + 2 + y4 3 = 0; rw [hy3]; decide
  have heq4 := hA3 _ ha _ hw y4 hy4 hsum4
  have h3 : (0 : ZMod 3) = 2 := congrFun heq4 3
  exact absurd h3 (by decide)

private lemma cap_4d_slice_bound (A : Finset (Fin 4 → ZMod 3)) (hA : IsCap A)
    (ℓ : Fin 4 → ZMod 3) (hℓ : ℓ ≠ 0) (t0 t1 t2 : ZMod 3)
    (h01 : t0 ≠ t1) (h02 : t0 ≠ t2) (h12 : t1 ≠ t2)
    (hc0 : (A.filter fun x => ∑ i, ℓ i * x i = t0).card = 9)
    (hc2 : 3 ≤ (A.filter fun x => ∑ i, ℓ i * x i = t2).card) :
    (A.filter fun x => ∑ i, ℓ i * x i = t1).card ≤ 6 := by
  obtain ⟨L0, hL0⟩ := coordEquiv ℓ hℓ
  -- First map t0 -> 0, t1 -> 1, t2 -> 2 on coordinate 3
  have hdt : t1 - t0 ≠ 0 := sub_ne_zero.mpr h01.symm
  let c : ZMod 3 := t1 - t0
  have hc_sq : c * c = 1 := zmod3_sq_eq_one hdt
  have ht2_eq : t2 - t0 = 2 * c := by
    have hall : ∀ a b c' : ZMod 3, a ≠ b → a ≠ c' → b ≠ c' → c' - a = 2 * (b - a) := by decide
    exact hall t0 t1 t2 h01 h02 h12
  let Mz : (Fin 4 → ZMod 3) ≃+ (Fin 4 → ZMod 3) :=
    { toFun := fun y i => if i = 3 then c * y 3 else y i
      invFun := fun y i => if i = 3 then c * y 3 else y i
      left_inv := fun y => by ext i; fin_cases i <;> simp [← mul_assoc, hc_sq]
      right_inv := fun y => by ext i; fin_cases i <;> simp [← mul_assoc, hc_sq]
      map_add' := fun x y => by (ext i; fin_cases i <;> simp); ring }
  let L1 := L0.trans Mz
  let b1 : Fin 4 → ZMod 3 := ![0, 0, 0, -(c * t0)]
  let A1 := A.image (fun x => L1 x + b1)
  have hA1cap : IsCap A1 := isCap_image_affine A L1 b1 hA
  have hz_eq : ∀ x, (L1 x + b1) 3 = c * (∑ i, ℓ i * x i - t0) := fun x => by
    have h0 : L0 x 3 = ∑ i, ℓ i * x i := hL0 x
    simp [L1, Mz, b1, h0]; ring
  have hslice_eq : ∀ t : ZMod 3,
      (A1.filter fun y => y 3 = c * (t - t0)).card =
        (A.filter fun x => ∑ i, ℓ i * x i = t).card := by
    intro t
    refine card_bij (fun y _ => L1.symm (y + (-b1))) ?_ ?_ ?_
    · intro y hy
      rcases mem_filter.mp hy with ⟨hyA1, hy3⟩
      rcases mem_image.mp hyA1 with ⟨x, hxA, rfl⟩
      rw [add_neg_cancel_right, L1.symm_apply_apply, mem_filter]
      refine ⟨hxA, ?_⟩
      rw [hz_eq x] at hy3
      have := congrArg (c * ·) hy3
      simpa [← mul_assoc, hc_sq] using this
    · intro y₁ _ y₂ _ h; have := congrArg L1 h; simpa using this
    · intro x hx
      rcases mem_filter.mp hx with ⟨hxA, hxt⟩
      refine ⟨L1 x + b1, mem_filter.mpr ⟨mem_image.mpr ⟨x, hxA, rfl⟩, by rw [hz_eq x, hxt]⟩,
        by rw [add_neg_cancel_right, L1.symm_apply_apply]⟩
  have hA1_0 : (A1.filter fun y => y 3 = 0).card = 9 := by
    simpa [sub_self, mul_zero] using (hslice_eq t0).trans hc0
  have hA1_1 : (A1.filter fun y => y 3 = 1).card = (A.filter fun x => ∑ i, ℓ i * x i = t1).card := by
    simpa [c, hc_sq] using hslice_eq t1
  have hA1_2 : 3 ≤ (A1.filter fun y => y 3 = 2).card := by
    have hc2_val : c * (t2 - t0) = 2 := by
      rw [ht2_eq]; calc c * (2 * c) = 2 * (c * c) := by ring
        _ = 2 := by rw [hc_sq, mul_one]
    rw [← hc2_val, hslice_eq t2]; exact hc2
  -- Project slice z=0 onto Fin 3 -> ZMod 3 and bring it to Cstd!
  let proj3 : (Fin 4 → ZMod 3) → (Fin 3 → ZMod 3) := fun y => ![y 0, y 1, y 2]
  let S0 : Finset (Fin 3 → ZMod 3) := (A1.filter fun y => y 3 = 0).image proj3
  have hS0inj : Set.InjOn proj3 (A1.filter fun y => y 3 = 0) := slice_proj3_injOn A1 0
  have hS0card : S0.card = 9 := by rw [card_image_of_injOn hS0inj, hA1_0]
  have hS0cap : IsCap S0 := slice_proj3_cap hA1cap 0
  obtain ⟨L3, b3, hS0eq⟩ := cap_3d_nine_equiv_std S0 hS0cap hS0card
  let L_ext : (Fin 4 → ZMod 3) ≃+ (Fin 4 → ZMod 3) :=
    { toFun := fun y =>
        let z := L3 ![y 0, y 1, y 2]
        ![z 0, z 1, z 2, y 3]
      invFun := fun y =>
        let z := L3.symm ![y 0, y 1, y 2]
        ![z 0, z 1, z 2, y 3]
      left_inv := fun y => by
        have hv2 : ![L3 ![y 0, y 1, y 2] 0, L3 ![y 0, y 1, y 2] 1, L3 ![y 0, y 1, y 2] 2] =
            L3 ![y 0, y 1, y 2] := by ext i; fin_cases i <;> rfl
        ext i; fin_cases i
        · change L3.symm ![L3 ![y 0, y 1, y 2] 0, L3 ![y 0, y 1, y 2] 1, L3 ![y 0, y 1, y 2] 2] 0 = y 0
          rw [hv2, L3.symm_apply_apply]; rfl
        · change L3.symm ![L3 ![y 0, y 1, y 2] 0, L3 ![y 0, y 1, y 2] 1, L3 ![y 0, y 1, y 2] 2] 1 = y 1
          rw [hv2, L3.symm_apply_apply]; rfl
        · change L3.symm ![L3 ![y 0, y 1, y 2] 0, L3 ![y 0, y 1, y 2] 1, L3 ![y 0, y 1, y 2] 2] 2 = y 2
          rw [hv2, L3.symm_apply_apply]; rfl
        · rfl
      right_inv := fun y => by
        have hv2 : ![L3.symm ![y 0, y 1, y 2] 0, L3.symm ![y 0, y 1, y 2] 1, L3.symm ![y 0, y 1, y 2] 2] =
            L3.symm ![y 0, y 1, y 2] := by ext i; fin_cases i <;> rfl
        ext i; fin_cases i
        · change L3 ![L3.symm ![y 0, y 1, y 2] 0, L3.symm ![y 0, y 1, y 2] 1, L3.symm ![y 0, y 1, y 2] 2] 0 = y 0
          rw [hv2, L3.apply_symm_apply]; rfl
        · change L3 ![L3.symm ![y 0, y 1, y 2] 0, L3.symm ![y 0, y 1, y 2] 1, L3.symm ![y 0, y 1, y 2] 2] 1 = y 1
          rw [hv2, L3.apply_symm_apply]; rfl
        · change L3 ![L3.symm ![y 0, y 1, y 2] 0, L3.symm ![y 0, y 1, y 2] 1, L3.symm ![y 0, y 1, y 2] 2] 2 = y 2
          rw [hv2, L3.apply_symm_apply]; rfl
        · rfl
      map_add' := fun x y => by
        have ha : ![x 0 + y 0, x 1 + y 1, x 2 + y 2] = ![x 0, x 1, x 2] + ![y 0, y 1, y 2] := by
          ext i; fin_cases i <;> rfl
        ext i; fin_cases i
        · dsimp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
          rw [ha, map_add]; rfl
        · dsimp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
          rw [ha, map_add]; rfl
        · dsimp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
          rw [ha, map_add]; rfl
        · rfl }
  let b_ext : Fin 4 → ZMod 3 := ![b3 0, b3 1, b3 2, 0]
  let A2 := A1.image (fun y => L_ext y + b_ext)
  have hA2cap : IsCap A2 := isCap_image_affine A1 L_ext b_ext hA1cap
  have hCstd_in_A2 : ∀ a ∈ Cstd, (![a 0, a 1, a 2, 0] : Fin 4 → ZMod 3) ∈ A2 := by
    intro a ha
    rw [← hS0eq] at ha
    rcases mem_image.mp ha with ⟨s, hsS0, hsa⟩
    rcases mem_image.mp hsS0 with ⟨y, hyF, rfl⟩
    rcases mem_filter.mp hyF with ⟨hyA1, hy3⟩
    refine mem_image.mpr ⟨y, hyA1, ?_⟩
    ext i; fin_cases i
    · change L3 ![y 0, y 1, y 2] 0 + b3 0 = a 0; exact congrFun hsa 0
    · change L3 ![y 0, y 1, y 2] 1 + b3 1 = a 1; exact congrFun hsa 1
    · change L3 ![y 0, y 1, y 2] 2 + b3 2 = a 2; exact congrFun hsa 2
    · change y 3 + 0 = 0; rw [hy3, add_zero]
  have hA2_1 : (A2.filter fun y => y 3 = 1).card = (A1.filter fun y => y 3 = 1).card := by
    refine card_bij (fun y _ => L_ext.symm (y + (-b_ext))) ?_ ?_ ?_
    · intro y hy
      rcases mem_filter.mp hy with ⟨hyA2, hy3⟩
      rcases mem_image.mp hyA2 with ⟨x, hxA1, rfl⟩
      rw [add_neg_cancel_right, L_ext.symm_apply_apply, mem_filter]
      exact ⟨hxA1, by simpa [L_ext, b_ext] using hy3⟩
    · intro y₁ _ y₂ _ h; have := congrArg (fun z => L_ext z + b_ext) h; simpa using this
    · intro x hx
      rcases mem_filter.mp hx with ⟨hxA1, hx3⟩
      exact ⟨L_ext x + b_ext, mem_filter.mpr ⟨mem_image.mpr ⟨x, hxA1, rfl⟩,
          by simpa [L_ext, b_ext] using hx3⟩,
        by rw [add_neg_cancel_right, L_ext.symm_apply_apply]⟩
  have hA2_2 : 3 ≤ (A2.filter fun y => y 3 = 2).card := by
    have heq : (A2.filter fun y => y 3 = 2).card = (A1.filter fun y => y 3 = 2).card := by
      refine card_bij (fun y _ => L_ext.symm (y + (-b_ext))) ?_ ?_ ?_
      · intro y hy
        rcases mem_filter.mp hy with ⟨hyA2, hy3⟩
        rcases mem_image.mp hyA2 with ⟨x, hxA1, rfl⟩
        rw [add_neg_cancel_right, L_ext.symm_apply_apply, mem_filter]
        exact ⟨hxA1, by simpa [L_ext, b_ext] using hy3⟩
      · intro y₁ _ y₂ _ h; have := congrArg (fun z => L_ext z + b_ext) h; simpa using this
      · intro x hx
        rcases mem_filter.mp hx with ⟨hxA1, hx3⟩
        exact ⟨L_ext x + b_ext, mem_filter.mpr ⟨mem_image.mpr ⟨x, hxA1, rfl⟩,
            by simpa [L_ext, b_ext] using hx3⟩,
          by rw [add_neg_cancel_right, L_ext.symm_apply_apply]⟩
    omega
  -- Pick 3 points in slice z=2 of A2; shear so the first becomes 0 while fixing z=0 pointwise!
  let S2 : Finset (Fin 3 → ZMod 3) := (A2.filter fun y => y 3 = 2).image proj3
  have hS2inj : Set.InjOn proj3 (A2.filter fun y => y 3 = 2) := slice_proj3_injOn A2 2
  have hS2card : 3 ≤ S2.card := by rw [card_image_of_injOn hS2inj]; exact hA2_2
  have hS2cap : IsCap S2 := slice_proj3_cap hA2cap 2
  obtain ⟨w0, hw0⟩ := card_pos.mp (by omega : 0 < S2.card)
  obtain ⟨w1, hw1_er⟩ := card_pos.mp (by rw [card_erase_of_mem hw0]; omega : 0 < (S2.erase w0).card)
  have hw1 : w1 ∈ S2 := (mem_erase.mp hw1_er).2
  have hw01 : w1 ≠ w0 := (mem_erase.mp hw1_er).1
  obtain ⟨w2, hw2_er⟩ := card_pos.mp
    (by rw [card_erase_of_mem hw1_er, card_erase_of_mem hw0]; omega : 0 < ((S2.erase w0).erase w1).card)
  have hw2 : w2 ∈ S2 := (mem_erase.mp (mem_erase.mp hw2_er).2).2
  have hw21 : w2 ≠ w1 := (mem_erase.mp hw2_er).1
  have hw20 : w2 ≠ w0 := (mem_erase.mp (mem_erase.mp hw2_er).2).1
  -- Shear A3 := image of A2 under y -> y + y 3 • (![-2 * w0 0, -2 * w0 1, -2 * w0 2, 0])
  -- Note 2 * (-2) = -1 in ZMod 3, so at y 3 = 2, shift is -w0! Wait: use y 3 * (w0 i)!
  -- At y 3 = 2, y + 2 * w0 = y - w0 since 3 * w0 = 0!
  let L_shear : (Fin 4 → ZMod 3) ≃+ (Fin 4 → ZMod 3) :=
    { toFun := fun y => ![y 0 + y 3 * w0 0, y 1 + y 3 * w0 1, y 2 + y 3 * w0 2, y 3]
      invFun := fun y => ![y 0 - y 3 * w0 0, y 1 - y 3 * w0 1, y 2 - y 3 * w0 2, y 3]
      left_inv := fun y => by ext i; fin_cases i <;> simp
      right_inv := fun y => by ext i; fin_cases i <;> simp
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring }
  let A3 := A2.image fun y => L_shear y
  have hA3cap : IsCap A3 := by simpa [add_zero] using isCap_image_affine A2 L_shear 0 hA2cap
  have hCstd_A3 : ∀ a ∈ Cstd, (![a 0, a 1, a 2, 0] : Fin 4 → ZMod 3) ∈ A3 := fun a ha =>
    mem_image.mpr ⟨![a 0, a 1, a 2, 0], hCstd_in_A2 a ha, by ext i; fin_cases i <;> simp [L_shear]⟩
  let u := w1 - w0
  let v := w2 - w0
  have hmem_z2 : ∀ w ∈ S2, (![w 0 - w0 0, w 1 - w0 1, w 2 - w0 2, 2] : Fin 4 → ZMod 3) ∈ A3 := by
    intro w hw
    rcases mem_image.mp hw with ⟨y, hyF, rfl⟩
    rcases mem_filter.mp hyF with ⟨hyA2, hy3⟩
    refine mem_image.mpr ⟨y, hyA2, ?_⟩
    have h3z : ∀ a b : ZMod 3, a + 2 * b = a - b := by decide
    ext i; fin_cases i
    · change y 0 + y 3 * w0 0 = y 0 - w0 0; rw [hy3, h3z]
    · change y 1 + y 3 * w0 1 = y 1 - w0 1; rw [hy3, h3z]
    · change y 2 + y 3 * w0 2 = y 2 - w0 2; rw [hy3, h3z]
    · exact hy3
  have h0_A3 : (![0, 0, 0, 2] : Fin 4 → ZMod 3) ∈ A3 := by
    simpa [sub_self] using hmem_z2 w0 hw0
  have hu_A3 : (![u 0, u 1, u 2, 2] : Fin 4 → ZMod 3) ∈ A3 := hmem_z2 w1 hw1
  have hv_A3 : (![v 0, v 1, v 2, 2] : Fin 4 → ZMod 3) ∈ A3 := hmem_z2 w2 hw2
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hw01
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hw20
  have huv : u ≠ v := fun h => hw21 ((sub_left_inj.mp h).symm)
  have huvn : v ≠ -u := by
    intro h
    have hsum : w0 + w1 + w2 = 0 := by
      have : v + u = 0 := by rw [h]; simp
      have : (w2 - w0) + (w1 - w0) = 0 := this
      ext i
      have hi := congrFun this i
      have h3 : ∀ a b c : ZMod 3, (c - a) + (b - a) = 0 → a + b + c = 0 := by decide
      exact h3 (w0 i) (w1 i) (w2 i) hi
    exact hw01 (hS2cap w0 hw0 w1 hw1 w2 hw2 hsum).symm
  let B : Finset (Fin 3 → ZMod 3) := (A3.filter fun y => y 3 = 1).image proj3
  have hBinj : Set.InjOn proj3 (A3.filter fun y => y 3 = 1) := slice_proj3_injOn A3 1
  have hBcap : IsCap B := slice_proj3_cap hA3cap 1
  have hBdisj : ∀ y ∈ B, ∀ a ∈ Cstd, y ≠ -(a + 0) ∧ y ≠ -(a + u) ∧ y ≠ -(a + v) := by
    intro y hy a ha
    rcases mem_image.mp hy with ⟨y4, hy4F, rfl⟩
    rcases mem_filter.mp hy4F with ⟨hy4A3, hy4_3⟩
    have ha4 := hCstd_A3 a ha
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      exact slice4_disj_step hA3cap ha4 (w := 0) h0_A3 hy4A3 hy4_3 (by simpa [proj3] using heq)
    · intro heq
      exact slice4_disj_step hA3cap ha4 hu_A3 hy4A3 hy4_3 heq
    · intro heq
      exact slice4_disj_step hA3cap ha4 hv_A3 hy4A3 hy4_3 heq
  have hBle6 := cap_4d_complement_le_six u v hu0 hv0 huv huvn B hBcap hBdisj
  have hA3_1 : (A3.filter fun y => y 3 = 1).card = (A2.filter fun y => y 3 = 1).card := by
    refine card_bij (fun y _ => L_shear.symm y) ?_ ?_ ?_
    · intro y hy
      rcases mem_filter.mp hy with ⟨hyA3, hy3⟩
      rcases mem_image.mp hyA3 with ⟨x, hxA2, rfl⟩
      rw [L_shear.symm_apply_apply, mem_filter]
      exact ⟨hxA2, by simpa [L_shear] using hy3⟩
    · intro y₁ _ y₂ _ h; exact L_shear.symm.injective h
    · intro x hx
      rcases mem_filter.mp hx with ⟨hxA2, hx3⟩
      exact ⟨L_shear x, mem_filter.mpr ⟨mem_image.mpr ⟨x, hxA2, rfl⟩, by simpa [L_shear] using hx3⟩,
        L_shear.symm_apply_apply x⟩
  rw [← hA1_1, ← hA2_1, ← hA3_1, ← card_image_of_injOn hBinj]
  exact hBle6

end CapHelpers

theorem solution
    (A : Finset (Fin 4 → ZMod 3))
    (hcap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y) :
    A.card ≤ 20 := by
  by_contra hlt
  have h21 : 21 ≤ A.card := by omega
  obtain ⟨B, hBA, hB21⟩ := exists_subset_card_eq h21
  have hBCap : IsCap B := isCap_subset hBA hcap
  have hmom := slice_second_moment B (nonzeroVecs 4) 26 fun v hv =>
    (ortho_nonzero_card v hv).trans (by norm_num)
  have hslice_le : ∀ ℓ ∈ nonzeroVecs 4, ∀ t : ZMod 3,
      (B.filter fun x => ∑ i, ℓ i * x i = t).card ≤ 9 := fun ℓ hℓ t =>
    cap_hyperplane_slice_le B hBCap ℓ (nonzeroVecs_ne_zero hℓ) t cap_3d_le_nine
  have hℓ_bound : ∀ ℓ ∈ nonzeroVecs 4, ∑ t : ZMod 3,
      (B.filter fun x => ∑ i, ℓ i * x i = t).card *
        ((B.filter fun x => ∑ i, ℓ i * x i = t).card - 1) ≤ 132 := by
    intro ℓ hℓ
    set c0 := (B.filter fun x => ∑ i, ℓ i * x i = 0).card
    set c1 := (B.filter fun x => ∑ i, ℓ i * x i = 1).card
    set c2 := (B.filter fun x => ∑ i, ℓ i * x i = 2).card
    have hsum_c : c0 + c1 + c2 = 21 := by
      have hpart : B = (B.filter fun x => ∑ i, ℓ i * x i = 0) ∪
          (B.filter fun x => ∑ i, ℓ i * x i = 1) ∪
          (B.filter fun x => ∑ i, ℓ i * x i = 2) := by
        ext x; simp only [mem_union, mem_filter]
        constructor
        · intro hx
          rcases (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2) (∑ i, ℓ i * x i) with h | h | h
          · exact Or.inl (Or.inl ⟨hx, h⟩)
          · exact Or.inl (Or.inr ⟨hx, h⟩)
          · exact Or.inr ⟨hx, h⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      have hd01 : Disjoint (B.filter fun x => ∑ i, ℓ i * x i = 0)
          (B.filter fun x => ∑ i, ℓ i * x i = 1) := by
        rw [Finset.disjoint_left]; intro x h0 h1
        exact absurd ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h1).2) (by decide)
      have hd012 : Disjoint ((B.filter fun x => ∑ i, ℓ i * x i = 0) ∪
          (B.filter fun x => ∑ i, ℓ i * x i = 1)) (B.filter fun x => ∑ i, ℓ i * x i = 2) := by
        rw [Finset.disjoint_left]; intro x h01 h2
        rcases mem_union.mp h01 with h0 | h1
        · exact absurd ((mem_filter.mp h0).2.symm.trans (mem_filter.mp h2).2) (by decide)
        · exact absurd ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2) (by decide)
      have hc := congrArg card hpart
      rw [card_union_of_disjoint hd012, card_union_of_disjoint hd01, hB21] at hc
      exact hc.symm
    have h0 : c0 ≤ 9 := hslice_le ℓ hℓ 0
    have h1 : c1 ≤ 9 := hslice_le ℓ hℓ 1
    have h2 : c2 ≤ 9 := hslice_le ℓ hℓ 2
    have hb0 : c0 = 9 → c1 ≤ 6 ∧ c2 ≤ 6 := fun hc0 =>
      ⟨if hc2 : 3 ≤ c2 then cap_4d_slice_bound B hBCap ℓ (nonzeroVecs_ne_zero hℓ) 0 1 2
         (by decide) (by decide) (by decide) hc0 hc2 else by omega,
       if hc1 : 3 ≤ c1 then cap_4d_slice_bound B hBCap ℓ (nonzeroVecs_ne_zero hℓ) 0 2 1
         (by decide) (by decide) (by decide) hc0 hc1 else by omega⟩
    have hb1 : c1 = 9 → c0 ≤ 6 ∧ c2 ≤ 6 := fun hc1 =>
      ⟨if hc2 : 3 ≤ c2 then cap_4d_slice_bound B hBCap ℓ (nonzeroVecs_ne_zero hℓ) 1 0 2
         (by decide) (by decide) (by decide) hc1 hc2 else by omega,
       if hc0 : 3 ≤ c0 then cap_4d_slice_bound B hBCap ℓ (nonzeroVecs_ne_zero hℓ) 1 2 0
         (by decide) (by decide) (by decide) hc1 hc0 else by omega⟩
    have hb2 : c2 = 9 → c0 ≤ 6 ∧ c1 ≤ 6 := fun hc2 =>
      ⟨if hc1 : 3 ≤ c1 then cap_4d_slice_bound B hBCap ℓ (nonzeroVecs_ne_zero hℓ) 2 0 1
         (by decide) (by decide) (by decide) hc2 hc1 else by omega,
       if hc0 : 3 ≤ c0 then cap_4d_slice_bound B hBCap ℓ (nonzeroVecs_ne_zero hℓ) 2 1 0
         (by decide) (by decide) (by decide) hc2 hc0 else by omega⟩
    have hsum3 : (∑ t : ZMod 3, (B.filter fun x => ∑ i, ℓ i * x i = t).card *
        ((B.filter fun x => ∑ i, ℓ i * x i = t).card - 1)) =
        c0 * (c0 - 1) + c1 * (c1 - 1) + c2 * (c2 - 1) := by
      have : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
      rw [this, sum_insert (by decide), sum_insert (by decide), sum_singleton]
      dsimp [c0, c1, c2]; ring
    rw [hsum3]
    by_cases hc0 : c0 = 9
    · obtain ⟨h1le, h2le⟩ := hb0 hc0
      have hc1eq : c1 = 6 := by omega
      have hc2eq : c2 = 6 := by omega
      rw [hc0, hc1eq, hc2eq]
    · by_cases hc1 : c1 = 9
      · obtain ⟨h0le, h2le⟩ := hb1 hc1
        have hc0eq : c0 = 6 := by omega
        have hc2eq : c2 = 6 := by omega
        rw [hc0eq, hc1, hc2eq]
      · by_cases hc2 : c2 = 9
        · obtain ⟨h0le, h1le⟩ := hb2 hc2
          have hc0eq : c0 = 6 := by omega
          have hc1eq : c1 = 6 := by omega
          rw [hc0eq, hc1eq, hc2]
        · have hc0_5 : 5 ≤ c0 := by omega
          have hc1_5 : 5 ≤ c1 := by omega
          have hc2_5 : 5 ≤ c2 := by omega
          have hq : ∀ x : ℕ, 5 ≤ x → x ≤ 8 → x * (x - 1) + 40 ≤ 12 * x := fun x hx1 hx2 => by
            interval_cases x <;> decide
          have q0 := hq c0 hc0_5 (by omega)
          have q1 := hq c1 hc1_5 (by omega)
          have q2 := hq c2 hc2_5 (by omega)
          omega
  have hsum_le : ∑ ℓ ∈ nonzeroVecs 4, ∑ t : ZMod 3,
      (B.filter fun x => ∑ i, ℓ i * x i = t).card *
        ((B.filter fun x => ∑ i, ℓ i * x i = t).card - 1) ≤ 80 * 132 := by
    calc _ ≤ ∑ _ℓ ∈ nonzeroVecs 4, 132 := sum_le_sum hℓ_bound
      _ = (nonzeroVecs 4).card * 132 := by rw [sum_const, smul_eq_mul]
      _ = 80 * 132 := by rw [nonzeroVecs_card 4]; norm_num
  rw [hmom, hB21] at hsum_le
  omega

