-- Prove2me | solution 1 for BeatingGV42.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:15:07.921456+00:00
-- url     : https://prove2.me/submissions/b1f80217-0094-4970-ae15-854957cbff94

import Mathlib
import Definitions.hex_55.hex_74.Def_BeatingGV42_MinDistAtLeast
import Definitions.hex_f9.hex_a4.Def_BeatingGV42_truncWE

section
set_option autoImplicit false

namespace BeatingGV42.Dev.A

lemma card_filter_subset {α : Type*} [Fintype α] [DecidableEq α] (q : ℕ) (T : Finset α)
    (hT : T.card ≤ q) :
    ((Finset.univ.powersetCard q).filter fun A : Finset α => T ⊆ A).card =
      (Fintype.card α - T.card).choose (q - T.card) := by
  have : (Fintype.card α - T.card) = (Finset.univ \ T).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  rw [this, ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun A _ => A \ T) (fun B _ => B ∪ T) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _), ?_⟩
    rw [Finset.card_sdiff_of_subset hA.2, hA.1.2]
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    have hd : Disjoint B T := Finset.disjoint_of_subset_left hB.1 Finset.sdiff_disjoint
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hd, hB.2]
    omega
  · intro A hA
    rw [Finset.mem_filter] at hA
    exact Finset.sdiff_union_of_subset hA.2
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    have hd : Disjoint B T := Finset.disjoint_of_subset_left hB.1 Finset.sdiff_disjoint
    exact Finset.union_sdiff_cancel_right hd

end BeatingGV42.Dev.A

namespace BeatingGV42

theorem chk_lemma_4_1 {k : Type*} [Field k] [Finite k] {N : ℕ} (q : ℕ) (hq : 2 ≤ q)
    (hqQ : q ≤ Nat.card k) (C₁ : Submodule k (Fin N → k)) (d : ℕ) (hd : 1 ≤ d)
    (hdN : d ≤ N + 1) (hW : truncWE q C₁ d ≤ 1) :
    ∃ C₂ : Finset (Fin N → Fin q), MinDistAtLeast C₂ d ∧
      (1 / 2 : ℝ) * (Nat.card C₁ : ℝ) * ((q : ℝ) / (Nat.card k : ℝ)) ^ N ≤ (C₂.card : ℝ) := by
  classical
  have : Fintype k := Fintype.ofFinite k
  have : Fintype C₁ := Fintype.ofFinite C₁
  set Q := Nat.card k with hQ
  have hQc : Fintype.card k = Q := by rw [hQ, Nat.card_eq_fintype_card]
  have hQ2 : 2 ≤ Q := le_trans hq hqQ
  set M : ℕ := (Q - 1).choose (q - 1) with hM
  set M2 : ℕ := (Q - 2).choose (q - 2) with hM2
  set c0 : ℕ := Q.choose q with hc0
  have hc0pos : 0 < c0 := Nat.choose_pos hqQ
  have hMpos : 0 < M := Nat.choose_pos (by omega)
  have hQr : (0:ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hMc : (M:ℝ) = c0 * q / Q := by
    have h := Nat.add_one_mul_choose_eq (Q - 1) (q - 1)
    rw [show Q - 1 + 1 = Q by omega, show q - 1 + 1 = q by omega] at h
    rw [eq_div_iff hQr.ne', mul_comm]
    exact_mod_cast h
  set ρ : ℝ := ((q:ℝ) - 1) / ((Q:ℝ) - 1) with hρ
  have hQ1 : (0:ℝ) < (Q:ℝ) - 1 := by
    have : (2:ℝ) ≤ Q := by exact_mod_cast hQ2
    linarith
  have hM2c : (M2:ℝ) = M * ρ := by
    have h := Nat.add_one_mul_choose_eq (Q - 2) (q - 2)
    rw [show Q - 2 + 1 = Q - 1 by omega, show q - 2 + 1 = q - 1 by omega] at h
    have h' : ((Q:ℝ) - 1) * M2 = M * ((q:ℝ) - 1) := by
      have e1 : ((Q - 1 : ℕ) : ℝ) = (Q:ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have e2 : ((q - 1 : ℕ) : ℝ) = (q:ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [← e1, ← e2]
      exact_mod_cast h
    rw [hρ]
    field_simp
    linear_combination h'
  set fam : Finset (Finset k) := Finset.univ.powersetCard q with hfam
  have hfamc : fam.card = c0 := by
    rw [hfam, Finset.card_powersetCard, Finset.card_univ, hQc]
  set Ω : Finset (Fin N → Finset k) := Fintype.piFinset fun _ => fam with hΩ
  have hΩc : Ω.card = c0 ^ N := by
    rw [hΩ, Fintype.card_piFinset]
    simp [hfamc]
  have count : ∀ T : Fin N → Finset k, (∀ i, (T i).card ≤ q) →
      (Ω.filter fun S => ∀ i, T i ⊆ S i).card = ∏ i, (Q - (T i).card).choose (q - (T i).card) := by
    intro T hT
    have : (Ω.filter fun S => ∀ i, T i ⊆ S i) =
        Fintype.piFinset fun i => fam.filter fun A => T i ⊆ A := by
      ext S
      simp only [hΩ, Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
    rw [this, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hfam, BeatingGV42.Dev.A.card_filter_subset q (T i) (hT i), hQc]
  have count1 : ∀ x : Fin N → k, (Ω.filter fun S => ∀ i, x i ∈ S i).card = M ^ N := by
    intro x
    have h := count (fun i => {x i}) (fun i => by simp; omega)
    simp only [Finset.singleton_subset_iff, Finset.card_singleton] at h
    rw [h]
    simp [hM]
  have count2 : ∀ x y : Fin N → k, ((Ω.filter fun S => (∀ i, x i ∈ S i) ∧ ∀ i, y i ∈ S i).card : ℝ)
      = (M:ℝ) ^ N * ρ ^ hammingDist x y := by
    intro x y
    have h := count (fun i => {x i, y i}) (fun i => le_trans Finset.card_le_two hq)
    have e : (Ω.filter fun S => (∀ i, x i ∈ S i) ∧ ∀ i, y i ∈ S i) =
        Ω.filter fun S => ∀ i, {x i, y i} ⊆ S i := by
      refine Finset.filter_congr fun S _ => ?_
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, forall_and]
    rw [e, h, Nat.cast_prod]
    have : ∀ i, (((Q - ({x i, y i} : Finset k).card).choose (q - ({x i, y i} : Finset k).card) : ℕ) : ℝ)
        = (M:ℝ) * (if x i ≠ y i then ρ else 1) := by
      intro i
      by_cases hxy : x i = y i
      · simp [hxy, hM]
      · rw [Finset.card_pair hxy, if_pos hxy, ← hM2, hM2c]
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]
    rfl
  -- the pairs of close codewords
  set B : Finset (C₁ × C₁) := Finset.univ.filter fun p =>
    0 < hammingDist (p.1 : Fin N → k) p.2 ∧ hammingDist (p.1 : Fin N → k) p.2 < d with hB
  have hBsum : ∑ p ∈ B, ρ ^ hammingDist (p.1 : Fin N → k) p.2 =
      (Fintype.card C₁ : ℝ) * truncWE q C₁ d := by
    have hinner : ∀ x : C₁, (∑ y : C₁, if 0 < hammingDist (x : Fin N → k) y ∧
        hammingDist (x : Fin N → k) y < d then ρ ^ hammingDist (x : Fin N → k) y else 0)
        = truncWE q C₁ d := by
      intro x
      have hd' : ∀ y : C₁, hammingDist (x : Fin N → k) y = hammingNorm ((-x + y : C₁) : Fin N → k) := by
        intro y
        rw [hammingDist_eq_hammingNorm]
        rfl
      simp only [hd']
      refine (Equiv.sum_comp (Equiv.addLeft (-x)) (fun z : C₁ => if 0 < hammingNorm (z : Fin N → k) ∧
        hammingNorm (z : Fin N → k) < d then ρ ^ hammingNorm (z : Fin N → k) else 0)).trans ?_
      unfold truncWE
      rw [← Finset.sum_filter]
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Ico 1 d)
        (g := fun z : C₁ => hammingNorm (z : Fin N → k))]
      · refine Finset.sum_congr rfl fun w hw => ?_
        rw [Finset.mem_Ico] at hw
        rw [Finset.sum_congr rfl (g := fun _ => ρ ^ w), Finset.sum_const, nsmul_eq_mul]
        · congr 2
          unfold weightDist
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
          congr 1
          refine Finset.filter_congr fun z _ => ?_
          omega
        · intro z hz
          rw [(Finset.mem_filter.mp hz).2]
      · intro z hz
        have := (Finset.mem_filter.mp hz).2
        rw [Finset.mem_Ico]
        omega
    rw [hB, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [hinner]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  -- vertex and edge sets
  let e := Fintype.equivFin C₁
  let V : (Fin N → Finset k) → Finset C₁ := fun S =>
    Finset.univ.filter fun c => ∀ i, (c : Fin N → k) i ∈ S i
  let E : (Fin N → Finset k) → Finset (C₁ × C₁) := fun S =>
    B.filter fun p => p.1 ∈ V S ∧ p.2 ∈ V S
  have hsumV : ∑ S ∈ Ω, ((V S).card : ℝ) = (Fintype.card C₁ : ℝ) * (M:ℝ) ^ N := by
    have : ∑ S ∈ Ω, (V S).card = Fintype.card C₁ * M ^ N := by
      have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := Ω) (t := (Finset.univ : Finset C₁))
        (fun (S : Fin N → Finset k) (c : C₁) => ∀ i, (c : Fin N → k) i ∈ S i)
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
      rw [h]
      simp only [count1]
      simp
    exact_mod_cast this
  have hsumE : ∑ S ∈ Ω, ((E S).card : ℝ) = (M:ℝ) ^ N * ((Fintype.card C₁ : ℝ) * truncWE q C₁ d) := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Ω) (t := B)
      (fun (S : Fin N → Finset k) (p : C₁ × C₁) => p.1 ∈ V S ∧ p.2 ∈ V S)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    have h' : ∑ S ∈ Ω, ((E S).card : ℝ) =
        ∑ p ∈ B, ((Ω.filter fun S => p.1 ∈ V S ∧ p.2 ∈ V S).card : ℝ) := by
      exact_mod_cast h
    rw [h', ← hBsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← count2]
    congr 2
    refine Finset.filter_congr fun S _ => ?_
    simp [V]
  have havg : ∃ S ∈ Ω, (1/2:ℝ) * (Fintype.card C₁ : ℝ) * ((q:ℝ) / Q) ^ N ≤
      ((V S).card : ℝ) - ((E S).card : ℝ) / 2 := by
    apply Finset.exists_le_of_sum_le
    · rw [← Finset.card_pos, hΩc]
      exact pow_pos hc0pos N
    rw [Finset.sum_const, nsmul_eq_mul, hΩc, Finset.sum_sub_distrib, ← Finset.sum_div, hsumV, hsumE]
    have hid : ((c0 ^ N : ℕ) : ℝ) * ((q:ℝ) / Q) ^ N = (M:ℝ) ^ N := by
      rw [Nat.cast_pow, ← mul_pow, hMc, mul_div_assoc]
    have hnn : (0:ℝ) ≤ (M:ℝ) ^ N * (Fintype.card C₁ : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hW hnn
    calc ((c0 ^ N : ℕ) : ℝ) * (1 / 2 * (Fintype.card C₁ : ℝ) * ((q:ℝ) / Q) ^ N)
        = 1 / 2 * (Fintype.card C₁ : ℝ) * (((c0 ^ N : ℕ) : ℝ) * ((q:ℝ) / Q) ^ N) := by ring
      _ = 1 / 2 * (Fintype.card C₁ : ℝ) * (M:ℝ) ^ N := by rw [hid]
      _ ≤ _ := by nlinarith
  obtain ⟨S, hSΩ, hS⟩ := havg
  have hScard : ∀ i, (S i).card = q := by
    intro i
    have := Fintype.mem_piFinset.mp hSΩ i
    exact (Finset.mem_powersetCard.mp this).2
  -- expurgation
  set D : Finset (C₁ × C₁) := (E S).filter fun p => e p.2 < e p.1 with hD
  have hDE : 2 * D.card ≤ (E S).card := by
    have hsw : D.image Prod.swap ⊆ (E S).filter fun p => ¬ e p.2 < e p.1 := by
      intro p hp
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
      rw [hD, Finset.mem_filter] at hab
      obtain ⟨hE, hlt⟩ := hab
      rw [Finset.mem_filter]
      refine ⟨?_, not_lt.mpr (le_of_lt hlt)⟩
      simp only [E, hB, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap_prod_mk] at hE ⊢
      rw [hammingDist_comm]
      exact ⟨hE.1, hE.2.2, hE.2.1⟩
    have h1 := Finset.card_le_card hsw
    rw [Finset.card_image_of_injective _ Prod.swap_injective] at h1
    have h2 := Finset.card_filter_add_card_filter_not (s := E S) (fun p => e p.2 < e p.1)
    rw [← hD] at h2
    omega
  set C'' : Finset C₁ := V S \ D.image Prod.fst with hC''
  have hcard : (1/2:ℝ) * (Fintype.card C₁ : ℝ) * ((q:ℝ) / Q) ^ N ≤ (C''.card : ℝ) := by
    have h1 : (V S).card ≤ C''.card + D.card := by
      have h2 := Finset.card_le_card_sdiff_add_card (s := V S) (t := D.image Prod.fst)
      have h3 := Finset.card_image_le (s := D) (f := Prod.fst)
      rw [← hC''] at h2
      omega
    have h1' : ((V S).card : ℝ) ≤ C''.card + D.card := by exact_mod_cast h1
    have h2' : 2 * (D.card : ℝ) ≤ (E S).card := by exact_mod_cast hDE
    linarith
  have hqpos : 0 < q := by omega
  let φ : C₁ → (Fin N → Fin q) := fun c i =>
    if h : (c : Fin N → k) i ∈ S i then (S i).equivFinOfCardEq (hScard i) ⟨_, h⟩ else ⟨0, hqpos⟩
  have hmemV : ∀ c ∈ C'', ∀ i, (c : Fin N → k) i ∈ S i := by
    intro c hc
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).2
  have hdist : ∀ x ∈ C'', ∀ y ∈ C'', hammingDist (φ x) (φ y) = hammingDist (x : Fin N → k) y := by
    intro x hx y hy
    unfold hammingDist
    congr 1
    refine Finset.filter_congr fun i _ => ?_
    simp only [φ, dif_pos (hmemV x hx i), dif_pos (hmemV y hy i), ne_eq,
      EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
  have hinj : Set.InjOn φ C'' := by
    intro x hx y hy hxy
    have h := hdist x hx y hy
    rw [hxy, hammingDist_self] at h
    exact Subtype.ext (hammingDist_eq_zero.mp h.symm)
  refine ⟨C''.image φ, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxy : x ≠ y := fun h => hab (by rw [h])
    rw [hdist x hx y hy]
    have : d ≤ hammingDist (x : Fin N → k) y := by
      by_contra hlt
      have hpos : 0 < hammingDist (x : Fin N → k) y :=
        hammingDist_pos.mpr fun h => hxy (Subtype.ext h)
      have key : ∀ a ∈ C'', ∀ b ∈ C'', e b < e a →
          0 < hammingDist (a : Fin N → k) b → hammingDist (a : Fin N → k) b < d → False := by
        intro a ha b hb hlt' h0 h1
        refine (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩)
        rw [hD, Finset.mem_filter]
        refine ⟨?_, hlt'⟩
        simp only [E, hB, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨h0, h1⟩, (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp hb).1⟩
      rcases lt_trichotomy (e x) (e y) with h | h | h
      · exact key y hy x hx h (by rwa [hammingDist_comm]) (by rw [hammingDist_comm]; omega)
      · exact hxy (e.injective h)
      · exact key x hx y hy h hpos (by omega)
    exact_mod_cast this
  · rw [Finset.card_image_of_injOn hinj, Nat.card_eq_fintype_card]
    exact hcard

end BeatingGV42
end

theorem solution : type_of% @BeatingGV42.chk_lemma_4_1 := @BeatingGV42.chk_lemma_4_1
