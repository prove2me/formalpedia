-- Prove2me | solution 1 for TestingEstimation.Dense.FF.transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:06:53.352905+00:00
-- url     : https://prove2.me/submissions/c82c2e5c-1d3d-4847-b74f-95b5863730b0

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP
import Theorems.hex_29.hex_e7.Thm_CSPSubsample_claim_A_1

noncomputable section
open TestingEstimation.Dense
section ClassicalPart
attribute [local instance] Classical.propDecidable

namespace G4T

theorem mean_comp_of_fiber {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (π : α → β) (H : ℕ) (hH : ∀ b, (Finset.univ.filter (fun a => π a = b)).card = H)
    (g : β → ℝ) : mean (fun a => g (π a)) = mean g := by
  unfold mean
  have h1 : ∑ a, g (π a) = ∑ b, (H : ℝ) * g b := by
    rw [← Finset.sum_fiberwise Finset.univ π (fun a => g (π a))]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.1 ha).2])]
    simp [hH b]
  have h2 : (Fintype.card α : ℝ) = H * Fintype.card β := by
    have := Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at this
    simp only [hH, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    rw [this]; push_cast; ring
  have hα : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hH0 : (H:ℝ) ≠ 0 := by
    intro h; rw [h2, h, zero_mul] at hα; exact lt_irrefl _ hα
  rw [h1, h2, ← Finset.mul_sum]
  field_simp

theorem fiber_card_eq {α β : Type} [Fintype α] (π : α → β) (b b' : β)
    (e : α ≃ α) (he : ∀ a, π a = b ↔ π (e a) = b') :
    (Finset.univ.filter (fun a => π a = b)).card =
      (Finset.univ.filter (fun a => π a = b')).card := by
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (he a).1 ha
  · intro a _ a' _ h; exact e.injective h
  · intro c hc
    refine ⟨e.symm c, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact (he _).2 (by simpa using hc)

theorem mean_comp_of_symm {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (π : α → β) (hsym : ∀ b b', ∃ e : α ≃ α, ∀ a, π a = b ↔ π (e a) = b')
    (g : β → ℝ) : mean (fun a => g (π a)) = mean g := by
  obtain ⟨b0⟩ := ‹Nonempty β›
  refine mean_comp_of_fiber π (Finset.univ.filter (fun a => π a = b0)).card (fun b => ?_) g
  obtain ⟨e, he⟩ := hsym b b0
  exact fiber_card_eq π b b0 e he

theorem exists_perm_emb {k n : ℕ} (x x' : Fin k ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ (x i) = x' i := by
  let e : {a // a ∈ Set.range x} ≃ {a // a ∈ Set.range x'} :=
    x.toEquivRange.symm.trans x'.toEquivRange
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (x i) ⟨i, rfl⟩]
  have : x.toEquivRange.symm ⟨x i, ⟨i, rfl⟩⟩ = i := by
    apply x.toEquivRange.injective
    rw [Equiv.apply_symm_apply]; rfl
  simp only [e, Equiv.trans_apply, this]
  rfl

theorem mean_comp_emb {k m n : ℕ} (hmn : m ≤ n) (v : Fin k ↪ Fin m)
    (g : (Fin k ↪ Fin n) → ℝ) :
    mean (fun w : Fin m ↪ Fin n => g (v.trans w)) = mean g := by
  have : Nonempty (Fin m ↪ Fin n) := ⟨Fin.castLEEmb hmn⟩
  have : Nonempty (Fin k ↪ Fin n) := ⟨v.trans (Fin.castLEEmb hmn)⟩
  apply mean_comp_of_symm (fun w : Fin m ↪ Fin n => v.trans w)
  intro x x'
  obtain ⟨σ, hσ⟩ := exists_perm_emb x x'
  refine ⟨⟨fun w => w.trans σ.toEmbedding, fun w => w.trans σ.symm.toEmbedding,
    fun w => by ext; simp, fun w => by ext; simp⟩, fun w => ?_⟩
  constructor
  · intro h; ext i; simp [← hσ, ← h]
  · intro h
    have h' : ∀ i, σ (w (v i)) = x' i := fun i => by
      have := congrArg (fun y : Fin k ↪ Fin n => y i) h
      simpa using this
    ext i
    congr 1
    apply σ.injective
    rw [hσ i, ← h' i]
    rfl

theorem tuple_subset_mean {n m : ℕ} (hm : m ≤ n) (F : Finset (Fin n) → ℝ) :
    mean (fun v : Fin m ↪ Fin n => F (Finset.univ.map v)) =
      mean (fun U : {U : Finset (Fin n) // U.card = m} => F U.val) := by
  have : Nonempty (Fin m ↪ Fin n) := ⟨Fin.castLEEmb hm⟩
  have : Nonempty {U : Finset (Fin n) // U.card = m} :=
    ⟨⟨Finset.univ.map (Fin.castLEEmb hm), by simp⟩⟩
  let π : (Fin m ↪ Fin n) → {U : Finset (Fin n) // U.card = m} :=
    fun v => ⟨Finset.univ.map v, by simp⟩
  have := mean_comp_of_symm π ?_ (fun U => F U.val)
  · exact this
  intro U U'

  have hex : ∀ W : {U : Finset (Fin n) // U.card = m}, ∃ x : Fin m ↪ Fin n,
      Finset.univ.map x = W.val := by
    intro W
    let e : Fin m ≃ {a // a ∈ W.val} := (W.val.equivFinOfCardEq W.property).symm
    refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
    ext a; simp only [Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).property
    · intro ha; exact ⟨e.symm ⟨a, ha⟩, by simp⟩
  obtain ⟨x, hx⟩ := hex U
  obtain ⟨x', hx'⟩ := hex U'
  obtain ⟨σ, hσ⟩ := exists_perm_emb x x'
  have hmapσ : ∀ W : Finset (Fin n), (W.map σ.toEmbedding = U'.val ↔ W = U.val) := by
    intro W
    have hU : U.val.map σ.toEmbedding = U'.val := by
      rw [← hx, ← hx', Finset.map_map]
      congr 1; ext i; simp [hσ]
    constructor
    · intro h; rw [← hU] at h; exact Finset.map_injective _ h
    · intro h; rw [h, hU]
  refine ⟨⟨fun w => w.trans σ.toEmbedding, fun w => w.trans σ.symm.toEmbedding,
    fun w => by ext; simp, fun w => by ext; simp⟩, fun w => ?_⟩
  simp only [π, Equiv.coe_fn_mk]
  rw [Subtype.ext_iff, Subtype.ext_iff]
  simp only
  rw [← Finset.map_map, hmapσ]

end G4T
end ClassicalPart

namespace G4T

theorem sum_fun_inj {k n : ℕ} (f : (Fin k ↪ Fin n) → ℝ) :
    ∑ v : Fin k → Fin n, (if h : Function.Injective v then f ⟨v, h⟩ else 0) = ∑ e, f e := by
  rw [← Fintype.sum_subtype_add_sum_subtype (p := Function.Injective)]
  have h2 : ∑ v : {v : Fin k → Fin n // ¬ Function.Injective v},
      (if h : Function.Injective v.val then f ⟨v.val, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero (fun v _ => dif_neg v.property)
  rw [h2, add_zero]
  have h1 : ∀ v : {v : Fin k → Fin n // Function.Injective v},
      (if h : Function.Injective v.val then f ⟨v.val, h⟩ else 0) =
        f (Equiv.subtypeInjectiveEquivEmbedding _ _ v) := fun v => by
    rw [dif_pos v.property]; rfl
  rw [Finset.sum_congr rfl (fun v _ => h1 v)]
  exact Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding _ _) _ _
    (fun _ => rfl)

theorem score_enum {n k m : ℕ} {A : Type} (I : DenseCSP n k A) (U : Finset (Fin n))
    (eU : Fin m ≃ {u // u ∈ U}) (zU : {u // u ∈ U} → A) :
    cspScore I U zU = (∑ v : Fin k ↪ Fin m,
      I.payoff (v.trans (eU.toEmbedding.trans (Function.Embedding.subtype _)))
        (fun i => zU (eU (v i)))) / (m:ℝ)^k := by
  unfold cspScore
  have hc : U.card = m := by
    have := Fintype.card_congr eU; simpa using this.symm
  rw [hc]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl _) eU) _ _ (fun v => ?_)
  congr 1

def embEnum {m n : ℕ} (w : Fin m ↪ Fin n) : Fin m ≃ {u // u ∈ Finset.univ.map w} :=
  Equiv.ofBijective (fun i => ⟨w i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun i j h => w.injective (congrArg Subtype.val h), fun u => by
      obtain ⟨i, -, hi⟩ := Finset.mem_map.1 u.property
      exact ⟨i, Subtype.ext hi⟩⟩

theorem embEnum_trans {m n : ℕ} (w : Fin m ↪ Fin n) :
    (embEnum w).toEmbedding.trans (Function.Embedding.subtype _) = w := by
  ext i; rfl

theorem score_image {n k m : ℕ} {A : Type} (I : DenseCSP n k A) (w : Fin m ↪ Fin n)
    (zU : {u // u ∈ Finset.univ.map w} → A) :
    cspScore I (Finset.univ.map w) zU = (∑ v : Fin k ↪ Fin m,
      I.payoff (v.trans w) (fun i => zU (embEnum w (v i)))) / (m:ℝ)^k := by
  rw [score_enum I _ (embEnum w) zU, embEnum_trans]

theorem score_univ {n k : ℕ} {A : Type} (I : DenseCSP n k A) (z : Fin n → A) :
    cspScore I Finset.univ (fun u => z u.val) =
      (∑ x : Fin k ↪ Fin n, I.payoff x (z ∘ x)) / (n:ℝ)^k := by
  rw [score_enum I _ (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm]
  congr 1

theorem mean_sum_div {α ι : Type} [Fintype α] [Fintype ι] (h : ι → α → ℝ) (c : ℝ) :
    mean (fun a => (∑ i, h i a) / c) = (∑ i, mean (h i)) / c := by
  unfold mean
  simp only [Finset.sum_div, div_div]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem mean_image_score {n k m : ℕ} {A : Type} (I : DenseCSP n k A) (hmn : m ≤ n)
    (z : Fin n → A) :
    mean (fun w : Fin m ↪ Fin n => cspScore I (Finset.univ.map w) (fun u => z u.val)) =
      (m.descFactorial k : ℝ) / (m:ℝ)^k *
        mean (fun x : Fin k ↪ Fin n => I.payoff x (z ∘ x)) := by
  have h1 : ∀ w : Fin m ↪ Fin n, cspScore I (Finset.univ.map w) (fun u => z u.val) =
      (∑ v : Fin k ↪ Fin m, I.payoff (v.trans w) (z ∘ (v.trans w))) / (m:ℝ)^k := by
    intro w; rw [score_image]; rfl
  simp only [h1]
  refine (mean_sum_div _ _).trans ?_
  rw [Finset.sum_congr rfl (fun v _ => mean_comp_emb hmn v
    (fun x : Fin k ↪ Fin n => I.payoff x (z ∘ x)))]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq]
  simp only [Fintype.card_fin, nsmul_eq_mul]
  ring

theorem mean_bounds {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ)
    (h : ∀ a, 0 ≤ f a ∧ f a ≤ 1) : 0 ≤ mean f ∧ mean f ≤ 1 := by
  unfold mean
  have hc : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun a _ => (h a).1)) hc.le
  · rw [div_le_one hc]
    calc _ ≤ ∑ _a : α, (1:ℝ) := Finset.sum_le_sum (fun a _ => (h a).2)
      _ = _ := by simp

end G4T

namespace G4T

theorem mean_bounds' {α : Type} [Fintype α] (f : α → ℝ)
    (h : ∀ a, 0 ≤ f a ∧ f a ≤ 1) : 0 ≤ mean f ∧ mean f ≤ 1 := by
  unfold mean
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun a _ => (h a).1)) (Nat.cast_nonneg _)
  · apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    calc _ ≤ ∑ _a : α, (1:ℝ) := Finset.sum_le_sum (fun a _ => (h a).2)
      _ = _ := by simp

theorem score_univ_mean {n k : ℕ} {A : Type} (I : DenseCSP n k A) (z : Fin n → A) :
    cspScore I Finset.univ (fun u => z u.val) =
      (n.descFactorial k : ℝ) / (n:ℝ)^k * mean (fun x : Fin k ↪ Fin n => I.payoff x (z ∘ x)) := by
  rw [score_univ]
  unfold mean
  rw [Fintype.card_embedding_eq]
  simp only [Fintype.card_fin]
  rcases Nat.eq_zero_or_pos (n.descFactorial k) with h0 | hpos
  · have : IsEmpty (Fin k ↪ Fin n) := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_embedding_eq]; simpa using h0
    simp [h0]
  · have : (n.descFactorial k : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp

theorem mean_mono' {α : Type} [Fintype α] (f g : α → ℝ) (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

end G4T

open G4T in
theorem solution {n k : ℕ} {A : Type} [Fintype A] [Nonempty A] (I : DenseCSP n k A)
    (hI : PayoffsIn01 I) (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    let P : (Fin k → Fin n) → (Fin k → A) → ℝ := fun v ζ =>
      if h : Function.Injective v then I.payoff ⟨v, h⟩ ζ else 0
    (∀ U : Finset (Fin n), IsGreatest (Set.range (cspScore I U)) (cspValue I U)) ∧
    (∀ φ : Fin n → A, mean (fun v : Fin k → Fin n => P v (φ ∘ v)) ≤ optimum I) ∧
    optimum I - (k:ℝ) ^ 2 / m ≤ sampleValue I m ∧
    (∃ ψ : (Fin m → Fin n) → Fin m → A,
      |sampleValue I m - mean (fun u : Fin m → Fin n =>
          mean (fun i : Fin k → Fin m => P (u ∘ i) (ψ u ∘ i)))| ≤ (m:ℝ) ^ 2 / n) ∧
    (k = 1 → sampleValue I m = optimum I) := by
  intro P

  have hatt : ∀ U : Finset (Fin n), IsGreatest (Set.range (cspScore I U)) (cspValue I U) := by
    intro U
    obtain ⟨z0, hz0⟩ := Finite.exists_max (cspScore I U)
    have hG : IsGreatest (Set.range (cspScore I U)) (cspScore I U z0) :=
      ⟨⟨z0, rfl⟩, by rintro _ ⟨z, rfl⟩; exact hz0 z⟩
    unfold cspValue; rw [hG.csSup_eq]; exact hG

  have hP_sum : ∀ φ : Fin n → A, ∑ v : Fin k → Fin n, P v (φ ∘ v) =
      ∑ x : Fin k ↪ Fin n, I.payoff x (φ ∘ x) := by
    intro φ
    rw [← sum_fun_inj (k := k) (n := n) (fun x => I.payoff x (φ ∘ x))]
    rfl
  have hmeanP : ∀ φ : Fin n → A, mean (fun v : Fin k → Fin n => P v (φ ∘ v)) =
      cspScore I Finset.univ (fun u => φ u.val) := by
    intro φ
    unfold mean
    rw [hP_sum, score_univ]
    simp
  have h2 : ∀ φ : Fin n → A, mean (fun v : Fin k → Fin n => P v (φ ∘ v)) ≤ optimum I := by
    intro φ; rw [hmeanP]; exact (hatt Finset.univ).2 ⟨_, rfl⟩

  have hsV : sampleValue I m = mean (fun w : Fin m ↪ Fin n => cspValue I (Finset.univ.map w)) := by
    unfold sampleValue
    exact (tuple_subset_mean hmn (fun U => cspValue I U)).symm
  have hpayb : ∀ x ζ, 0 ≤ I.payoff x ζ ∧ I.payoff x ζ ≤ 1 := hI

  have h3 : optimum I - (k:ℝ) ^ 2 / m ≤ sampleValue I m := by
    obtain ⟨⟨zs, hzs⟩, -⟩ := hatt Finset.univ
    set z : Fin n → A := fun u => zs ⟨u, Finset.mem_univ u⟩ with hz
    have hzs' : cspScore I Finset.univ (fun u => z u.val) = optimum I := by
      unfold optimum; rw [← hzs]
    set G := mean (fun x : Fin k ↪ Fin n => I.payoff x (z ∘ x)) with hG
    have hG01 := mean_bounds' (fun x : Fin k ↪ Fin n => I.payoff x (z ∘ x)) (fun x => hpayb _ _)
    have hOPT : optimum I = (n.descFactorial k : ℝ) / (n:ℝ)^k * G := by
      rw [← hzs', score_univ_mean]
    have hsVge : (m.descFactorial k : ℝ) / (m:ℝ)^k * G ≤ sampleValue I m := by
      rw [hsV, ← mean_image_score I hmn z]
      exact mean_mono' _ _ (fun w => (hatt _).2 ⟨_, rfl⟩)
    have hnp : (0:ℝ) < (n:ℝ)^k := by
      have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity
    have hmp : (0:ℝ) < (m:ℝ)^k := by
      have : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      positivity
    have hrn : (n.descFactorial k : ℝ) / (n:ℝ)^k ≤ 1 := by
      rw [div_le_one hnp]; exact_mod_cast Nat.descFactorial_le_pow n k
    have hrn0 : 0 ≤ (n.descFactorial k : ℝ) / (n:ℝ)^k := by positivity
    have hOPTle : optimum I ≤ G := by
      rw [hOPT]; nlinarith [hG01.1]
    have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · subst hk0
      simp only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, div_one, one_mul] at hsVge
      simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, sub_zero]
      linarith
    by_cases hkm : k ≤ m
    · obtain ⟨hA1, -⟩ := CSPSubsample.claim_A_1 k m hk1 hkm
      have hkm2 : 0 ≤ (k:ℝ)^2 / m := by positivity
      nlinarith [hG01.1, hG01.2]
    · have h0 : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
      rw [h0] at hsVge
      simp only [CharP.cast_eq_zero, zero_div, zero_mul] at hsVge
      have : (1:ℝ) ≤ (k:ℝ)^2 / m := by
        rw [le_div_iff₀ hmpos]
        have : (m:ℝ) + 1 ≤ k := by exact_mod_cast (show m + 1 ≤ k by omega)
        nlinarith
      linarith [hG01.2]

  have hex : ∀ U : Finset (Fin n), ∃ z, cspScore I U z = cspValue I U := fun U => (hatt U).1
  choose zopt hzopt using hex

  have h4 : ∃ ψ : (Fin m → Fin n) → Fin m → A,
      |sampleValue I m - mean (fun u : Fin m → Fin n =>
          mean (fun i : Fin k → Fin m => P (u ∘ i) (ψ u ∘ i)))| ≤ (m:ℝ) ^ 2 / n := by
    let ψ : (Fin m → Fin n) → Fin m → A := fun u =>
      if h : Function.Injective u then
        (fun j => zopt (Finset.univ.map ⟨u, h⟩) (embEnum ⟨u, h⟩ j))
      else (fun _ => Classical.arbitrary A)
    refine ⟨ψ, ?_⟩
    set R : (Fin m → Fin n) → ℝ := fun u =>
      mean (fun i : Fin k → Fin m => P (u ∘ i) (ψ u ∘ i)) with hRdef
    have hR01 : ∀ u, 0 ≤ R u ∧ R u ≤ 1 := fun u =>
      mean_bounds' _ (fun i => by
        simp only [P]; split_ifs
        · exact hpayb _ _
        · exact ⟨le_refl _, zero_le_one⟩)

    have hRinj : ∀ w : Fin m ↪ Fin n, R w = cspValue I (Finset.univ.map w) := by
      intro w
      have hwinj : Function.Injective (w : Fin m → Fin n) := w.injective
      have hψ : ψ w = fun j => zopt (Finset.univ.map w) (embEnum w j) := by
        simp only [ψ, dif_pos hwinj]; rfl
      rw [← hzopt, score_image]
      simp only [hRdef]
      unfold mean
      rw [Fintype.card_fun]
      simp only [Fintype.card_fin, Nat.cast_pow]
      congr 1
      rw [← sum_fun_inj (k := k) (n := m)
        (fun v => I.payoff (v.trans w) (fun i => zopt (Finset.univ.map w) (embEnum w (v i))))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : Function.Injective i
      · have hwi : Function.Injective (⇑w ∘ i) := w.injective.comp hi
        simp only [P, dif_pos hwi, dif_pos hi, hψ]
        rfl
      · have hwi : ¬ Function.Injective (⇑w ∘ i) := fun h => hi (h.of_comp)
        simp only [P, dif_neg hwi, dif_neg hi]

    have hsplit : ∑ u : Fin m → Fin n, R u =
        ∑ u : Fin m → Fin n, (if h : Function.Injective u then cspValue I (Finset.univ.map ⟨u, h⟩) else 0)
        + ∑ u : Fin m → Fin n, (if Function.Injective u then 0 else R u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases h : Function.Injective u
      · rw [dif_pos h, if_pos h, add_zero]; exact hRinj ⟨u, h⟩
      · rw [dif_neg h, if_neg h, zero_add]
    rw [sum_fun_inj (k := m) (n := n) (fun w => cspValue I (Finset.univ.map w))] at hsplit
    set S := ∑ w : Fin m ↪ Fin n, cspValue I (Finset.univ.map w) with hS
    set Rn := ∑ u : Fin m → Fin n, (if Function.Injective u then 0 else R u) with hRn
    set a : ℝ := (n.descFactorial m : ℝ) with ha
    set N : ℝ := (n:ℝ)^m with hN
    have hcardinj : ∑ u : Fin m → Fin n, (if h : Function.Injective u then (1:ℝ) else 0) = a := by
      rw [sum_fun_inj (k := m) (n := n) (fun _ => (1:ℝ))]
      simp [Fintype.card_embedding_eq, ha]
    have hRn0 : 0 ≤ Rn := Finset.sum_nonneg (fun u _ => by split_ifs; exacts [le_refl _, (hR01 u).1])
    have hRn1 : Rn ≤ N - a := by
      have : Rn ≤ ∑ u : Fin m → Fin n, (if Function.Injective u then (0:ℝ) else 1) :=
        Finset.sum_le_sum (fun u _ => by split_ifs; exacts [le_refl _, (hR01 u).2])
      have h2' : ∑ u : Fin m → Fin n, (if Function.Injective u then (0:ℝ) else 1) = N - a := by
        rw [← hcardinj]
        have : ∑ u : Fin m → Fin n, (1:ℝ) = N := by simp [hN]
        rw [← this, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases h : Function.Injective u
        · rw [if_pos h, dif_pos h]; ring
        · rw [if_neg h, dif_neg h]; ring
      linarith
    have hV01 : ∀ w : Fin m ↪ Fin n, 0 ≤ cspValue I (Finset.univ.map w) ∧
        cspValue I (Finset.univ.map w) ≤ 1 := fun w => by rw [← hRinj]; exact hR01 w
    have hapos : 0 < a := by
      rw [ha]; exact_mod_cast Nat.descFactorial_pos.2 hmn
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun w _ => (hV01 w).1)
    have hS1 : S ≤ a := by
      calc S ≤ ∑ _w : Fin m ↪ Fin n, (1:ℝ) := Finset.sum_le_sum (fun w _ => (hV01 w).2)
        _ = a := by simp [Fintype.card_embedding_eq, ha]
    have hsVa : sampleValue I m = S / a := by
      rw [hsV]; unfold mean; rw [Fintype.card_embedding_eq]; simp [ha, hS]
    have hmeanR : mean R = (S + Rn) / N := by
      unfold mean; rw [hsplit, Fintype.card_fun]; simp [hN]
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hNpos : 0 < N := by rw [hN]; positivity
    have haN : a ≤ N := by rw [ha, hN]; exact_mod_cast Nat.descFactorial_le_pow n m
    obtain ⟨hA1, -⟩ := CSPSubsample.claim_A_1 m n hm hmn
    have hδ : (N - a) / N ≤ (m:ℝ)^2 / n := by
      have : 1 - (m:ℝ)^2 / n ≤ a / N := hA1
      have e : (N - a) / N = 1 - a / N := by field_simp
      rw [e]; linarith
    show |sampleValue I m - mean R| ≤ (m:ℝ)^2 / n
    rw [hsVa, hmeanR]
    have hx0 : 0 ≤ S / a := div_nonneg hS0 hapos.le
    have hx1 : S / a ≤ 1 := (div_le_one hapos).2 hS1
    have key1 : S / a - (S + Rn) / N = S / a * ((N - a) / N) - Rn / N := by
      field_simp; ring
    have hy : Rn / N ≤ (N - a) / N := div_le_div_of_nonneg_right hRn1 hNpos.le
    have hy0 : 0 ≤ Rn / N := div_nonneg hRn0 hNpos.le
    have hd0 : 0 ≤ (N - a) / N := div_nonneg (by linarith) hNpos.le
    rw [key1, abs_le]
    constructor <;> nlinarith

  have h5 : k = 1 → sampleValue I m = optimum I := by
    intro hk1
    subst hk1
    let e : Fin n → (Fin 1 ↪ Fin n) := fun u => ⟨fun _ => u, fun i j _ => Subsingleton.elim i j⟩
    have hφ : ∀ u : Fin n, ∃ a : A, ∀ b : A,
        I.payoff (e u) (fun _ => b) ≤ I.payoff (e u) (fun _ => a) := fun u => by
      obtain ⟨a, ha⟩ := Finite.exists_max (fun b : A => I.payoff (e u) (fun _ => b))
      exact ⟨a, ha⟩
    choose φ hφ using hφ
    have hbest : ∀ (U : Finset (Fin n)) (z : {u // u ∈ U} → A),
        cspScore I U z ≤ cspScore I U (fun u => φ u.val) := by
      intro U z
      unfold cspScore
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine Finset.sum_le_sum (fun v _ => ?_)
      have hv : v.trans ⟨Subtype.val, Subtype.val_injective⟩ = e (v 0).val := by
        ext i; rw [Subsingleton.elim i 0]; rfl
      have hz1 : (fun i => z (v i)) = fun _ => z (v 0) := by
        funext i; rw [Subsingleton.elim i 0]
      have hz2 : (fun i => φ (v i).val) = fun _ => φ (v 0).val := by
        funext i; rw [Subsingleton.elim i 0]
      rw [hv, hz1, hz2]
      exact hφ _ _
    have hval : ∀ U : Finset (Fin n), cspValue I U = cspScore I U (fun u => φ u.val) := by
      intro U
      apply le_antisymm
      · rw [← hzopt U]; exact hbest U _
      · exact (hatt U).2 ⟨_, rfl⟩
    rw [hsV]
    simp only [hval]
    unfold optimum
    rw [hval, mean_image_score I hmn φ, score_univ_mean]
    have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [Nat.descFactorial_one, pow_one]
    rw [div_self hm0, div_self hn0]
  exact ⟨hatt, h2, h3, h4, h5⟩
