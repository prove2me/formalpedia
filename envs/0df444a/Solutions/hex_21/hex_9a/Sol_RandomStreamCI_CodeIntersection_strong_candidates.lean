-- Prove2me | solution 1 for RandomStreamCI.CodeIntersection.strong_candidates
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:25:30.516875+00:00
-- url     : https://prove2.me/submissions/0a1450c7-4dc9-42e5-b2ee-44915e150537

import Definitions.hex_d8.hex_3d.Def_RandomStreamCI_CodeIntersection_Stream
import Theorems.hex_17.hex_3a.Thm_RandomStreamCI_CodeIntersection_density_restoring_partition
import Theorems.hex_46.hex_d0.Thm_RandomStreamCI_CodeIntersection_small_fixed_core

noncomputable section

open RandomStreamCI.CodeIntersection
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace P2M_L16

lemma sum_univ_congr_inst {α : Type*} (i1 i2 : Fintype α) (f : α → ℝ) :
    @Finset.sum α ℝ _ (@Finset.univ α i1) f = @Finset.sum α ℝ _ (@Finset.univ α i2) f := by
  rw [Subsingleton.elim i1 i2]

lemma two_rpow_neg_lt (η b : ℝ) (hη : 0 < η) (hb : log₂ (1 / η) < b) : (2:ℝ) ^ (-b) < η := by
  have h1 : (2:ℝ) ^ (-b) < (2:ℝ) ^ (-(log₂ (1 / η))) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h2 : (2:ℝ) ^ (-(log₂ (1 / η))) = η := by
    unfold log₂
    rw [one_div, Real.logb_inv, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hη]
  linarith

lemma le_of_minEntropy {α : Type*} {inst : Fintype α} (f : α → ℝ) (b : ℝ)
    (hb : b ≤ @minEntropy α inst f) (y : α) : f y ≤ (2:ℝ) ^ (-b) := by
  by_cases hy : 0 < f y
  · have h1 : @minEntropy α inst f ≤ log₂ (1 / f y) := by
      unfold minEntropy
      apply csInf_le
      · apply Set.Finite.bddBelow
        apply (Set.finite_range (fun z => log₂ (1 / f z))).subset
        rintro h ⟨z, _, rfl⟩
        exact ⟨z, rfl⟩
      · exact ⟨y, hy, rfl⟩
    have h2 : b ≤ log₂ (1 / f y) := le_trans hb h1
    have h3 : (2:ℝ) ^ b ≤ 1 / f y := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h2
      unfold log₂ at this
      rwa [Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hy)] at this
    have h4 : (2:ℝ) ^ b * f y ≤ 1 := (le_div_iff₀ hy).mp h3
    have h5 : f y ≤ 1 / (2:ℝ) ^ b :=
      (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) b)).mpr (by linarith [mul_comm (f y) ((2:ℝ) ^ b)])
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← one_div]
    exact h5
  · push Not at hy
    exact le_trans hy (Real.rpow_nonneg (by norm_num) _)

lemma eventMass_nonneg {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (E : α → Prop) :
    0 ≤ eventMass f E := by
  unfold eventMass
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact hf x
  · exact le_refl 0

lemma eventMass_mono {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (E E' : α → Prop)
    (h : ∀ x, E x → E' x) : eventMass f E ≤ eventMass f E' := by
  unfold eventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases hE : E x
  · rw [if_pos hE, if_pos (h x hE)]
  · rw [if_neg hE]
    split_ifs
    · exact hf x
    · exact le_refl 0

lemma eventMass_pos {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    (E : α → Prop) (x₀ : α) (hx₀ : E x₀) (hpos : 0 < f x₀) : 0 < eventMass f E := by
  unfold eventMass
  refine lt_of_lt_of_le hpos ?_
  have h : (if E x₀ then f x₀ else 0) ≤ ∑ x, (if E x then f x else 0) :=
    Finset.single_le_sum (f := fun x => if E x then f x else 0)
      (fun x _ => by
        split_ifs
        · exact hf x
        · exact le_refl 0) (Finset.mem_univ x₀)
  rw [if_pos hx₀] at h
  exact h

lemma eventMass_eq_zero {α : Type*} [Fintype α] (f : α → ℝ) (E : α → Prop) (h : ∀ x, ¬ E x) :
    eventMass f E = 0 := by
  unfold eventMass
  apply Finset.sum_eq_zero
  intro x _
  rw [if_neg (h x)]

lemma eventMass_le_of_cover {α ι : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    (E E0 : α → Prop) (G : ι → α → Prop) (s : Finset ι)
    (hcover : ∀ x, 0 < f x → E x → E0 x ∨ ∃ j ∈ s, G j x) :
    eventMass f E ≤ eventMass f E0 + ∑ j ∈ s, eventMass f (fun x => E x ∧ G j x) := by
  unfold eventMass
  beta_reduce
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hEx : E x
  · rw [if_pos hEx]
    by_cases hx : 0 < f x
    · rcases hcover x hx hEx with h0 | ⟨j, hj, hG⟩
      · rw [if_pos h0]
        apply le_add_of_nonneg_right
        apply Finset.sum_nonneg
        intro j _
        split_ifs
        · exact hf x
        · exact le_refl 0
      · apply le_add_of_nonneg_of_le
        · split_ifs
          · exact hf x
          · exact le_refl 0
        · refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) hj)
          · rw [if_pos ⟨hEx, hG⟩]
          · split_ifs
            · exact hf x
            · exact le_refl 0
    · have : f x = 0 := le_antisymm (not_lt.mp hx) (hf x)
      rw [this]
      apply add_nonneg
      · split_ifs <;> exact le_refl 0
      · apply Finset.sum_nonneg
        intro j _
        split_ifs <;> exact le_refl 0
  · rw [if_neg hEx]
    apply add_nonneg
    · split_ifs
      · exact hf x
      · exact le_refl 0
    · apply Finset.sum_nonneg
      intro j _
      split_ifs
      · exact hf x
      · exact le_refl 0

lemma sum_eventMass_le {α ι : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    (G : ι → α → Prop) (s : Finset ι)
    (hdisj : ∀ x, 0 < f x → ∀ j ∈ s, ∀ j' ∈ s, G j x → G j' x → j = j') :
    ∑ j ∈ s, eventMass f (G j) ≤ ∑ x, f x := by
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : 0 < f x
  · by_cases hex : ∃ j ∈ s, G j x
    · obtain ⟨j₀, hj₀, hG₀⟩ := hex
      rw [Finset.sum_eq_single_of_mem j₀ hj₀]
      · rw [if_pos hG₀]
      · intro j hj hne
        rw [if_neg]
        intro hG
        exact hne (hdisj x hx j hj j₀ hj₀ hG hG₀)
    · push Not at hex
      rw [Finset.sum_eq_zero]
      · exact hf x
      · intro j hj
        rw [if_neg (hex j hj)]
  · have : f x = 0 := le_antisymm (not_lt.mp hx) (hf x)
    rw [this]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro j _
    split_ifs <;> rfl

lemma eventMass_conditioned {α : Type*} [Fintype α] (f : α → ℝ) (P E : α → Prop) :
    eventMass (conditioned f P) E = eventMass f (fun x => P x ∧ E x) / eventMass f P := by
  unfold eventMass conditioned
  beta_reduce
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hE : E x
  · rw [if_pos hE]
    by_cases hP : P x
    · rw [if_pos hP, if_pos ⟨hP, hE⟩]
      rfl
    · rw [if_neg hP, if_neg (fun h => hP h.1), zero_div]
  · rw [if_neg hE, if_neg (fun h => hE h.2), zero_div]

lemma marginal_marginal_eq {J : Type*} [Fintype J] (q : (J → Bool) → ℝ) (F : Finset J)
    (I : Finset F) (y : I → Bool) (iJ : Fintype (J → Bool)) :
    marginal (marginal q F) I y = @eventMass _ iJ q (fun x => ∀ i : I, x i.val.val = y i) := by
  unfold marginal eventMass
  have h1 : ∀ (c : Prop) [Decidable c] (s : Finset (J → Bool)) (g : (J → Bool) → ℝ),
      (if c then ∑ x ∈ s, g x else 0) = ∑ x ∈ s, (if c then g x else 0) := by
    intro c _ s g
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl (fun x _ => ?_)) (sum_univ_congr_inst _ iJ _)
  rw [Finset.sum_eq_single (fun i : F => x i)]
  · have key : ((fun i : I => x i.val.val) = y) ↔ (∀ i : I, x i.val.val = y i) := by
      constructor
      · intro h i; exact congrFun h i
      · intro h; funext i; exact h i
    by_cases h : ∀ i : I, x i.val.val = y i
    · rw [if_pos (key.mpr h), if_pos rfl, if_pos h]
    · rw [if_neg (fun h' => h (key.mp h')), if_neg h]
  · intro z _ hz
    split_ifs with h2 h3
    · exact absurd h3.symm hz
    · rfl
    · rfl
  · intro h; exact absurd (by simp) h

lemma mem_wordAddresses {n : ℕ} {Alphabet : Type*} (c : Word n Alphabet)
    (a : Address n Alphabet) : a ∈ wordAddresses c ↔ a.2 = c a.1 := by
  unfold wordAddresses
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i, _, hi⟩
    rw [← hi]
    rfl
  · intro h
    refine ⟨a.1, Finset.mem_univ _, ?_⟩
    show (a.1, c a.1) = a
    rw [← h]

lemma dense_point_bound {J' : Type*} [Fintype J'] (f : (J' → Bool) → ℝ) (γ : ℝ)
    (hd : IsDense f γ) (I : Finset J') (y : I → Bool) :
    marginal f I y ≤ (2:ℝ) ^ (-(γ * I.card)) :=
  le_of_minEntropy _ _ (hd I) y

lemma dense_bound {J : Type} [Fintype J] [DecidableEq J] (w : (J → Bool) → ℝ)
    (γ : ℝ) (part : Finset (J → Bool)) (F : Finset J)
    (hdense : IsDense (marginal (conditioned w (fun x => x ∈ part)) Fᶜ) γ)
    (hm : 0 < eventMass w (fun x => x ∈ part)) (U : Finset J) (hU : ∀ u ∈ U, u ∉ F) :
    eventMass w (fun x => x ∈ part ∧ ∀ u ∈ U, x u = true) ≤
      eventMass w (fun x => x ∈ part) * (2:ℝ) ^ (-(γ * U.card)) := by
  set m := eventMass w (fun x => x ∈ part) with hm_def
  let U' : Finset ↥Fᶜ := U.subtype (fun u => u ∈ Fᶜ)
  have hcard : U'.card = U.card := by
    rw [Finset.card_subtype]
    congr 1
    apply Finset.filter_true_of_mem
    intro u hu
    rw [Finset.mem_compl]
    exact hU u hu
  have hval := dense_point_bound _ γ hdense U' (fun _ => true)
  rw [marginal_marginal_eq _ _ _ _ inferInstance, eventMass_conditioned, hcard] at hval
  have hcond : ∀ x : J → Bool, (∀ i : U', x i.val.val = true) ↔ (∀ u ∈ U, x u = true) := by
    intro x
    constructor
    · intro h u hu
      have hu' : (⟨u, Finset.mem_compl.mpr (hU u hu)⟩ : ↥Fᶜ) ∈ U' := by
        rw [Finset.mem_subtype]; exact hu
      exact h ⟨_, hu'⟩
    · intro h i
      have := i.property
      rw [Finset.mem_subtype] at this
      exact h _ this
  have hev : eventMass w (fun x => x ∈ part ∧ ∀ i : U', x i.val.val = true) =
      eventMass w (fun x => x ∈ part ∧ ∀ u ∈ U, x u = true) := by
    congr 1
    funext x
    apply propext
    rw [hcond x]
  rw [hev] at hval
  have := (div_le_iff₀ hm).mp hval
  linarith [mul_comm m ((2:ℝ) ^ (-(γ * (U.card : ℝ))))]

end P2M_L16

open P2M_L16 in
/-- Lemma 16, p. 13 (44)–(45), total list budget and full positive-posterior sum. -/
theorem solution {n : ℕ} {Alphabet : Type} [Fintype Alphabet]
    [DecidableEq Alphabet] (C : Finset (Word n Alphabet)) (ρ ℓ L : ℝ)
    (hC : ListRecoverable C ρ ℓ L) (A : Finset (Address n Alphabet))
    (p : PMF (A → Bool)) (γ η D : ℝ)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hη2 : η < 1 / 2) (hD : 0 ≤ D)
    (hentropy : (A.card : ℝ) - D ≤ minEntropy (weights p))
    (hbudget : (D + log₂ (1 / η)) / (1 - γ) ≤ ℓ) :
    (∑ c ∈ C.filter (fun c => ρ * n + log₂ (1 / η) / γ ≤ (observedCount c A : ℝ)),
      max (eventMass (weights p)
        (fun x => ∀ u : A, u.val ∈ wordAddresses c → x u = true) - 2 * η) 0) ≤ L := by
  set w : (A → Bool) → ℝ := weights p with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x => ENNReal.toReal_nonneg
  have hwsum : ∑ x, w x = 1 := by
    have h := p.tsum_coe
    rw [tsum_fintype] at h
    rw [hw]
    unfold weights
    rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a), h]
    rfl
  obtain ⟨P, hP⟩ := density_restoring_partition p γ hγ hγ1.le
  have hent' : (Fintype.card A : ℝ) - D ≤ minEntropy (weights p) := by
    rw [Fintype.card_coe]; exact hentropy
  obtain ⟨core, hcore1, hcore2⟩ :=
    small_fixed_core p γ η D hγ hγ1 hη (by linarith) hD hent' P hP
  let lists : Fin P.r → Fin n → Finset Alphabet := fun j i =>
    Finset.univ.filter (fun a => ∃ u : A, ∃ hu : u ∈ P.fixed j,
      u.val = (i, a) ∧ P.assignment j ⟨u, hu⟩ = true)
  let good : Fin P.r → Word n Alphabet → Prop := fun j c =>
    ρ * n ≤ ((Finset.univ.filter (fun i => c i ∈ lists j i)).card : ℝ)
  let m : Fin P.r → ℝ := fun j => eventMass w (fun x => x ∈ P.part j)
  have hm0 : ∀ j, 0 ≤ m j := fun j => eventMass_nonneg w hw0 _
  have hmpos : ∀ j, 0 < m j := by
    intro j
    obtain ⟨x₀, hx₀⟩ := hP.2.1 j
    exact eventMass_pos w hw0 _ x₀ hx₀ (hP.2.2.1 j x₀ hx₀)
  have hmsum : ∑ j ∈ core, m j ≤ 1 := by
    rw [← hwsum]
    apply sum_eventMass_le w hw0 (fun j x => x ∈ P.part j) core
    intro x hx j _ j' _ hj hj'
    obtain ⟨j₀, _, huniq⟩ := (hP.1 x).mp hx
    rw [huniq j hj, huniq j' hj']
  have hlog : 0 < log₂ (1 / η) := by
    unfold log₂
    apply Real.logb_pos (by norm_num)
    rw [lt_one_div (by norm_num) hη]
    linarith
  have hℓ0 : 0 ≤ ℓ := le_trans (div_nonneg (by linarith) (by linarith)) hbudget
  have hL0 : 0 ≤ L := by
    have := hC (fun _ => ∅) (by simp; exact hℓ0)
    exact le_trans (Nat.cast_nonneg _) this
  have hcount : ∀ j ∈ core, ((C.filter (good j)).card : ℝ) ≤ L := by
    intro j hj
    have hsize : (∑ i, (lists j i).card) ≤ (P.fixed j).card := by
      rw [← Finset.card_sigma]
      calc (Finset.univ.sigma (lists j)).card
          ≤ ((P.fixed j).map (Function.Embedding.subtype _)).card := by
            apply Finset.card_le_card_of_injOn (fun s => (s.1, s.2))
            · intro s hs
              rw [Finset.mem_coe, Finset.mem_sigma] at hs
              have h2 := hs.2
              simp only [lists, Finset.mem_filter, Finset.mem_univ, true_and] at h2
              obtain ⟨u, hu, hval, _⟩ := h2
              rw [Finset.mem_coe, Finset.mem_map]
              exact ⟨u, hu, hval⟩
            · intro s _ s' _ h
              simp only [Prod.mk.injEq] at h
              obtain ⟨h1, h2⟩ := h
              cases s
              cases s'
              simp_all
        _ = (P.fixed j).card := Finset.card_map _
    have hsize' : ((∑ i, (lists j i).card : ℕ) : ℝ) ≤ ℓ :=
      calc ((∑ i, (lists j i).card : ℕ) : ℝ) ≤ (P.fixed j).card := by exact_mod_cast hsize
        _ ≤ (D + log₂ (1 / η)) / (1 - γ) := hcore1 j hj
        _ ≤ ℓ := hbudget
    exact hC (lists j) hsize'
  have hper : ∀ c ∈ C.filter (fun c => ρ * n + log₂ (1 / η) / γ ≤ (observedCount c A : ℝ)),
      max (eventMass w (fun x => ∀ u : A, u.val ∈ wordAddresses c → x u = true) - 2 * η) 0 ≤
        ∑ j ∈ core, m j * (if good j c then 1 else 0) := by
    intro c hc
    have hk : ρ * n + log₂ (1 / η) / γ ≤ (observedCount c A : ℝ) := (Finset.mem_filter.mp hc).2
    set E : (A → Bool) → Prop := fun x => ∀ u : A, u.val ∈ wordAddresses c → x u = true with hE
    have ha : eventMass w E ≤
        eventMass w (fun x => ∃ j : Fin P.r, j ∉ core ∧ x ∈ P.part j) +
          ∑ j ∈ core, eventMass w (fun x => E x ∧ x ∈ P.part j) := by
      apply eventMass_le_of_cover w hw0 E _ (fun j x => x ∈ P.part j) core
      intro x hx _
      obtain ⟨j₀, hj₀, _⟩ := (hP.1 x).mp hx
      by_cases hcj : j₀ ∈ core
      · exact Or.inr ⟨j₀, hcj, hj₀⟩
      · exact Or.inl ⟨j₀, hcj, hj₀⟩
    have hb : ∀ j ∈ core, eventMass w (fun x => E x ∧ x ∈ P.part j) ≤
        m j * ((if good j c then 1 else 0) + η) := by
      intro j hj
      have hle_m : eventMass w (fun x => E x ∧ x ∈ P.part j) ≤ m j :=
        eventMass_mono w hw0 _ _ (fun x h => h.2)
      by_cases hg : good j c
      · rw [if_pos hg]
        nlinarith [hm0 j]
      · rw [if_neg hg, zero_add]
        by_cases hex : ∃ x₀, E x₀ ∧ x₀ ∈ P.part j
        · obtain ⟨x₀, hEx₀, hx₀⟩ := hex
          obtain ⟨hagree, hdense, _⟩ := hP.2.2.2 j
          let Tc : Finset A := Finset.univ.filter (fun u : A => u.val ∈ wordAddresses c)
          let U : Finset A := Tc \ P.fixed j
          have hTc : Tc.card = observedCount c A := by
            unfold observedCount
            have : Tc = (wordAddresses c ∩ A).subtype (fun u => u ∈ A) := by
              ext u
              simp only [Tc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_subtype,
                Finset.mem_inter]
              exact ⟨fun h => ⟨h, u.property⟩, fun h => h.1⟩
            rw [this, Finset.card_subtype]
            congr 1
            apply Finset.filter_true_of_mem
            intro a ha
            exact (Finset.mem_inter.mp ha).2
          have hTF : ((Tc ∩ P.fixed j).card : ℝ) < ρ * n := by
            have hinj : (Tc ∩ P.fixed j).card ≤
                (Finset.univ.filter (fun i => c i ∈ lists j i)).card := by
              apply Finset.card_le_card_of_injOn (fun u : A => u.val.1)
              · intro u hu
                rw [Finset.mem_coe, Finset.mem_inter] at hu
                have hu1 := hu.1
                simp only [Tc, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
                rw [Finset.mem_coe, Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                simp only [lists, Finset.mem_filter, Finset.mem_univ, true_and]
                have hc := (mem_wordAddresses c u.val).mp hu1
                refine ⟨u, hu.2, ?_, ?_⟩
                · rw [← hc]
                · rw [← hagree x₀ hx₀ ⟨u, hu.2⟩]
                  exact hEx₀ u hu1
              · intro u hu u' hu' heq
                rw [Finset.mem_coe, Finset.mem_inter] at hu hu'
                have h1 := hu.1
                have h2 := hu'.1
                simp only [Tc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                have e1 := (mem_wordAddresses c u.val).mp h1
                have e2 := (mem_wordAddresses c u'.val).mp h2
                have heq' : u.val.1 = u'.val.1 := heq
                apply Subtype.ext
                apply Prod.ext heq'
                rw [e1, e2, heq']
            have hlt : ((Finset.univ.filter (fun i => c i ∈ lists j i)).card : ℝ) < ρ * n :=
              lt_of_not_ge hg
            calc ((Tc ∩ P.fixed j).card : ℝ)
                ≤ (Finset.univ.filter (fun i => c i ∈ lists j i)).card := by exact_mod_cast hinj
              _ < ρ * n := hlt
          have hU : log₂ (1 / η) / γ < (U.card : ℝ) := by
            have h1 : U.card + (Tc ∩ P.fixed j).card = Tc.card :=
              Finset.card_sdiff_add_card_inter Tc (P.fixed j)
            have h2 : (U.card : ℝ) + (Tc ∩ P.fixed j).card = Tc.card := by exact_mod_cast h1
            rw [hTc] at h2
            linarith
          have hUγ : log₂ (1 / η) < γ * U.card := by
            rw [div_lt_iff₀ hγ] at hU
            linarith [mul_comm (U.card : ℝ) γ]
          have hUF : ∀ u ∈ U, u ∉ P.fixed j := fun u hu => (Finset.mem_sdiff.mp hu).2
          have hsub : eventMass w (fun x => E x ∧ x ∈ P.part j) ≤
              eventMass w (fun x => x ∈ P.part j ∧ ∀ u ∈ U, x u = true) := by
            apply eventMass_mono w hw0
            intro x h
            refine ⟨h.2, fun u hu => ?_⟩
            have hu1 := (Finset.mem_sdiff.mp hu).1
            simp only [Tc, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
            exact h.1 u hu1
          have hη' : (2:ℝ) ^ (-(γ * (U.card : ℝ))) < η := two_rpow_neg_lt η _ hη hUγ
          calc eventMass w (fun x => E x ∧ x ∈ P.part j)
              ≤ eventMass w (fun x => x ∈ P.part j ∧ ∀ u ∈ U, x u = true) := hsub
            _ ≤ m j * (2:ℝ) ^ (-(γ * (U.card : ℝ))) :=
                dense_bound w γ (P.part j) (P.fixed j) hdense (hmpos j) U hUF
            _ ≤ m j * η := mul_le_mul_of_nonneg_left hη'.le (hm0 j)
        · rw [eventMass_eq_zero w _ (fun x h => hex ⟨x, h⟩)]
          exact mul_nonneg (hm0 j) hη.le
    have hsumb : ∑ j ∈ core, eventMass w (fun x => E x ∧ x ∈ P.part j) ≤
        ∑ j ∈ core, m j * (if good j c then 1 else 0) + η * ∑ j ∈ core, m j := by
      calc ∑ j ∈ core, eventMass w (fun x => E x ∧ x ∈ P.part j)
          ≤ ∑ j ∈ core, m j * ((if good j c then 1 else 0) + η) := Finset.sum_le_sum hb
        _ = ∑ j ∈ core, m j * (if good j c then 1 else 0) + η * ∑ j ∈ core, m j := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
    have hnn : 0 ≤ ∑ j ∈ core, m j * (if good j c then 1 else 0) := by
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg (hm0 j)
      split_ifs <;> norm_num
    apply max_le
    · have h1 : η * ∑ j ∈ core, m j ≤ η := by
        have := mul_le_mul_of_nonneg_left hmsum hη.le
        linarith
      linarith
    · exact hnn
  -- summing over the strong codewords
  calc (∑ c ∈ C.filter (fun c => ρ * n + log₂ (1 / η) / γ ≤ (observedCount c A : ℝ)),
        max (eventMass (weights p)
          (fun x => ∀ u : A, u.val ∈ wordAddresses c → x u = true) - 2 * η) 0)
      ≤ ∑ c ∈ C.filter (fun c => ρ * n + log₂ (1 / η) / γ ≤ (observedCount c A : ℝ)),
          ∑ j ∈ core, m j * (if good j c then 1 else 0) := Finset.sum_le_sum hper
    _ = ∑ j ∈ core, m j *
          ∑ c ∈ C.filter (fun c => ρ * n + log₂ (1 / η) / γ ≤ (observedCount c A : ℝ)),
            (if good j c then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ core, m j * L := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (hm0 j)
        calc (∑ c ∈ C.filter (fun c => ρ * n + log₂ (1 / η) / γ ≤ (observedCount c A : ℝ)),
              (if good j c then (1 : ℝ) else 0))
            ≤ ∑ c ∈ C, (if good j c then (1 : ℝ) else 0) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro c _ _
              split_ifs <;> norm_num
          _ = ((C.filter (good j)).card : ℝ) := by
              rw [Finset.sum_boole]
          _ ≤ L := hcount j hj
    _ = L * ∑ j ∈ core, m j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ L * 1 := mul_le_mul_of_nonneg_left hmsum hL0
    _ = L := mul_one L
