-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.lemma_6_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:51:36.486438+00:00
-- url     : https://prove2.me/submissions/f0a85ce6-93fa-44ac-a9bc-bcacf73f2dfe

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.L69

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem choose_mul_pow_le (M N : ℕ) (hMN : M ≤ N) :
    ∀ j : ℕ, M.choose j * N ^ j ≤ N.choose j * M ^ j
  | 0 => by simp
  | j + 1 => by
    have ih := choose_mul_pow_le M N hMN j
    have h1 := Nat.choose_succ_right_eq M j
    have h2 := Nat.choose_succ_right_eq N j
    have key : (M - j) * N ≤ (N - j) * M := by
      rcases le_or_gt j M with h | h
      · have e1 : (M - j) * N + j * N = M * N := by rw [← add_mul, Nat.sub_add_cancel h]
        have e2 : (N - j) * M + j * M = N * M := by
          rw [← add_mul, Nat.sub_add_cancel (h.trans hMN)]
        have := Nat.mul_le_mul_left j hMN
        nlinarith
      · simp [Nat.sub_eq_zero_of_le h.le]
    have hmain : M.choose (j + 1) * N ^ (j + 1) * (j + 1) ≤
        N.choose (j + 1) * M ^ (j + 1) * (j + 1) := by
      calc M.choose (j + 1) * N ^ (j + 1) * (j + 1)
          = (M.choose (j + 1) * (j + 1)) * N ^ (j + 1) := by ring
        _ = (M.choose j * N ^ j) * ((M - j) * N) := by rw [h1]; ring
        _ ≤ (N.choose j * M ^ j) * ((N - j) * M) := Nat.mul_le_mul ih key
        _ = (N.choose (j + 1) * (j + 1)) * M ^ (j + 1) := by rw [h2]; ring
        _ = N.choose (j + 1) * M ^ (j + 1) * (j + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmain (Nat.succ_pos j)

theorem card_offDiagPairs : (offDiagPairs n).card = numPairs n := by
  simp [offDiagPairs, numPairs, Finset.offDiag_card, Nat.mul_sub_one]

theorem arcSets_eq (j : ℕ) :
    arcSetsOfSize n j = ↑((offDiagPairs n).powersetCard j) := by
  ext S; simp [arcSetsOfSize, Finset.mem_powersetCard]

/-- Hypergeometric avoidance: a uniform `j`-set of arcs misses a fixed set `B` of `b` potential
arcs with probability at most `exp(-j b / N)`. -/
theorem uniformOn_disjoint_le (B : Finset (Fin n × Fin n)) (hB : B ⊆ offDiagPairs n) (j : ℕ)
    (hj : j ≤ numPairs n) (hN : 0 < numPairs n) :
    uniformOn (arcSetsOfSize n j) {S | Disjoint S B} ≤
      ENNReal.ofReal (Real.exp (-((j : ℝ) / numPairs n) * B.card)) := by
  classical
  have ht : {S : Finset (Fin n × Fin n) | Disjoint S B} =
      ↑(Finset.univ.filter fun S : Finset (Fin n × Fin n) => Disjoint S B) := by
    ext S; simp
  rw [arcSets_eq, ht, uniformOn_apply_finset]
  have hint : (offDiagPairs n).powersetCard j ∩ Finset.univ.filter (fun S => Disjoint S B) =
      (offDiagPairs n \ B).powersetCard j := by
    ext S; simp [Finset.mem_powersetCard, Finset.subset_sdiff]; tauto
  rw [hint, Finset.card_powersetCard, Finset.card_powersetCard, card_offDiagPairs]
  have hsd : (offDiagPairs n \ B).card = numPairs n - B.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hB, card_offDiagPairs]
  rw [hsd]
  set N := numPairs n
  set b := B.card
  have hbN : b ≤ N := by
    have := Finset.card_le_card hB; rwa [card_offDiagPairs] at this
  have hc := choose_mul_pow_le (N - b) N (Nat.sub_le _ _) j
  have hpos : 0 < N.choose j := Nat.choose_pos hj
  apply ENNReal.div_le_of_le_mul
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (N.choose j),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc' : ((N - b).choose j : ℝ) * (N : ℝ) ^ j ≤ (N.choose j : ℝ) * ((N - b : ℕ) : ℝ) ^ j := by
    exact_mod_cast hc
  have hNb : ((N - b : ℕ) : ℝ) = N - b := by push_cast [hbN]; ring
  rw [hNb] at hc'
  have h1 : ((N : ℝ) - b) / N = (-(b / N)) + 1 := by field_simp; ring
  have hexp : ((N : ℝ) - b) / N ≤ Real.exp (-(b / N)) := by
    rw [h1]; exact Real.add_one_le_exp _
  have hnn : 0 ≤ ((N : ℝ) - b) / N := by
    apply div_nonneg _ hNr.le
    have : (b : ℝ) ≤ N := by exact_mod_cast hbN
    linarith
  have hpow : (((N : ℝ) - b) / N) ^ j ≤ Real.exp (-((j : ℝ) / N) * b) := by
    calc (((N : ℝ) - b) / N) ^ j ≤ (Real.exp (-(b / N))) ^ j := pow_le_pow_left₀ hnn hexp j
      _ = Real.exp (-((j : ℝ) / N) * b) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
  have hdiv : ((N - b).choose j : ℝ) ≤ (N.choose j : ℝ) * (((N : ℝ) - b) / N) ^ j := by
    rw [div_pow, mul_div_assoc']
    rw [le_div_iff₀ (pow_pos hNr j)]
    exact hc'
  calc ((N - b).choose j : ℝ) ≤ (N.choose j : ℝ) * (((N : ℝ) - b) / N) ^ j := hdiv
    _ ≤ (N.choose j : ℝ) * Real.exp (-((j : ℝ) / N) * b) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = Real.exp (-((j : ℝ) / N) * b) * (N.choose j : ℝ) := by ring

theorem unifIco_isProb {C : ℝ} (hC : 0 < C) : IsProbabilityMeasure (unifIco C) := by
  unfold unifIco
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Ico]; simp [hC]
  · rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top

theorem unifIco_Iic {C : ℝ} (hC : 0 < C) (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ C) :
    unifIco C (Set.Iic τ) = ENNReal.ofReal (τ / C) := by
  unfold unifIco
  rw [cond_apply measurableSet_Ico, Real.volume_Ico]
  have hv : volume (Set.Ico (0 : ℝ) C ∩ Set.Iic τ) = ENNReal.ofReal τ := by
    apply le_antisymm
    · calc volume (Set.Ico (0 : ℝ) C ∩ Set.Iic τ) ≤ volume (Set.Icc (0 : ℝ) τ) := by
            apply measure_mono
            intro x hx; exact ⟨hx.1.1, hx.2⟩
        _ = ENNReal.ofReal τ := by rw [Real.volume_Icc]; simp
    · calc ENNReal.ofReal τ = volume (Set.Ico (0 : ℝ) τ) := by rw [Real.volume_Ico]; simp
        _ ≤ volume (Set.Ico (0 : ℝ) C ∩ Set.Iic τ) := by
            apply measure_mono
            intro x hx; exact ⟨⟨hx.1, lt_of_lt_of_le hx.2 h1⟩, hx.2.le⟩
  rw [hv, sub_zero, ENNReal.ofReal_div_of_pos hC, div_eq_mul_inv, mul_comm]

/-- One coordinate factor. -/
theorem lintegral_factor {C : ℝ} (hC : 0 < C) (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ C) (c : ℝ)
    (hc : 0 ≤ c) :
    ∫⁻ x, (if x ≤ τ then ENNReal.ofReal c else 1) ∂(unifIco C) =
      ENNReal.ofReal (1 - τ / C * (1 - c)) := by
  have := unifIco_isProb hC
  have hfun : (fun x : ℝ => if x ≤ τ then ENNReal.ofReal c else 1) =
      (Set.Iic τ).piecewise (fun _ => ENNReal.ofReal c) (fun _ => 1) := by
    ext x; simp [Set.piecewise, Set.mem_Iic]
  rw [hfun, lintegral_piecewise measurableSet_Iic, setLIntegral_const, setLIntegral_const,
    measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, unifIco_Iic hC τ h0 h1]
  have hq0 : 0 ≤ τ / C := div_nonneg h0 hC.le
  have hq1 : τ / C ≤ 1 := (div_le_one hC).2 h1
  rw [one_mul, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ hq0, ← ENNReal.ofReal_add (mul_nonneg hc hq0) (by linarith)]
  congr 1; ring

theorem one_sub_exp_neg_ge (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) : Real.exp (-l) ≤ 1 - l / 2 := by
  have he := Real.add_one_le_exp l
  have hm : Real.exp (-l) * Real.exp l = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-l)
  nlinarith

/-- Light-arc avoidance: with `θ ∈ [0,1]`, the probability that none of the off-diagonal pairs
of `A` is a present arc of weight `≤ Cθ` is at most `exp(-θ j |A| / (2N))`. -/
theorem noLight_le {C : ℝ} (hC : 0 < C) (A : Finset (Fin n × Fin n)) (hA : A ⊆ offDiagPairs n)
    (j : ℕ) (hj : j ≤ numPairs n) (hN : 0 < numPairs n) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    gnm n C j {g | ∀ e ∈ A, e ∈ g.1 → C * θ < g.2 e} ≤
      ENNReal.ofReal (Real.exp (-(θ * j / (2 * numPairs n)) * A.card)) := by
  classical
  have := unifIco_isProb hC
  set τ := C * θ with hτ
  have hτ0 : 0 ≤ τ := mul_nonneg hC.le h0
  have hτ1 : τ ≤ C := by nlinarith
  set lam : ℝ := (j : ℝ) / numPairs n with hlam
  have hNr : (0 : ℝ) < numPairs n := by exact_mod_cast hN
  have hl0 : 0 ≤ lam := div_nonneg (Nat.cast_nonneg _) hNr.le
  have hl1 : lam ≤ 1 := (div_le_one hNr).2 (by exact_mod_cast hj)
  set E : Set (Sample n) := {g | ∀ e ∈ A, e ∈ g.1 → τ < g.2 e} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋂ e ∈ A, (Prod.fst ⁻¹' {S : Finset (Fin n × Fin n) | e ∉ S} ∪
        {g : Sample n | τ < g.2 e}) := by
      ext g; simp only [hE, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_preimage]
      constructor
      · intro h e he; by_cases hg : e ∈ g.1
        · exact Or.inr (h e he hg)
        · exact Or.inl hg
      · intro h e he hg; rcases h e he with h' | h'
        · exact absurd hg h'
        · exact h'
    rw [this]
    refine Finset.measurableSet_biInter A (fun e _ => ?_)
    exact (measurable_fst (MeasurableSet.of_discrete)).union
      (measurableSet_lt measurable_const ((measurable_pi_apply e).comp measurable_snd))
  rw [gnm, Measure.prod_apply_symm hEm]
  set c := Real.exp (-lam) with hc
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hpt : ∀ w : Fin n × Fin n → ℝ, uniformOn (arcSetsOfSize n j) ((fun S => (S, w)) ⁻¹' E) ≤
      ∏ e ∈ A, (if w e ≤ τ then ENNReal.ofReal c else 1) := by
    intro w
    set B := A.filter (fun e => w e ≤ τ) with hB
    have hsub : (fun S => (S, w)) ⁻¹' E ⊆ {S | Disjoint S B} := by
      intro S hS
      simp only [Set.mem_preimage, hE, Set.mem_ofPred_eq] at hS
      simp only [Set.mem_ofPred_eq, Finset.disjoint_left]
      intro e heS heB
      rw [hB, Finset.mem_filter] at heB
      exact absurd (hS e heB.1 heS) (not_lt.2 heB.2)
    refine (measure_mono hsub).trans ((uniformOn_disjoint_le B
      ((Finset.filter_subset _ _).trans hA) j hj hN).trans (le_of_eq ?_))
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      ← ENNReal.ofReal_pow hc0, hc, ← Real.exp_nat_mul, ← hB]
    congr 2; ring
  have hXm : Measurable (fun x : ℝ => if x ≤ τ then ENNReal.ofReal c else 1) :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const
  have hq0 : 0 ≤ 1 - τ / C * (1 - c) := by
    have : τ / C = θ := by rw [hτ]; field_simp
    rw [this]
    have : c ≤ 1 := by rw [hc]; exact Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  calc ∫⁻ w, uniformOn (arcSetsOfSize n j) ((fun S => (S, w)) ⁻¹' E) ∂(Measure.pi fun _ => unifIco C)
      ≤ ∫⁻ w, ∏ e ∈ A, (if w e ≤ τ then ENNReal.ofReal c else 1) ∂(Measure.pi fun _ => unifIco C) :=
        lintegral_mono hpt
    _ = ∏ e ∈ A, ∫⁻ x, (if x ≤ τ then ENNReal.ofReal c else 1) ∂(unifIco C) := by
        have hind := iIndepFun_pi (μ := fun _ : Fin n × Fin n => unifIco C)
          (X := fun _ x => if x ≤ τ then ENNReal.ofReal c else 1) (fun _ => hXm.aemeasurable)
        rw [lintegral_prod_eq_prod_lintegral_of_indepFun A _ hind
          (fun i => hXm.comp (measurable_pi_apply i))]
        refine Finset.prod_congr rfl (fun e _ => ?_)
        exact (measurePreserving_eval (fun _ : Fin n × Fin n => unifIco C) e).lintegral_comp hXm
    _ = ∏ e ∈ A, ENNReal.ofReal (1 - τ / C * (1 - c)) :=
        Finset.prod_congr rfl (fun e _ => lintegral_factor hC τ hτ0 hτ1 c hc0)
    _ = ENNReal.ofReal ((1 - τ / C * (1 - c)) ^ A.card) := by
        rw [Finset.prod_const, ENNReal.ofReal_pow hq0]
    _ ≤ ENNReal.ofReal (Real.exp (-(θ * j / (2 * numPairs n)) * A.card)) := by
        apply ENNReal.ofReal_le_ofReal
        have hθ : τ / C = θ := by rw [hτ]; field_simp
        rw [hθ] at hq0 ⊢
        have hce := one_sub_exp_neg_ge lam hl0 hl1
        have hle : 1 - θ * (1 - c) ≤ Real.exp (-(θ * lam / 2)) := by
          have := Real.add_one_le_exp (-(θ * lam / 2))
          rw [hc] at hq0 ⊢
          nlinarith
        calc (1 - θ * (1 - c)) ^ A.card ≤ (Real.exp (-(θ * lam / 2))) ^ A.card :=
              pow_le_pow_left₀ hq0 hle _
          _ = Real.exp (-(θ * j / (2 * numPairs n)) * A.card) := by
              rw [← Real.exp_nat_mul, hlam]; congr 1; ring

end ExactDynamicSSSP.ExpectedUpdate.L69


open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.L69

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

/-- Light arc: present, not a loop, weight at most `τ`. -/
def Lt (g : Sample n) (τ : ℝ) (a b : Fin n) : Prop := (a, b) ∈ g.1 ∧ a ≠ b ∧ g.2 (a, b) ≤ τ

/-- Light walk from `x` to `y`. -/
def IsLW (g : Sample n) (τ : ℝ) (x y : Fin n) (l : List (Fin n)) : Prop :=
  l ≠ [] ∧ l.head? = some x ∧ l.getLast? = some y ∧ l.IsChain (Lt g τ)

open Classical in
/-- Forward light ball of radius `k`. -/
noncomputable def Fwd (g : Sample n) (τ : ℝ) (x : Fin n) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun y => ∃ l, IsLW g τ x y l ∧ l.length ≤ k + 1

open Classical in
/-- Backward light ball of radius `k`. -/
noncomputable def Bwd (g : Sample n) (τ : ℝ) (y : Fin n) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => ∃ l, IsLW g τ x y l ∧ l.length ≤ k + 1

open Classical in
noncomputable def NOut (g : Sample n) (τ : ℝ) (T : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun z => ∃ t ∈ T, Lt g τ t z

open Classical in
noncomputable def NIn (g : Sample n) (τ : ℝ) (T : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun z => ∃ t ∈ T, Lt g τ z t

theorem growth (F : ℕ → Finset (Fin n)) (Nb : Finset (Fin n) → Finset (Fin n))
    (hexp : ∀ T : Finset (Fin n), 1 ≤ T.card → 4 * T.card ≤ n → 2 * T.card ≤ (T ∪ Nb T).card)
    (h0 : 1 ≤ (F 0).card) (hstep : ∀ k, F k ∪ Nb (F k) ⊆ F (k + 1)) :
    ∀ k, 2 ^ k ≤ (F k).card ∨ n < 4 * (F k).card
  | 0 => Or.inl (by simpa using h0)
  | k + 1 => by
    have hsub : F k ⊆ F (k + 1) := Finset.subset_union_left.trans (hstep k)
    have hc := Finset.card_le_card hsub
    have hc2 := Finset.card_le_card (hstep k)
    rcases growth F Nb hexp h0 hstep k with h | h
    · by_cases h4 : 4 * (F k).card ≤ n
      · left
        have := hexp (F k) (le_trans Nat.one_le_two_pow h) h4
        rw [pow_succ]; omega
      · right; omega
    · right; omega

theorem isLW_single (g : Sample n) (τ : ℝ) (x : Fin n) : IsLW g τ x x [x] := by
  refine ⟨by simp, by simp, by simp, List.isChain_singleton _⟩

theorem isLW_snoc {g : Sample n} {τ : ℝ} {x t z : Fin n} {l : List (Fin n)}
    (hl : IsLW g τ x t l) (h : Lt g τ t z) : IsLW g τ x z (l ++ [z]) := by
  obtain ⟨hne, hh, hlast, hc⟩ := hl
  refine ⟨by simp, ?_, by simp, ?_⟩
  · rw [List.head?_append, hh]; rfl
  · refine List.isChain_append.2 ⟨hc, List.isChain_singleton _, ?_⟩
    intro a ha b hb
    rw [hlast] at ha; simp at ha hb; subst ha; subst hb; exact h

theorem isLW_cons {g : Sample n} {τ : ℝ} {z t y : Fin n} {l : List (Fin n)}
    (hl : IsLW g τ t y l) (h : Lt g τ z t) : IsLW g τ z y (z :: l) := by
  obtain ⟨hne, hh, hlast, hc⟩ := hl
  refine ⟨by simp, by simp, ?_, ?_⟩
  · rw [List.getLast?_cons, hlast]; rfl
  · have : z :: l = [z] ++ l := rfl
    rw [this]
    refine List.isChain_append.2 ⟨List.isChain_singleton _, hc, ?_⟩
    intro a ha b hb
    rw [hh] at hb; simp at ha hb; subst ha; subst hb; exact h

theorem isLW_append {g : Sample n} {τ : ℝ} {x a b y : Fin n} {l₁ l₂ : List (Fin n)}
    (h₁ : IsLW g τ x a l₁) (h₂ : IsLW g τ b y l₂) (h : Lt g τ a b) :
    IsLW g τ x y (l₁ ++ l₂) := by
  obtain ⟨hne1, hh1, hl1, hc1⟩ := h₁
  obtain ⟨hne2, hh2, hl2, hc2⟩ := h₂
  refine ⟨by simp [hne1], ?_, ?_, ?_⟩
  · rw [List.head?_append, hh1]; rfl
  · rw [List.getLast?_append_of_ne_nil _ hne2, hl2]
  · refine List.isChain_append.2 ⟨hc1, hc2, ?_⟩
    intro a' ha b' hb
    rw [hl1] at ha; rw [hh2] at hb; simp at ha hb; subst ha; subst hb; exact h

/-- Gluing two light walks meeting at `z`. -/
theorem isLW_glue {g : Sample n} {τ : ℝ} {x z y : Fin n} {l₁ l₂ : List (Fin n)}
    (h₁ : IsLW g τ x z l₁) (h₂ : IsLW g τ z y l₂) :
    ∃ l, IsLW g τ x y l ∧ l.length + 1 = l₁.length + l₂.length := by
  obtain ⟨hne1, hh1, hl1, hc1⟩ := h₁
  obtain ⟨p, hp⟩ : ∃ p, l₁ = p ++ [z] := by
    refine ⟨l₁.dropLast, ?_⟩
    have := List.dropLast_append_getLast hne1
    rw [List.getLast?_eq_some_getLast hne1] at hl1
    rw [Option.some.inj hl1] at this
    exact this.symm
  subst hp
  rcases p with _ | ⟨a, p⟩
  · simp at hh1; subst hh1
    exact ⟨l₂, h₂, by simp [Nat.add_comm]⟩
  · have hc := (List.isChain_append.1 hc1)
    obtain ⟨hne2, hh2, hl2, hc2⟩ := h₂
    refine ⟨(a :: p) ++ l₂, ⟨by simp, ?_, ?_, ?_⟩, by simp; omega⟩
    · simpa using hh1
    · rw [List.getLast?_append_of_ne_nil _ hne2, hl2]
    · refine List.isChain_append.2 ⟨hc.1, hc2, ?_⟩
      intro u hu v hv
      rw [hh2] at hv; simp at hv; subst hv
      exact hc.2.2 u hu z (by simp)

theorem mem_Fwd (g : Sample n) (τ : ℝ) (x : Fin n) (k : ℕ) (y : Fin n) :
    y ∈ Fwd g τ x k ↔ ∃ l, IsLW g τ x y l ∧ l.length ≤ k + 1 := by
  classical
  unfold Fwd; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

theorem mem_Bwd (g : Sample n) (τ : ℝ) (y : Fin n) (k : ℕ) (x : Fin n) :
    x ∈ Bwd g τ y k ↔ ∃ l, IsLW g τ x y l ∧ l.length ≤ k + 1 := by
  classical
  unfold Bwd; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

theorem mem_NOut (g : Sample n) (τ : ℝ) (T : Finset (Fin n)) (z : Fin n) :
    z ∈ NOut g τ T ↔ ∃ t ∈ T, Lt g τ t z := by
  classical
  unfold NOut; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

theorem mem_NIn (g : Sample n) (τ : ℝ) (T : Finset (Fin n)) (z : Fin n) :
    z ∈ NIn g τ T ↔ ∃ t ∈ T, Lt g τ z t := by
  classical
  unfold NIn; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

theorem fwd_step (g : Sample n) (τ : ℝ) (x : Fin n) (k : ℕ) :
    Fwd g τ x k ∪ NOut g τ (Fwd g τ x k) ⊆ Fwd g τ x (k + 1) := by
  intro z hz
  rw [Finset.mem_union] at hz
  rw [mem_Fwd]
  rcases hz with hz | hz
  · obtain ⟨l, hl, hlen⟩ := (mem_Fwd _ _ _ _ _).1 hz
    exact ⟨l, hl, by omega⟩
  · obtain ⟨t, ht, htz⟩ := (mem_NOut _ _ _ _).1 hz
    obtain ⟨l, hl, hlen⟩ := (mem_Fwd _ _ _ _ _).1 ht
    exact ⟨l ++ [z], isLW_snoc hl htz, by simp; omega⟩

theorem bwd_step (g : Sample n) (τ : ℝ) (y : Fin n) (k : ℕ) :
    Bwd g τ y k ∪ NIn g τ (Bwd g τ y k) ⊆ Bwd g τ y (k + 1) := by
  intro z hz
  rw [Finset.mem_union] at hz
  rw [mem_Bwd]
  rcases hz with hz | hz
  · obtain ⟨l, hl, hlen⟩ := (mem_Bwd _ _ _ _ _).1 hz
    exact ⟨l, hl, by omega⟩
  · obtain ⟨t, ht, htz⟩ := (mem_NIn _ _ _ _).1 hz
    obtain ⟨l, hl, hlen⟩ := (mem_Bwd _ _ _ _ _).1 ht
    exact ⟨z :: l, isLW_cons hl htz, by simp; omega⟩

theorem fwd_zero (g : Sample n) (τ : ℝ) (x : Fin n) : 1 ≤ (Fwd g τ x 0).card := by
  apply Finset.card_pos.2
  refine ⟨x, ?_⟩
  rw [mem_Fwd]
  exact ⟨[x], isLW_single g τ x, by simp⟩

theorem bwd_zero (g : Sample n) (τ : ℝ) (y : Fin n) : 1 ≤ (Bwd g τ y 0).card := by
  apply Finset.card_pos.2
  refine ⟨y, ?_⟩
  rw [mem_Bwd]
  exact ⟨[y], isLW_single g τ y, by simp⟩

theorem big_of_growth (F : ℕ → Finset (Fin n)) (hn : 1 ≤ n)
    (h : ∀ k, 2 ^ k ≤ (F k).card ∨ n < 4 * (F k).card) : n < 4 * (F (Nat.clog 2 n)).card := by
  rcases h (Nat.clog 2 n) with h' | h'
  · have := Nat.le_pow_clog (by norm_num : 1 < 2) n
    omega
  · exact h'

/-- Deterministic core of Lemma 6.9: out- and in-expansion of light arcs for sets of size at
most `n/4` plus a light arc between any two disjoint sets of size `> n/4` give light walks of
at most `2⌈log₂ n⌉ + 1` arcs between all ordered pairs. -/
theorem det_connect (g : Sample n) (τ : ℝ) (hn : 1 ≤ n)
    (hout : ∀ T : Finset (Fin n), 1 ≤ T.card → 4 * T.card ≤ n →
      2 * T.card ≤ (T ∪ NOut g τ T).card)
    (hin : ∀ T : Finset (Fin n), 1 ≤ T.card → 4 * T.card ≤ n →
      2 * T.card ≤ (T ∪ NIn g τ T).card)
    (hjoin : ∀ P Q : Finset (Fin n), Disjoint P Q → n < 4 * P.card → n < 4 * Q.card →
      ∃ a ∈ P, ∃ b ∈ Q, Lt g τ a b) :
    ∀ x y : Fin n, ∃ l, IsLW g τ x y l ∧ l.length ≤ 2 * Nat.clog 2 n + 2 := by
  intro x y
  set K := Nat.clog 2 n
  have hF := big_of_growth (fun k => Fwd g τ x k) hn
    (growth _ _ hout (fwd_zero g τ x) (fwd_step g τ x))
  have hB := big_of_growth (fun k => Bwd g τ y k) hn
    (growth _ _ hin (bwd_zero g τ y) (bwd_step g τ y))
  by_cases hd : Disjoint (Fwd g τ x K) (Bwd g τ y K)
  · obtain ⟨a, ha, b, hb, hab⟩ := hjoin _ _ hd hF hB
    obtain ⟨l₁, hl₁, hlen₁⟩ := (mem_Fwd _ _ _ _ _).1 ha
    obtain ⟨l₂, hl₂, hlen₂⟩ := (mem_Bwd _ _ _ _ _).1 hb
    exact ⟨l₁ ++ l₂, isLW_append hl₁ hl₂ hab, by simp; omega⟩
  · obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.1 hd
    obtain ⟨l₁, hl₁, hlen₁⟩ := (mem_Fwd _ _ _ _ _).1 hz1
    obtain ⟨l₂, hl₂, hlen₂⟩ := (mem_Bwd _ _ _ _ _).1 hz2
    obtain ⟨l, hl, hlen⟩ := isLW_glue hl₁ hl₂
    exact ⟨l, hl, by omega⟩

/-- A light walk is a walk of the sample's graph whose arcs have weight `≤ τ`. -/
theorem isLW_to_walk {g : Sample n} {τ : ℝ} {x y : Fin n} {l : List (Fin n)}
    (h : IsLW g τ x y l) :
    g.graph.IsWalkFrom x y l ∧ l.IsChain (fun a b => g.2 (a, b) ≤ τ) := by
  obtain ⟨hne, hh, hl, hc⟩ := h
  refine ⟨⟨⟨hne, hc.imp ?_⟩, hh, hl⟩, hc.imp fun a b h => h.2.2⟩
  intro a b hab
  simp only [WDigraph.Adj, Sample.graph, if_pos (And.intro hab.1 hab.2.1)]; rfl

end ExactDynamicSSSP.ExpectedUpdate.L69


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.L69

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

/-- No light arc among the pairs of `A`. -/
def Ev (τ : ℝ) (A : Finset (Fin n × Fin n)) : Set (Sample n) :=
  {g | ∀ e ∈ A, e ∈ g.1 → τ < g.2 e}

/-- Small sets `T` with an enlargement `W ⊇ T`, `|W| = 2|T|`. -/
def I1 (n : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  Finset.univ.filter fun p => p.1 ⊆ p.2 ∧ p.2.card = 2 * p.1.card ∧ 1 ≤ p.1.card ∧
    4 * p.1.card ≤ n

/-- Disjoint pairs of large sets. -/
def I2 (n : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  Finset.univ.filter fun p => Disjoint p.1 p.2 ∧ n < 4 * p.1.card ∧ n < 4 * p.2.card

theorem not_Ev {τ : ℝ} {A : Finset (Fin n × Fin n)} {g : Sample n} (h : g ∉ Ev τ A) :
    ∃ e ∈ A, e ∈ g.1 ∧ g.2 e ≤ τ := by
  simp only [Ev, Set.mem_ofPred_eq, not_forall, not_lt] at h
  obtain ⟨e, he, h1, h2⟩ := h
  exact ⟨e, he, h1, h2⟩

theorem good_of_not_bad (g : Sample n) (τ : ℝ) (hn : 1 ≤ n)
    (h1 : ∀ p ∈ I1 n, g ∉ Ev τ (p.1 ×ˢ p.2ᶜ))
    (h2 : ∀ p ∈ I1 n, g ∉ Ev τ (p.2ᶜ ×ˢ p.1))
    (h3 : ∀ p ∈ I2 n, g ∉ Ev τ (p.1 ×ˢ p.2)) :
    ∀ x y : Fin n, ∃ l : List (Fin n), g.graph.IsWalkFrom x y l ∧
      WDigraph.hops l ≤ 2 * Nat.clog 2 n + 1 ∧ l.IsChain (fun a b => g.2 (a, b) ≤ τ) := by
  have hout : ∀ T : Finset (Fin n), 1 ≤ T.card → 4 * T.card ≤ n →
      2 * T.card ≤ (T ∪ NOut g τ T).card := by
    intro T hT1 hT4
    by_contra hlt
    push Not at hlt
    obtain ⟨W, hW1, -, hW3⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (T ∪ NOut g τ T)) hlt.le (by simp; omega)
    have hp : (T, W) ∈ I1 n := by
      simp only [I1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.subset_union_left.trans hW1, hW3, hT1, hT4⟩
    obtain ⟨e, he, heg, hew⟩ := not_Ev (h1 _ hp)
    rw [Finset.mem_product, Finset.mem_compl] at he
    have hne : e.1 ≠ e.2 := fun h => he.2 (h ▸ hW1 (Finset.mem_union_left _ he.1))
    have : e.2 ∈ NOut g τ T := (mem_NOut _ _ _ _).2 ⟨e.1, he.1, heg, hne, hew⟩
    exact he.2 (hW1 (Finset.mem_union_right _ this))
  have hin : ∀ T : Finset (Fin n), 1 ≤ T.card → 4 * T.card ≤ n →
      2 * T.card ≤ (T ∪ NIn g τ T).card := by
    intro T hT1 hT4
    by_contra hlt
    push Not at hlt
    obtain ⟨W, hW1, -, hW3⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (T ∪ NIn g τ T)) hlt.le (by simp; omega)
    have hp : (T, W) ∈ I1 n := by
      simp only [I1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.subset_union_left.trans hW1, hW3, hT1, hT4⟩
    obtain ⟨e, he, heg, hew⟩ := not_Ev (h2 _ hp)
    rw [Finset.mem_product, Finset.mem_compl] at he
    have hne : e.1 ≠ e.2 := fun h => he.1 (h ▸ hW1 (Finset.mem_union_left _ he.2))
    have : e.1 ∈ NIn g τ T := (mem_NIn _ _ _ _).2 ⟨e.2, he.2, heg, hne, hew⟩
    exact he.1 (hW1 (Finset.mem_union_right _ this))
  have hjoin : ∀ P Q : Finset (Fin n), Disjoint P Q → n < 4 * P.card → n < 4 * Q.card →
      ∃ a ∈ P, ∃ b ∈ Q, Lt g τ a b := by
    intro P Q hd hP hQ
    have hp : (P, Q) ∈ I2 n := by
      simp only [I2, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hd, hP, hQ⟩
    obtain ⟨e, he, heg, hew⟩ := not_Ev (h3 _ hp)
    rw [Finset.mem_product] at he
    have hne : e.1 ≠ e.2 := fun h => Finset.disjoint_left.1 hd he.1 (h ▸ he.2)
    exact ⟨e.1, he.1, e.2, he.2, heg, hne, hew⟩
  intro x y
  obtain ⟨l, hl, hlen⟩ := det_connect g τ hn hout hin hjoin x y
  obtain ⟨hw, hc⟩ := isLW_to_walk hl
  exact ⟨l, hw, by unfold WDigraph.hops; omega, hc⟩

/-! ## Real estimates -/

theorem term1 (L κ : ℝ) (hL : 0 < L) (hn : 2 ≤ n) (hκ : κ * ((n : ℝ) - 1) = 256 * L)
    (a m : ℕ) (ha : 1 ≤ a) (hm : n ≤ 2 * m + 1) :
    Real.exp (-κ * ((a * m : ℕ) : ℝ)) ≤ Real.exp (-L) ^ (125 + 3 * a) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hm' : (n : ℝ) ≤ 2 * m + 1 := by exact_mod_cast hm
  push_cast
  -- κ a m (n-1) = 256 L a m ≥ 128 L a (n-1) ≥ (125 + 3a) L (n-1)
  have key : (125 + 3 * (a : ℝ)) * L * ((n : ℝ) - 1) ≤ κ * (a * m) * ((n : ℝ) - 1) := by
    have e : κ * (a * m) * ((n : ℝ) - 1) = 256 * L * a * m := by
      rw [show κ * (a * m) * ((n : ℝ) - 1) = (κ * ((n : ℝ) - 1)) * (a * m) by ring, hκ]; ring
    rw [e]
    have h1 : 128 * L * a * ((n : ℝ) - 1) ≤ 256 * L * a * m := by
      have : 0 ≤ L * a := by positivity
      nlinarith
    have h2 : (125 + 3 * (a : ℝ)) * L * ((n : ℝ) - 1) ≤ 128 * L * a * ((n : ℝ) - 1) := by
      have : 0 ≤ L * ((n : ℝ) - 1) := by nlinarith
      nlinarith
    linarith
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have := le_of_mul_le_mul_right key hpos
  nlinarith

theorem term3 (L κ : ℝ) (hL : 0 < L) (hn : 2 ≤ n) (hκ : κ * ((n : ℝ) - 1) = 256 * L)
    (a b : ℕ) (ha : n < 4 * a) (hb : n < 4 * b) :
    Real.exp (-κ * ((a * b : ℕ) : ℝ)) ≤ Real.exp (-L) ^ (16 * n) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have ha' : (n : ℝ) + 1 ≤ 4 * a := by exact_mod_cast ha
  have hb' : (n : ℝ) + 1 ≤ 4 * b := by exact_mod_cast hb
  push_cast
  have key : 16 * (n : ℝ) * L * ((n : ℝ) - 1) ≤ κ * (a * b) * ((n : ℝ) - 1) := by
    have e : κ * (a * b) * ((n : ℝ) - 1) = 256 * L * a * b := by
      rw [show κ * (a * b) * ((n : ℝ) - 1) = (κ * ((n : ℝ) - 1)) * (a * b) by ring, hκ]; ring
    rw [e]
    have hab : ((n : ℝ) + 1) * ((n : ℝ) + 1) ≤ 16 * a * b := by nlinarith
    have : 16 * (n : ℝ) * ((n : ℝ) - 1) ≤ 16 * (16 * a * b) := by nlinarith
    nlinarith
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have := le_of_mul_le_mul_right key hpos
  nlinarith

theorem card_filter_card (k : ℕ) :
    ((Finset.univ : Finset (Finset (Fin n))).filter fun W => W.card = k).card = n.choose k := by
  have : ((Finset.univ : Finset (Finset (Fin n))).filter fun W => W.card = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext W; simp [Finset.mem_powersetCard]
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem sum1 (hn : 1 ≤ n) :
    ∑ p ∈ I1 n, ((n : ℝ)⁻¹) ^ (125 + 3 * p.1.card) ≤ 3 * ((n : ℝ)⁻¹) ^ 125 := by
  set r : ℝ := (n : ℝ)⁻¹ with hr
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : 0 ≤ r := by positivity
  have hnr1 : (n : ℝ) * r = 1 := by rw [hr]; field_simp
  calc ∑ p ∈ I1 n, r ^ (125 + 3 * p.1.card)
      ≤ ∑ p ∈ (Finset.univ : Finset (Finset (Fin n))) ×ˢ (Finset.univ : Finset (Finset (Fin n))),
          (if p.2.card = 2 * p.1.card then r ^ (125 + 3 * p.1.card) else 0) := by
        rw [I1, ← Finset.univ_product_univ, Finset.sum_filter]
        apply Finset.sum_le_sum
        intro p _
        split_ifs with h1 h2 <;> first | exact le_rfl | positivity | exact absurd h1.2.1 h2
    _ = ∑ T : Finset (Fin n), ∑ W : Finset (Fin n),
          (if W.card = 2 * T.card then r ^ (125 + 3 * T.card) else 0) := Finset.sum_product _ _ _
    _ = ∑ T : Finset (Fin n), (n.choose (2 * T.card) : ℝ) * r ^ (125 + 3 * T.card) := by
        refine Finset.sum_congr rfl (fun T _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          card_filter_card]
    _ ≤ ∑ T : Finset (Fin n), r ^ 125 * r ^ T.card := by
        apply Finset.sum_le_sum
        intro T _
        have hc : (n.choose (2 * T.card) : ℝ) ≤ (n : ℝ) ^ (2 * T.card) := by
          exact_mod_cast Nat.choose_le_pow n _
        calc (n.choose (2 * T.card) : ℝ) * r ^ (125 + 3 * T.card)
            ≤ (n : ℝ) ^ (2 * T.card) * r ^ (125 + 3 * T.card) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = ((n : ℝ) * r) ^ (2 * T.card) * (r ^ 125 * r ^ T.card) := by ring
          _ = r ^ 125 * r ^ T.card := by rw [hnr1]; ring
    _ = r ^ 125 * (1 + r) ^ n := by
        rw [← Finset.mul_sum]
        congr 1
        have := Finset.sum_pow_mul_eq_add_pow r 1 (Finset.univ : Finset (Fin n))
        simp only [one_pow, mul_one, Finset.powerset_univ, Finset.card_univ,
          Fintype.card_fin] at this
        rw [this, add_comm]
    _ ≤ r ^ 125 * 3 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc (1 + r) ^ n ≤ (Real.exp r) ^ n := by
              apply pow_le_pow_left₀ (by positivity)
              have := Real.add_one_le_exp r; linarith
          _ = Real.exp 1 := by rw [← Real.exp_nat_mul, hnr1]
          _ ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this; linarith
    _ = 3 * r ^ 125 := by ring

theorem sum3 (hn : 4 ≤ n) :
    ∑ _p ∈ I2 n, ((n : ℝ)⁻¹) ^ (16 * n) ≤ ((n : ℝ)⁻¹) ^ 20 := by
  set r : ℝ := (n : ℝ)⁻¹ with hr
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by rw [hr]; apply inv_le_one_of_one_le₀; linarith
  have h4r : 4 * r ≤ 1 := by rw [hr]; rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact hnr
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((I2 n).card : ℝ) ≤ 4 ^ n := by
    have : (I2 n).card ≤ 4 ^ n := by
      calc (I2 n).card ≤ (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).card :=
            Finset.card_filter_le _ _
        _ = 4 ^ n := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
              ← mul_pow]; norm_num
    exact_mod_cast this
  calc ((I2 n).card : ℝ) * r ^ (16 * n) ≤ 4 ^ n * r ^ (16 * n) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (4 * r * r ^ 15) ^ n := by
        rw [mul_pow, mul_pow, ← pow_mul, show 16 * n = n + 15 * n by ring, pow_add]; ring
    _ ≤ (r ^ 15) ^ n := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith [pow_nonneg hr0 15]
    _ = r ^ (15 * n) := by rw [← pow_mul]
    _ ≤ r ^ 20 := pow_le_pow_of_le_one hr0 hr1 (by omega)

end ExactDynamicSSSP.ExpectedUpdate.L69


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.L69

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem ww_le (g : Sample n) (τ : ℝ) : ∀ l : List (Fin n),
    l.IsChain (fun a b => g.graph.Adj a b) → l.IsChain (fun a b => g.2 (a, b) ≤ τ) →
      g.graph.walkWeight l ≤ ((l.length - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal τ
  | [], _, _ => by simp [WDigraph.walkWeight]
  | [a], _, _ => by simp [WDigraph.walkWeight]
  | a :: b :: l, h1, h2 => by
    rw [List.isChain_cons_cons] at h1 h2
    have ih := ww_le g τ (b :: l) h1.2 h2.2
    rw [WDigraph.walkWeight]
    have he : g.graph.ewt a b ≤ ENNReal.ofReal τ := by
      by_cases hc : (a, b) ∈ g.1 ∧ a ≠ b
      · have : g.graph.ewt a b = ENNReal.ofReal (g.2 (a, b)) := by
          simp only [WDigraph.ewt, Sample.graph, if_pos hc]; rfl
        rw [this]; exact ENNReal.ofReal_le_ofReal h2.1
      · have := h1.1
        simp only [WDigraph.Adj, Sample.graph, if_neg hc] at this
        exact (Bool.false_ne_true this).elim
    calc g.graph.ewt a b + g.graph.walkWeight (b :: l)
        ≤ ENNReal.ofReal τ + ((((b :: l).length - 1 : ℕ)) : ℝ≥0∞) * ENNReal.ofReal τ :=
          add_le_add he ih
      _ = (((a :: b :: l).length - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal τ := by
          simp only [List.length_cons, Nat.add_sub_cancel]
          push_cast; ring

theorem lemma69 (C : ℝ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n → ∀ j : ℕ,
      512 * n * Real.log n ≤ j → j ≤ numPairs n →
        gnm n C j {g | ¬ ∀ x y : Fin n, ∃ l : List (Fin n), g.graph.IsWalkFrom x y l ∧
            WDigraph.hops l ≤ 2 * Nat.clog 2 n + 1 ∧
            l.IsChain (fun a b => g.2 (a, b) ≤ C * (512 * n * Real.log n / j))} ≤
          ENNReal.ofReal (c * (n : ℝ) ^ (-20 : ℝ)) ∧
        ∀ g : Sample n, (∀ x y : Fin n, ∃ l : List (Fin n), g.graph.IsWalkFrom x y l ∧
            WDigraph.hops l ≤ 2 * Nat.clog 2 n + 1 ∧
            l.IsChain (fun a b => g.2 (a, b) ≤ C * (512 * n * Real.log n / j))) →
          ∀ x y : Fin n, g.graph.dist x y ≤
            ENNReal.ofReal (C * (512 * n * Real.log n / j) * ((2 * Nat.clog 2 n + 1 : ℕ) : ℝ)) := by
  refine ⟨7, by norm_num, 4, ?_⟩
  intro n hn4 _ j hj hjN
  set θ := 512 * (n : ℝ) * Real.log n / j with hθ
  set τ := C * θ with hτ
  refine ⟨?_, ?_⟩
  · have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hnpos : (0 : ℝ) < n := by linarith
    have hL : 0 < Real.log n := Real.log_pos hn1
    have hjpos : (0 : ℝ) < j := lt_of_lt_of_le (by positivity) hj
    have h0 : 0 ≤ θ := by positivity
    have h1 : θ ≤ 1 := (div_le_one hjpos).2 hj
    have hNpos : 0 < numPairs n := by unfold numPairs; apply Nat.mul_pos <;> omega
    set κ := θ * j / (2 * numPairs n) with hκdef
    have hNcast : ((numPairs n : ℕ) : ℝ) = n * ((n : ℝ) - 1) := by
      unfold numPairs; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
    have hκ : κ * ((n : ℝ) - 1) = 256 * Real.log n := by
      have hn1' : (n : ℝ) - 1 ≠ 0 := by linarith
      rw [hκdef, hNcast, hθ]; field_simp; ring
    have hr : Real.exp (-Real.log n) = (n : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hnpos]
    have hsub : {g : Sample n | ¬ ∀ x y : Fin n, ∃ l : List (Fin n), g.graph.IsWalkFrom x y l ∧
        WDigraph.hops l ≤ 2 * Nat.clog 2 n + 1 ∧
        l.IsChain (fun a b => g.2 (a, b) ≤ τ)} ⊆
        ((⋃ p ∈ I1 n, Ev τ (p.1 ×ˢ p.2ᶜ)) ∪ (⋃ p ∈ I1 n, Ev τ (p.2ᶜ ×ˢ p.1))) ∪
          (⋃ p ∈ I2 n, Ev τ (p.1 ×ˢ p.2)) := by
      intro g hg
      by_contra hU
      apply hg
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hU
      exact good_of_not_bad g τ (by omega) (fun p hp => hU.1.1 p hp) (fun p hp => hU.1.2 p hp)
        (fun p hp => hU.2 p hp)
    have hEv : ∀ A : Finset (Fin n × Fin n), A ⊆ offDiagPairs n →
        gnm n C j (Ev τ A) ≤ ENNReal.ofReal (Real.exp (-κ * A.card)) :=
      fun A hA => noLight_le hC A hA j hjN hNpos θ h0 h1
    have hoff : ∀ P Q : Finset (Fin n), Disjoint P Q → P ×ˢ Q ⊆ offDiagPairs n := by
      intro P Q hd e he
      rw [Finset.mem_product] at he
      simp only [offDiagPairs, Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact fun h => Finset.disjoint_left.1 hd he.1 (h ▸ he.2)
    have hdis : ∀ p ∈ I1 n, Disjoint p.1 p.2ᶜ := by
      intro p hp
      simp only [I1, Finset.mem_filter] at hp
      exact Finset.disjoint_left.2 (fun a ha hc => (Finset.mem_compl.1 hc) (hp.2.1 ha))
    have hdata : ∀ p ∈ I1 n, (p.2ᶜ).card = n - 2 * p.1.card ∧ 1 ≤ p.1.card ∧ 4 * p.1.card ≤ n := by
      intro p hp
      simp only [I1, Finset.mem_filter] at hp
      refine ⟨?_, hp.2.2.2.1, hp.2.2.2.2⟩
      rw [Finset.card_compl, Fintype.card_fin, hp.2.2.1]
    have hS1 : gnm n C j (⋃ p ∈ I1 n, Ev τ (p.1 ×ˢ p.2ᶜ)) ≤
        ∑ p ∈ I1 n, ENNReal.ofReal (((n : ℝ)⁻¹) ^ (125 + 3 * p.1.card)) := by
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      refine (hEv _ (hoff _ _ (hdis p hp))).trans (ENNReal.ofReal_le_ofReal ?_)
      obtain ⟨hc, ha, h4⟩ := hdata p hp
      rw [Finset.card_product, hc, ← hr]
      exact term1 _ κ hL (by omega) hκ _ _ ha (by omega)
    have hS2 : gnm n C j (⋃ p ∈ I1 n, Ev τ (p.2ᶜ ×ˢ p.1)) ≤
        ∑ p ∈ I1 n, ENNReal.ofReal (((n : ℝ)⁻¹) ^ (125 + 3 * p.1.card)) := by
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      refine (hEv _ (hoff _ _ (hdis p hp).symm)).trans (ENNReal.ofReal_le_ofReal ?_)
      obtain ⟨hc, ha, h4⟩ := hdata p hp
      rw [Finset.card_product, hc, Nat.mul_comm, ← hr]
      exact term1 _ κ hL (by omega) hκ _ _ ha (by omega)
    have hS3 : gnm n C j (⋃ p ∈ I2 n, Ev τ (p.1 ×ˢ p.2)) ≤
        ∑ p ∈ I2 n, ENNReal.ofReal (((n : ℝ)⁻¹) ^ (16 * n)) := by
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      simp only [I2, Finset.mem_filter] at hp
      refine (hEv _ (hoff _ _ hp.2.1)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Finset.card_product, ← hr]
      exact term3 _ κ hL (by omega) hκ _ _ hp.2.2.1 hp.2.2.2
    have hnn : ∀ k : ℕ, 0 ≤ ((n : ℝ)⁻¹) ^ k := fun k => by positivity
    calc gnm n C j _ ≤ gnm n C j (((⋃ p ∈ I1 n, Ev τ (p.1 ×ˢ p.2ᶜ)) ∪
            (⋃ p ∈ I1 n, Ev τ (p.2ᶜ ×ˢ p.1))) ∪ (⋃ p ∈ I2 n, Ev τ (p.1 ×ˢ p.2))) :=
          measure_mono hsub
      _ ≤ gnm n C j (⋃ p ∈ I1 n, Ev τ (p.1 ×ˢ p.2ᶜ)) + gnm n C j (⋃ p ∈ I1 n, Ev τ (p.2ᶜ ×ˢ p.1))
            + gnm n C j (⋃ p ∈ I2 n, Ev τ (p.1 ×ˢ p.2)) :=
          (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ ≤ ENNReal.ofReal (∑ p ∈ I1 n, ((n : ℝ)⁻¹) ^ (125 + 3 * p.1.card)) +
            ENNReal.ofReal (∑ p ∈ I1 n, ((n : ℝ)⁻¹) ^ (125 + 3 * p.1.card)) +
            ENNReal.ofReal (∑ p ∈ I2 n, ((n : ℝ)⁻¹) ^ (16 * n)) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => hnn _),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => hnn _)]
          exact add_le_add (add_le_add hS1 hS2) hS3
      _ ≤ ENNReal.ofReal (3 * ((n : ℝ)⁻¹) ^ 125) + ENNReal.ofReal (3 * ((n : ℝ)⁻¹) ^ 125) +
            ENNReal.ofReal (((n : ℝ)⁻¹) ^ 20) := by
          gcongr
          · exact sum1 (by omega)
          · exact sum1 (by omega)
          · exact sum3 hn4
      _ ≤ ENNReal.ofReal (7 * (n : ℝ) ^ (-20 : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnpos.le,
            Real.rpow_natCast, ← inv_pow]
          have hr0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
          have hr1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1.le
          have : ((n : ℝ)⁻¹) ^ 125 ≤ ((n : ℝ)⁻¹) ^ 20 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
          linarith
  · intro g hgood x y
    obtain ⟨l, hw, hh, hc⟩ := hgood x y
    calc g.graph.dist x y ≤ g.graph.walkWeight l := by
          unfold WDigraph.dist; exact iInf₂_le l hw
      _ ≤ ((l.length - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal τ := ww_le g τ l hw.1.2 hc
      _ ≤ ((2 * Nat.clog 2 n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal τ := by
          gcongr; exact hh
      _ = ENNReal.ofReal (τ * ((2 * Nat.clog 2 n + 1 : ℕ) : ℝ)) := by
          rw [ENNReal.ofReal_mul' (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm]

end ExactDynamicSSSP.ExpectedUpdate.L69

open ExactDynamicSSSP.ExpectedUpdate in
theorem solution (C : ℝ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n → ∀ j : ℕ,
      512 * n * Real.log n ≤ j → j ≤ numPairs n →
        gnm n C j {g | ¬ ∀ x y : Fin n, ∃ l : List (Fin n), g.graph.IsWalkFrom x y l ∧
            WDigraph.hops l ≤ 2 * Nat.clog 2 n + 1 ∧
            l.IsChain (fun a b => g.2 (a, b) ≤ C * (512 * n * Real.log n / j))} ≤
          ENNReal.ofReal (c * (n : ℝ) ^ (-20 : ℝ)) ∧
        ∀ g : Sample n, (∀ x y : Fin n, ∃ l : List (Fin n), g.graph.IsWalkFrom x y l ∧
            WDigraph.hops l ≤ 2 * Nat.clog 2 n + 1 ∧
            l.IsChain (fun a b => g.2 (a, b) ≤ C * (512 * n * Real.log n / j))) →
          ∀ x y : Fin n, g.graph.dist x y ≤
            ENNReal.ofReal (C * (512 * n * Real.log n / j) * ((2 * Nat.clog 2 n + 1 : ℕ) : ℝ))
    :=
  ExactDynamicSSSP.ExpectedUpdate.L69.lemma69 C hC

