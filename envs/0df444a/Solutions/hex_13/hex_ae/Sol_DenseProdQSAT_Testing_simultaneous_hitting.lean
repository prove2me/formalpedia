-- Prove2me | solution 1 for DenseProdQSAT.Testing.simultaneous_hitting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:08:41.931483+00:00
-- url     : https://prove2.me/submissions/421bb32e-8714-45e0-b7a4-e1d4b2eb414a

import Theorems.hex_13.hex_7b.Thm_DenseProdQSAT_Testing_uniform_approximation
import Theorems.hex_55.hex_49.Thm_DenseProdQSAT_Testing_approx_bad_inclusions
import Theorems.hex_db.hex_e0.Thm_DenseProdQSAT_Testing_finite_range_sampling
import Theorems.hex_93.hex_f6.Thm_DenseProdQSAT_Testing_approximate_growth_poly

set_option autoImplicit false

namespace DenseProdQSAT.Testing.SH
open DenseProdQSAT.Testing

/-- `Finset.mem_filter` with an arbitrary (unified, not synthesized) decidability instance. -/
lemma mem_filter_any {α : Type} {p : α → Prop} (inst : DecidablePred p) {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

/-- Growth of the trace of a range family on a subset is at most the ambient growth. -/
lemma growth_subtype_le {V : Type} [Fintype V] [DecidableEq V] (G : Finset V)
    (ℛ : Set (Finset V)) (m : ℕ) :
    Growth {R' : Finset G | ∃ R ∈ ℛ, R' = R.subtype (· ∈ G)} m ≤ Growth ℛ m := by
  classical
  unfold Growth
  apply Finset.sup_le
  intro z _
  refine le_trans ?_ (Finset.le_sup (f := fun z => (TracePatterns ℛ z).card)
    (Finset.mem_univ (fun i => (z i).val)))
  apply Finset.card_le_card
  intro b hb
  unfold TracePatterns at hb ⊢
  obtain ⟨_, R', ⟨R, hR, rfl⟩, hb⟩ := (mem_filter_any _).1 hb
  refine (mem_filter_any _).2 ⟨Finset.mem_univ _, R, hR, fun i => ?_⟩
  rw [hb i]
  simp [Finset.mem_subtype]

/-- Lemma 4.2 on an arbitrary ground set `G`. -/
lemma ground_sampling {V : Type} [Fintype V] [DecidableEq V] (G : Finset V)
    (ℛ : Set (Finset V)) (hℛ : ∀ R ∈ ℛ, R ⊆ G) (α : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (m : ℕ) (hm : 1 ≤ m) (hmG : m ≤ G.card) (hαm : 8 ≤ α * m) :
    SubsetProbability G m (fun C => ∃ R ∈ ℛ, α * G.card ≤ (R.card : ℝ) ∧ Disjoint C R) ≤
      2 * Growth ℛ (2 * m) * Real.exp (-α * m / 4) := by
  classical
  have hGne : G.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨g0, hg0⟩ := hGne
  have : Nonempty G := ⟨⟨g0, hg0⟩⟩
  set ℛ' : Set (Finset G) := {R' : Finset G | ∃ R ∈ ℛ, R' = R.subtype (· ∈ G)} with hℛ'
  have hcardG : Fintype.card G = G.card := Fintype.card_coe G
  have h := finite_range_sampling ℛ' α hα hα1 m hm (by rw [hcardG]; exact hmG) hαm
  have hgrowth : (Growth ℛ' (2 * m) : ℝ) ≤ Growth ℛ (2 * m) := by
    exact_mod_cast growth_subtype_le G ℛ (2 * m)
  refine le_trans ?_ (h.trans ?_)
  · unfold SubsetProbability
    rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, hcardG]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn (fun C => C.subtype (· ∈ G))
    · intro C hC
      obtain ⟨hC1, R, hR, hRc, hdisj⟩ := (mem_filter_any _).1 hC
      obtain ⟨hCG, hCm⟩ := Finset.mem_powersetCard.1 hC1
      refine (mem_filter_any _).2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩,
        R.subtype (· ∈ G), ⟨R, hR, rfl⟩, ?_, ?_⟩
      · rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx => hCG hx), hCm]
      · rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx => hℛ R hR hx)]
        simpa [hcardG] using hRc
      · rw [Finset.disjoint_left]
        intro x hx hx'
        rw [Finset.mem_subtype] at hx hx'
        exact Finset.disjoint_left.mp hdisj hx hx'
    · intro C₁ h₁ C₂ h₂ he
      have h₁' := Finset.mem_powersetCard.1 ((mem_filter_any _).1 h₁).1
      have h₂' := Finset.mem_powersetCard.1 ((mem_filter_any _).1 h₂).1
      have e1 := Finset.subtype_map_of_mem (p := (· ∈ G)) (fun x hx => h₁'.1 hx)
      have e2 := Finset.subtype_map_of_mem (p := (· ∈ G)) (fun x hx => h₂'.1 hx)
      simp only at he
      rw [← e1, ← e2, he]
  · have := Real.exp_pos (-α * m / 4)
    nlinarith

open Classical in
/-- Conditioning on `S ⊆ C`, then Lemma 4.2 on the ground set `univ \ S`. -/
lemma per_list_count {n : ℕ} (c : ℕ) (S : Finset (Fin n)) (ℛ : Set (Finset (Fin n)))
    (hℛ : ∀ R ∈ ℛ, R ⊆ Finset.univ \ S) (α : ℝ) (hα : 0 < α) (hm1 : 1 ≤ c - S.card)
    (hcn : c ≤ n) (hSc : S.card ≤ c) (hαm : 8 ≤ α * ((c - S.card : ℕ) : ℝ)) :
    ((((Finset.univ : Finset (Fin n)).powersetCard c).filter (fun C => S ⊆ C ∧
      ∃ R ∈ ℛ, α * n < (R.card : ℝ) ∧ Disjoint C R)).card : ℝ) ≤
      ((n - S.card).choose (c - S.card) : ℝ) *
        (2 * Growth ℛ (2 * (c - S.card)) * Real.exp (-α * ((c - S.card : ℕ) : ℝ) / 4)) := by
  set G : Finset (Fin n) := Finset.univ \ S with hG
  set m := c - S.card with hm
  have hGcard : G.card = n - S.card := by
    rw [hG, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hRle : ∀ R ∈ ℛ, (R.card : ℝ) ≤ G.card := fun R hR => by
    exact_mod_cast Finset.card_le_card (hℛ R hR)
  have hGn : (G.card : ℝ) ≤ n := by
    rw [hGcard]; exact_mod_cast Nat.sub_le _ _
  have hstep : (((Finset.univ : Finset (Fin n)).powersetCard c).filter (fun C => S ⊆ C ∧
      ∃ R ∈ ℛ, α * n < (R.card : ℝ) ∧ Disjoint C R)).card ≤
      ((G.powersetCard m).filter (fun C => ∃ R ∈ ℛ, α * G.card ≤ (R.card : ℝ) ∧
        Disjoint C R)).card := by
    apply Finset.card_le_card_of_injOn (fun C => C \ S)
    · intro C hC
      obtain ⟨hC1, hSC, R, hR, hRc, hdisj⟩ := (mem_filter_any _).1 hC
      obtain ⟨_, hCc⟩ := Finset.mem_powersetCard.1 hC1
      refine (mem_filter_any _).2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩, R, hR, ?_, ?_⟩
      · exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      · rw [Finset.card_sdiff_of_subset hSC, hCc]
      · have : α * G.card ≤ α * n := mul_le_mul_of_nonneg_left hGn hα.le
        linarith
      · exact Disjoint.mono_left Finset.sdiff_subset hdisj
    · intro C₁ h₁ C₂ h₂ he
      have hS1 := ((mem_filter_any _).1 h₁).2.1
      have hS2 := ((mem_filter_any _).1 h₂).2.1
      simp only at he
      rw [← Finset.sdiff_union_of_subset hS1, ← Finset.sdiff_union_of_subset hS2, he]
  have hpos : 0 ≤ 2 * (Growth ℛ (2 * m) : ℝ) * Real.exp (-α * (m : ℝ) / 4) := by positivity
  by_cases hα1 : α < 1
  · have hmG : m ≤ G.card := by rw [hGcard]; omega
    have h := ground_sampling G ℛ hℛ α hα hα1 m hm1 hmG hαm
    unfold SubsetProbability at h
    rw [Finset.card_powersetCard] at h
    have hchpos : (0 : ℝ) < (G.card.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmG
    rw [div_le_iff₀ hchpos] at h
    rw [← hGcard]
    refine (Nat.cast_le.mpr hstep).trans ?_
    convert h.trans (le_of_eq (mul_comm _ _)) using 3
    · rfl
    · ext C; rw [mem_filter_any, mem_filter_any]
  · have hempty : (((Finset.univ : Finset (Fin n)).powersetCard c).filter (fun C => S ⊆ C ∧
        ∃ R ∈ ℛ, α * n < (R.card : ℝ) ∧ Disjoint C R)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro C hC
      obtain ⟨_, _, R, hR, hRc, _⟩ := (mem_filter_any _).1 hC
      have h1 := hRle R hR
      have : (n : ℝ) ≤ α * n := by
        have : (0 : ℝ) ≤ n := by positivity
        nlinarith
      linarith
    rw [hempty, Nat.cast_zero]
    positivity

lemma descFactorial_choose_identity (n c t : ℕ) (htc : t ≤ c) (hcn : c ≤ n) :
    (n.descFactorial t : ℝ) * ((n - t).choose (c - t) : ℝ) =
      (n.choose c : ℝ) * (c.descFactorial t : ℝ) := by
  have h1 := Nat.choose_mul (n := n) (k := c) (s := t) htc
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have h2 : (n.choose c : ℝ) * (c.choose t : ℝ) = (n.choose t : ℝ) * ((n - t).choose (c - t) : ℝ) := by
    exact_mod_cast h1
  push_cast
  linear_combination (t.factorial : ℝ) * h2.symm

open Classical in
/-- Union bound over scales and ordered supports (counting form). -/
lemma union_bound {n : ℕ} (c J T : ℕ) (hc : c ≤ n) (hT : T ≤ c)
    (ℛ : ℕ → List (Fin n) → Set (Finset (Fin n))) (α : ℕ → ℝ) (B : ℕ → ℝ)
    (hB0 : ∀ t, 0 ≤ B t)
    (hB : ∀ i ∈ Finset.Icc 1 J, ∀ F : List (Fin n), F.Nodup → F.length ≤ T →
      ((((Finset.univ : Finset (Fin n)).powersetCard c).filter (fun C => F.toFinset ⊆ C ∧
        ∃ R ∈ ℛ i F, α F.length * n < (R.card : ℝ) ∧ Disjoint C R)).card : ℝ) ≤
        ((n - F.length).choose (c - F.length) : ℝ) * B F.length) :
    SubsetProbability Finset.univ c (fun C => ∃ i ∈ Finset.Icc 1 J, ∃ F : List (Fin n),
      F.Nodup ∧ F.length ≤ T ∧ F.toFinset ⊆ C ∧
        ∃ R ∈ ℛ i F, α F.length * n < (R.card : ℝ) ∧ Disjoint C R) ≤
      ∑ i ∈ Finset.Icc 1 J, ∑ t ∈ Finset.range (T + 1), (c : ℝ) ^ t * B t := by
  unfold SubsetProbability
  have hcn : c ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hc
  have hchpos : (0 : ℝ) < (n.choose c : ℝ) := by exact_mod_cast Nat.choose_pos hc
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, div_le_iff₀ hchpos]
  let E : ℕ → (t : ℕ) → (Fin t ↪ Fin n) → Finset (Finset (Fin n)) := fun i t f =>
    ((Finset.univ : Finset (Fin n)).powersetCard c).filter (fun C =>
      (List.ofFn f).toFinset ⊆ C ∧
        ∃ R ∈ ℛ i (List.ofFn f), α (List.ofFn f).length * n < (R.card : ℝ) ∧ Disjoint C R)
  have hsub : ((Finset.univ.powersetCard c).filter (fun C => ∃ i ∈ Finset.Icc 1 J,
      ∃ F : List (Fin n), F.Nodup ∧ F.length ≤ T ∧ F.toFinset ⊆ C ∧
        ∃ R ∈ ℛ i F, α F.length * n < (R.card : ℝ) ∧ Disjoint C R)) ⊆
      (Finset.Icc 1 J).biUnion (fun i => (Finset.range (T + 1)).biUnion (fun t =>
        (Finset.univ : Finset (Fin t ↪ Fin n)).biUnion (fun f => E i t f))) := by
    intro C hC
    obtain ⟨hC1, i, hi, F, hnd, hlen, hFC, R, hR, hRc, hdisj⟩ := (mem_filter_any _).1 hC
    rw [Finset.mem_biUnion]
    refine ⟨i, hi, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨F.length, Finset.mem_range.2 (by omega), ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨⟨F.get, List.nodup_iff_injective_get.mp hnd⟩, Finset.mem_univ _, ?_⟩
    have hof : List.ofFn (⟨F.get, List.nodup_iff_injective_get.mp hnd⟩ : Fin F.length ↪ Fin n) = F :=
      List.ofFn_get F
    refine (mem_filter_any _).2 ⟨hC1, ?_⟩
    rw [hof]
    exact ⟨hFC, R, hR, hRc, hdisj⟩
  have hcardE : ∀ i ∈ Finset.Icc 1 J, ∀ t ∈ Finset.range (T + 1), ∀ f : Fin t ↪ Fin n,
      ((E i t f).card : ℝ) ≤ ((n - t).choose (c - t) : ℝ) * B t := by
    intro i hi t ht f
    have hnd : (List.ofFn f).Nodup := List.nodup_ofFn.mpr f.injective
    have hlen : (List.ofFn f).length = t := List.length_ofFn
    have := hB i hi (List.ofFn f) hnd (by rw [hlen]; exact Nat.lt_succ_iff.mp (Finset.mem_range.1 ht))
    rw [hlen] at this
    simpa [E, hlen] using this
  calc _ ≤ (((Finset.Icc 1 J).biUnion (fun i => (Finset.range (T + 1)).biUnion (fun t =>
        (Finset.univ : Finset (Fin t ↪ Fin n)).biUnion (fun f => E i t f)))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.Icc 1 J, ∑ t ∈ Finset.range (T + 1), ∑ f : Fin t ↪ Fin n,
        ((E i t f).card : ℝ) := by
        refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
        push_cast
        apply Finset.sum_le_sum; intro i _
        refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
        push_cast
        apply Finset.sum_le_sum; intro t _
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.Icc 1 J, ∑ t ∈ Finset.range (T + 1), ∑ _f : Fin t ↪ Fin n,
        ((n - t).choose (c - t) : ℝ) * B t := by
        apply Finset.sum_le_sum; intro i hi
        apply Finset.sum_le_sum; intro t ht
        apply Finset.sum_le_sum; intro f _
        exact hcardE i hi t ht f
    _ = ∑ i ∈ Finset.Icc 1 J, ∑ t ∈ Finset.range (T + 1),
        (n.choose c : ℝ) * ((c.descFactorial t : ℝ) * B t) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro t ht
        have htc : t ≤ c := by have := Finset.mem_range.1 ht; omega
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, descFactorial_choose_identity n c t htc hc]
        ring
    _ ≤ ∑ i ∈ Finset.Icc 1 J, ∑ t ∈ Finset.range (T + 1),
        (n.choose c : ℝ) * ((c : ℝ) ^ t * B t) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro t _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (hB0 t)
        exact_mod_cast Nat.descFactorial_le_pow c t
    _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro t _
        ring

end DenseProdQSAT.Testing.SH

namespace DenseProdQSAT.Testing.SH
open DenseProdQSAT.Testing

lemma log_le_div_add_log (x M : ℝ) (hx : 0 < x) (hM : 0 < M) :
    Real.log x ≤ x / M + Real.log M := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hM)
  rw [Real.log_div hx.ne' hM.ne'] at h
  linarith

/-- Basic size estimates in terms of `ℓ = log (2/ε)`. -/
lemma ell_facts (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (1 : ℝ) / 2 ≤ Real.log (2 / ε) ∧ ε⁻¹ ≤ Real.exp (Real.log (2 / ε)) ∧
      Real.log (2 / ε) ≤ Real.exp (Real.log (2 / ε)) := by
  have h2 : (2 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9
    linarith
  · rw [Real.exp_log (by positivity)]
    rw [inv_eq_one_div]; apply div_le_div_of_nonneg_right (by norm_num) hε.le
  · have := Real.add_one_le_exp (Real.log (2 / ε)); linarith

lemma scaleCount_le (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (ScaleCount ε : ℝ) ≤ 4 + 2 * Real.log (2 / ε) ∧
      (2 : ℝ) ^ ScaleCount ε < 32 / ε := by
  have hl2 := Real.log_two_gt_d9
  have hlog2pos : 0 < Real.log 2 := by linarith
  have h16 : Real.log (16 / ε) = 3 * Real.log 2 + Real.log (2 / ε) := by
    rw [show (16 : ℝ) / ε = 2 ^ 3 * (2 / ε) by ring, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]; norm_num
  have hpos : 0 ≤ Real.log (16 / ε) / Real.log 2 := by
    apply div_nonneg _ hlog2pos.le
    apply Real.log_nonneg; rw [le_div_iff₀ hε]; linarith
  have hJ : (ScaleCount ε : ℝ) < Real.log (16 / ε) / Real.log 2 + 1 := by
    unfold ScaleCount; exact Nat.ceil_lt_add_one hpos
  have hell : 0 ≤ Real.log (2 / ε) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hε]; linarith
  refine ⟨?_, ?_⟩
  · rw [h16, add_div, mul_div_assoc, div_self hlog2pos.ne'] at hJ
    have : Real.log (2 / ε) / Real.log 2 ≤ 2 * Real.log (2 / ε) := by
      rw [div_le_iff₀ hlog2pos]; nlinarith
    linarith
  · have hJ2 : (ScaleCount ε : ℝ) * Real.log 2 < Real.log (32 / ε) := by
      have h32 : Real.log (32 / ε) = Real.log (16 / ε) + Real.log 2 := by
        rw [show (32 : ℝ) / ε = (16 / ε) * 2 by ring, Real.log_mul (by positivity) (by norm_num)]
      rw [h32]
      have := (lt_div_iff₀ hlog2pos).mp (by linarith : (ScaleCount ε : ℝ) - 1 < Real.log (16 / ε) / Real.log 2)
      nlinarith
    have : (2 : ℝ) ^ ScaleCount ε = Real.exp ((ScaleCount ε : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
    rw [this, ← Real.exp_log (by positivity : (0:ℝ) < 32 / ε)]
    exact Real.exp_lt_exp.mpr hJ2

lemma term_bound (c B X x a JT : ℝ) (t E : ℕ) (hc0 : 0 ≤ c) (hcB : c ≤ B) (hX0 : 0 ≤ X)
    (hXB : X ≤ B) (hB1 : 1 ≤ B) (ha : (t + 1) * x ≤ a)
    (hY : B ^ (E + 1) * Real.exp (-x) ≤ 1 / (8 * JT)) (hJT : 1 ≤ JT) :
    c ^ t * (2 * X ^ (E * (t + 1)) * Real.exp (-a)) ≤ 1 / (4 * JT) := by
  have hY0 : 0 ≤ B ^ (E + 1) * Real.exp (-x) := by positivity
  have hY1 : B ^ (E + 1) * Real.exp (-x) ≤ 1 :=
    hY.trans (by rw [div_le_one (by positivity)]; linarith)
  have hexp : Real.exp (-a) ≤ Real.exp (-x) ^ (t + 1) := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast
    linarith [show ((t:ℝ) + 1) * (-x) = -((t + 1) * x) by ring]
  have hpow1 : c ^ t ≤ B ^ t := pow_le_pow_left₀ hc0 hcB t
  have hpow2 : X ^ (E * (t + 1)) ≤ B ^ (E * (t + 1)) := pow_le_pow_left₀ hX0 hXB _
  have hBt : B ^ t * B ^ (E * (t + 1)) ≤ B ^ ((E + 1) * (t + 1)) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by nlinarith)
  have hpos := Real.exp_pos (-x)
  calc c ^ t * (2 * X ^ (E * (t + 1)) * Real.exp (-a))
      ≤ B ^ t * (2 * B ^ (E * (t + 1)) * Real.exp (-x) ^ (t + 1)) := by gcongr
    _ = 2 * ((B ^ t * B ^ (E * (t + 1))) * Real.exp (-x) ^ (t + 1)) := by ring
    _ ≤ 2 * (B ^ ((E + 1) * (t + 1)) * Real.exp (-x) ^ (t + 1)) := by gcongr
    _ = 2 * (B ^ (E + 1) * Real.exp (-x)) ^ (t + 1) := by rw [pow_mul, ← mul_pow]
    _ ≤ 2 * (B ^ (E + 1) * Real.exp (-x)) := by
        have := pow_le_of_le_one hY0 hY1 (by omega : t + 1 ≠ 0); linarith
    _ ≤ 2 * (1 / (8 * JT)) := by linarith
    _ = 1 / (4 * JT) := by field_simp; ring

lemma key_log (S ℓ lA lM A D E1 P0 P1 εc : ℝ) (hD : 1 ≤ D) (hE1 : 1 ≤ E1) (hℓ : 1 / 2 ≤ ℓ)
    (hP0 : 0 ≤ P0) (hP1 : 0 ≤ P1) (hlA0 : 0 ≤ lA) (hS : S ≤ P0 + P1 * ℓ + E1 * lA)
    (hlA : lA ≤ (A + 1) / (2 * D * E1) + lM) (hA : D * (2 * P0 + P1 + 2 * E1 * lM + 2) ≤ A)
    (hεc : A * ℓ ≤ εc) : S ≤ 2 * εc / D := by
  have hDpos : 0 < D := by linarith
  have h1 : 2 * E1 * lA ≤ (A + 1) / D + 2 * E1 * lM := by
    have e : 2 * E1 * ((A + 1) / (2 * D * E1)) = (A + 1) / D := by
      field_simp
    have := mul_le_mul_of_nonneg_left hlA (by linarith : (0:ℝ) ≤ 2 * E1)
    rw [mul_add, e] at this; linarith
  have h2 : (A + 1) / D ≤ A / D + 1 := by
    rw [add_div]
    have : 1 / D ≤ 1 := by rw [div_le_one hDpos]; linarith
    linarith
  have h3 : 2 * P0 + P1 + 2 * E1 * lM + 2 ≤ A / D := by
    rw [le_div_iff₀ hDpos]; linarith
  have hf : 2 * P0 + P1 + 2 * E1 * lA ≤ 2 * A / D := by
    have : 2 * A / D = A / D + A / D := by ring
    linarith
  have h4 : P0 + P1 * ℓ + E1 * lA ≤ (2 * P0 + P1 + 2 * E1 * lA) * ℓ := by
    nlinarith [mul_nonneg hP0 (by linarith : (0:ℝ) ≤ 2 * ℓ - 1),
      mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ E1) hlA0) (by linarith : (0:ℝ) ≤ 2 * ℓ - 1)]
  have h5 : (2 * P0 + P1 + 2 * E1 * lA) * ℓ ≤ 2 * A / D * ℓ :=
    mul_le_mul_of_nonneg_right hf (by linarith)
  have h6 : 2 * A / D * ℓ ≤ 2 * εc / D := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hDpos]; nlinarith
  linarith

lemma floor_T_lt (d : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (⌊4 * Real.exp d / Tau (ScaleCount ε)⌋₊ : ℝ) < 128 * Real.exp d / ε := by
  have h2J := (scaleCount_le ε hε hε1).2
  have hTau : 4 * Real.exp d / Tau (ScaleCount ε) = 4 * Real.exp d * 2 ^ ScaleCount ε := by
    unfold Tau; rw [inv_pow, div_inv_eq_mul]
  rw [hTau]
  calc (⌊4 * Real.exp d * 2 ^ ScaleCount ε⌋₊ : ℝ) ≤ 4 * Real.exp d * 2 ^ ScaleCount ε :=
        Nat.floor_le (by positivity)
    _ < 4 * Real.exp d * (32 / ε) := by gcongr
    _ = 128 * Real.exp d / ε := by ring

lemma approxSize_le (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ ApproxSize K ε ∧
      (ApproxSize K ε : ℝ) ≤ (K + 1) * Real.exp (4 * Real.log (2 / ε)) := by
  obtain ⟨hℓh, hεinv, hℓe⟩ := ell_facts ε hε hε1
  have hℓpos : 0 < Real.log (2 / ε) := by linarith
  refine ⟨?_, ?_⟩
  · unfold ApproxSize
    have : 0 < K * ε⁻¹ ^ 3 * Real.log (2 / ε) := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
  · have h1 : (ApproxSize K ε : ℝ) < K * ε⁻¹ ^ 3 * Real.log (2 / ε) + 1 := by
      unfold ApproxSize; exact Nat.ceil_lt_add_one (by positivity)
    have h3 : ε⁻¹ ^ 3 * Real.log (2 / ε) ≤ Real.exp (4 * Real.log (2 / ε)) := by
      have e4 : Real.exp (4 * Real.log (2 / ε)) =
          Real.exp (Real.log (2 / ε)) ^ 3 * Real.exp (Real.log (2 / ε)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
      rw [e4]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hεinv 3) hℓe hℓpos.le (by positivity)
    have h4 : 1 ≤ Real.exp (4 * Real.log (2 / ε)) := Real.one_le_exp (by positivity)
    have : K * (ε⁻¹ ^ 3 * Real.log (2 / ε)) ≤ K * Real.exp (4 * Real.log (2 / ε)) :=
      mul_le_mul_of_nonneg_left h3 hK.le
    nlinarith

lemma sampleSize_facts (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    A * Real.log (2 / ε) ≤ ε * SampleSize A ε ∧
      (SampleSize A ε : ℝ) ≤ (A + 1) * Real.exp (2 * Real.log (2 / ε)) := by
  obtain ⟨hℓh, hεinv, hℓe⟩ := ell_facts ε hε hε1
  have hℓpos : 0 < Real.log (2 / ε) := by linarith
  have hclow : A * ε⁻¹ * Real.log (2 / ε) ≤ SampleSize A ε := by
    unfold SampleSize; exact Nat.le_ceil _
  have hchigh : (SampleSize A ε : ℝ) < A * ε⁻¹ * Real.log (2 / ε) + 1 := by
    unfold SampleSize; exact Nat.ceil_lt_add_one (by positivity)
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hclow hε.le
    rw [show ε * (A * ε⁻¹ * Real.log (2 / ε)) = A * Real.log (2 / ε) by field_simp] at this
    exact this
  · have h3 : ε⁻¹ * Real.log (2 / ε) ≤ Real.exp (2 * Real.log (2 / ε)) := by
      rw [two_mul, Real.exp_add]
      exact mul_le_mul hεinv hℓe hℓpos.le (by positivity)
    have h4 : 1 ≤ Real.exp (2 * Real.log (2 / ε)) := Real.one_le_exp (by positivity)
    have : A * (ε⁻¹ * Real.log (2 / ε)) ≤ A * Real.exp (2 * Real.log (2 / ε)) :=
      mul_le_mul_of_nonneg_left h3 hA.le
    nlinarith

lemma scaleCount_pos (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : 1 ≤ ScaleCount ε := by
  unfold ScaleCount
  apply Nat.one_le_iff_ne_zero.mpr
  apply (Nat.ceil_pos.mpr _).ne'
  apply div_pos _ (Real.log_pos (by norm_num))
  apply Real.log_pos; rw [lt_div_iff₀ hε]; linarith

set_option maxHeartbeats 1000000 in
/-- The arithmetic of §4.2.4: an explicit admissible constant `A₀`. -/
lemma arith_main (k d : ℕ) (hd : 1 ≤ d) (K Cg : ℝ) (hK : 0 < K) (hCg : 1 ≤ Cg) (E : ℕ) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      1 ≤ SampleSize A ε ∧ 2 * ⌊4 * Real.exp d / Tau (ScaleCount ε)⌋₊ ≤ SampleSize A ε ∧
      ∀ t : ℕ, t ≤ ⌊4 * Real.exp d / Tau (ScaleCount ε)⌋₊ →
        8 ≤ ε * (t + 1) / (128 * Real.exp d) * ((SampleSize A ε - t : ℕ) : ℝ) ∧
        (SampleSize A ε : ℝ) ^ t * (2 * (Cg * ((ApproxSize K ε * d ^ (k - 1) : ℕ) : ℝ) *
          ((2 * (SampleSize A ε - t) : ℕ) : ℝ)) ^ (E * (t + 1)) *
          Real.exp (-(ε * (t + 1) / (128 * Real.exp d)) * ((SampleSize A ε - t : ℕ) : ℝ) / 4))
          ≤ 1 / (4 * ScaleCount ε * (⌊4 * Real.exp d / Tau (ScaleCount ε)⌋₊ + 1)) := by
  obtain ⟨ed, hed⟩ : ∃ x, Real.exp d = x := ⟨_, rfl⟩
  have hed1 : 1 ≤ ed := hed ▸ Real.one_le_exp (by positivity)
  have hlogEd : Real.log ed = d := by rw [← hed, Real.log_exp]
  obtain ⟨E1, hE1⟩ : ∃ x : ℝ, (E : ℝ) + 1 = x := ⟨_, rfl⟩
  have hE11 : 1 ≤ E1 := by rw [← hE1]; have := (Nat.cast_nonneg E : (0:ℝ) ≤ E); linarith
  obtain ⟨P0, hP0⟩ : ∃ x : ℝ, Real.log 8 + Real.log 129 + 4 + d + E1 * (Real.log 2 +
      Real.log Cg + Real.log (K + 1) + ((k - 1 : ℕ) : ℝ) * Real.log d) = x := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ x : ℝ, 3 + 6 * E1 = x := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ x : ℝ, 2048 * ed = x := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [← hD]; linarith
  obtain ⟨lM, hlM⟩ : ∃ x : ℝ, Real.log (2 * D * E1) = x := ⟨_, rfl⟩
  have hlM0 : 0 ≤ lM := by rw [← hlM]; apply Real.log_nonneg; nlinarith
  have hP00 : 0 ≤ P0 := by
    have h8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    have h129 : 0 ≤ Real.log 129 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hc : 0 ≤ Real.log Cg := Real.log_nonneg hCg
    have hk : 0 ≤ Real.log (K + 1) := Real.log_nonneg (by linarith)
    have hdd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
    have hkd : 0 ≤ ((k - 1 : ℕ) : ℝ) * Real.log d := by positivity
    have := mul_nonneg (by linarith : (0:ℝ) ≤ E1)
      (by linarith : (0:ℝ) ≤ Real.log 2 + Real.log Cg + Real.log (K + 1) +
        ((k - 1 : ℕ) : ℝ) * Real.log d)
    have : (0:ℝ) ≤ d := by positivity
    rw [← hP0]; linarith
  have hP10 : 0 ≤ P1 := by rw [← hP1]; linarith
  refine ⟨D * (2 * P0 + P1 + 2 * E1 * lM + 2), by positivity, ?_⟩
  intro A hA ε hε hε1
  rw [hed]
  have hX : 2 ≤ 2 * P0 + P1 + 2 * E1 * lM + 2 := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ E1) hlM0; linarith
  have hAD : 2 * D ≤ A := by
    have := mul_le_mul_of_nonneg_left hX (by linarith : (0:ℝ) ≤ D); linarith
  have hApos : 0 < A := by linarith
  obtain ⟨hℓh, hεinv, hℓe⟩ := ell_facts ε hε hε1
  obtain ⟨hJle, -⟩ := scaleCount_le ε hε hε1
  have hJ1 := scaleCount_pos ε hε hε1
  have hTlt := floor_T_lt d ε hε hε1
  rw [hed] at hTlt
  obtain ⟨hL1, hLle⟩ := approxSize_le K ε hK hε hε1
  obtain ⟨hεc, hcle⟩ := sampleSize_facts A ε hApos hε hε1
  generalize Real.log (2 / ε) = ℓ at *
  generalize SampleSize A ε = c at *
  generalize ⌊4 * ed / Tau (ScaleCount ε)⌋₊ = T at *
  generalize ScaleCount ε = J at *
  generalize ApproxSize K ε = L at *
  have hℓpos : 0 < ℓ := by linarith
  have hεcD : D ≤ ε * c := by nlinarith
  have hcpos : (0:ℝ) < c := by
    by_contra h; push Not at h; nlinarith
  have hc1 : 1 ≤ c := by exact_mod_cast hcpos
  have h2Tc : 2 * T ≤ c := by
    have h1 : ε * (2 * T) < 256 * ed := by
      have := mul_lt_mul_of_pos_left hTlt hε
      rw [show ε * (128 * ed / ε) = 128 * ed by field_simp] at this; linarith
    have h2 : ε * (2 * (T : ℝ)) < ε * c := by linarith
    have := lt_of_mul_lt_mul_left h2 hε.le
    exact_mod_cast this.le
  refine ⟨hc1, h2Tc, fun t ht => ?_⟩
  have htc : t ≤ c := by omega
  have hmc : (c : ℝ) ≤ 2 * ((c - t : ℕ) : ℝ) := by
    rw [Nat.cast_sub htc]
    have : (2 * t : ℝ) ≤ c := by
      have : 2 * t ≤ c := by omega
      exact_mod_cast this
    linarith
  have hαm : ε * c * (t + 1) / (256 * ed) ≤
      ε * (t + 1) / (128 * ed) * ((c - t : ℕ) : ℝ) := by
    have e1 : ε * c * (t + 1) / (256 * ed) = (ε * (t + 1) / (128 * ed)) * ((c : ℝ) / 2) := by
      field_simp; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hαm
    rw [le_div_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ t + 1 := by have := (Nat.cast_nonneg t : (0:ℝ) ≤ t); linarith
    have : 2048 * ed * (t + 1) ≤ ε * c * (t + 1) := by
      rw [hD]; exact mul_le_mul_of_nonneg_right hεcD (by positivity)
    have : 2048 * ed ≤ 2048 * ed * (t + 1) := le_mul_of_one_le_right (by positivity) ‹_›
    linarith
  · have hNpos : 1 ≤ L * d ^ (k - 1) := Nat.mul_pos (by omega) (pow_pos (by omega) _)
    have hN1 : (1:ℝ) ≤ ((L * d ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast hNpos
    generalize hNdef : ((L * d ^ (k - 1) : ℕ) : ℝ) = N at hN1 ⊢
    have hc1r : (1 : ℝ) ≤ c := by exact_mod_cast hc1
    have hB1 : 1 ≤ 2 * Cg * N * c := by
      calc (1:ℝ) = 1 * 1 * 1 * 1 := by norm_num
        _ ≤ 2 * Cg * N * c := by gcongr; norm_num
    have hcB : (c : ℝ) ≤ 2 * Cg * N * c := by
      have : 1 ≤ 2 * Cg * N := by nlinarith
      nlinarith
    have hXB : Cg * N * ((2 * (c - t) : ℕ) : ℝ) ≤ 2 * Cg * N * c := by
      have : ((2 * (c - t) : ℕ) : ℝ) ≤ 2 * c := by
        push_cast [Nat.cast_sub htc]; have := (Nat.cast_nonneg t : (0:ℝ) ≤ t); linarith
      have hCN : 0 ≤ Cg * N := by positivity
      calc Cg * N * ((2 * (c - t) : ℕ) : ℝ) ≤ Cg * N * (2 * c) :=
            mul_le_mul_of_nonneg_left this hCN
        _ = 2 * Cg * N * c := by ring
    have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    have hT0 : (0 : ℝ) ≤ T := by positivity
    -- logarithmic bookkeeping
    have hlogJ : Real.log J ≤ 3 + 2 * ℓ := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < J); linarith
    have hlogT : Real.log ((T : ℝ) + 1) ≤ Real.log 129 + d + ℓ := by
      have hT1 : (T : ℝ) + 1 ≤ 129 * ed * Real.exp ℓ := by
        have h1 : (T : ℝ) ≤ 128 * ed * Real.exp ℓ := by
          have : 128 * ed / ε ≤ 128 * ed * Real.exp ℓ := by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hεinv (by positivity)
          linarith
        have h2 : 1 ≤ ed * Real.exp ℓ := by
          have := Real.one_le_exp hℓpos.le; nlinarith
        linarith
      calc Real.log ((T : ℝ) + 1) ≤ Real.log (129 * ed * Real.exp ℓ) :=
            Real.log_le_log (by positivity) hT1
        _ = Real.log 129 + d + ℓ := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num)
              (by positivity), hlogEd, Real.log_exp]
    have hlogN : Real.log N ≤ Real.log (K + 1) + 4 * ℓ + ((k - 1 : ℕ) : ℝ) * Real.log d := by
      have hL1r : (1:ℝ) ≤ L := by exact_mod_cast hL1
      have hNe : N = (L : ℝ) * (d : ℝ) ^ (k - 1) := by rw [← hNdef]; push_cast; ring
      rw [hNe, Real.log_mul (by linarith) (by positivity), Real.log_pow]
      have := Real.log_le_log (by linarith) hLle
      rw [Real.log_mul (by linarith) (by positivity), Real.log_exp] at this
      linarith
    have hlogc : Real.log c ≤ Real.log (A + 1) + 2 * ℓ := by
      calc Real.log c ≤ Real.log ((A + 1) * Real.exp (2 * ℓ)) :=
            Real.log_le_log (by linarith) hcle
        _ = _ := by rw [Real.log_mul (by linarith) (by positivity), Real.log_exp]
    have hlogB : Real.log (2 * Cg * N * c) =
        Real.log 2 + Real.log Cg + Real.log N + Real.log c := by
      rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by positivity)
        (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have hlA0 : 0 ≤ Real.log (A + 1) := Real.log_nonneg (by linarith)
    have hlA : Real.log (A + 1) ≤ (A + 1) / (2 * D * E1) + lM := by
      rw [← hlM]; exact log_le_div_add_log _ _ (by linarith) (by positivity)
    have hS : Real.log (8 * (J * (T + 1)) * (2 * Cg * N * c) ^ (E + 1)) ≤
        P0 + P1 * ℓ + E1 * Real.log (A + 1) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num)
        (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, hlogB]
      have hEc : ((E + 1 : ℕ) : ℝ) = E1 := by push_cast; exact hE1
      rw [hEc]
      have hin : Real.log 2 + Real.log Cg + Real.log N + Real.log c ≤
          Real.log 2 + Real.log Cg + Real.log (K + 1) + ((k - 1 : ℕ) : ℝ) * Real.log d +
            Real.log (A + 1) + 6 * ℓ := by linarith
      have := mul_le_mul_of_nonneg_left hin (by linarith : (0:ℝ) ≤ E1)
      rw [← hP0, ← hP1]
      nlinarith
    have hkey := key_log _ ℓ _ lM A D E1 P0 P1 (ε * c) hD1 hE11 hℓh hP00 hP10 hlA0 hS hlA
      hA hεc
    have hY : (2 * Cg * N * c) ^ (E + 1) * Real.exp (-(2 * (ε * c) / D)) ≤
        1 / (8 * (J * (T + 1))) := by
      have hZ := Real.exp_le_exp.mpr hkey
      rw [Real.exp_log (by positivity)] at hZ
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    have ha : ((t : ℝ) + 1) * (2 * (ε * c) / D) ≤
        ε * (t + 1) / (128 * ed) * ((c - t : ℕ) : ℝ) / 4 := by
      have : ((t : ℝ) + 1) * (2 * (ε * c) / D) = ε * c * (t + 1) / (256 * ed) / 4 := by
        rw [← hD]; field_simp; ring
      rw [this]; linarith
    have h := term_bound (c : ℝ) (2 * Cg * N * c) (Cg * N * ((2 * (c - t) : ℕ) : ℝ))
      (2 * (ε * c) / D) (ε * (t + 1) / (128 * ed) * ((c - t : ℕ) : ℝ) / 4) (J * (T + 1)) t E
      (by positivity) hcB (by positivity) hXB hB1 ha hY (one_le_mul_of_one_le_of_one_le hJr (by linarith))
    exact (le_of_eq (by ring)).trans (h.trans (le_of_eq (by ring)))

end DenseProdQSAT.Testing.SH

namespace DenseProdQSAT.Testing.SH
open DenseProdQSAT.Testing

lemma subsetProb_mono' {U : Type} [Fintype U] [DecidableEq U] (g : Finset U) (m : ℕ)
    (E E' : Finset U → Prop) (h : ∀ C, E C → E' C) :
    SubsetProbability g m E ≤ SubsetProbability g m E' := by
  classical
  unfold SubsetProbability
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro C hC
  rw [Finset.mem_filter] at hC ⊢
  exact ⟨hC.1, h C hC.2⟩

lemma subsetProb_add_compl' {U : Type} [Fintype U] [DecidableEq U] (g : Finset U) (m : ℕ)
    (E : Finset U → Prop) (hm : m ≤ g.card) :
    SubsetProbability g m E + SubsetProbability g m (fun C => ¬ E C) = 1 := by
  classical
  unfold SubsetProbability
  have hpos : ((g.powersetCard m).card : ℝ) ≠ 0 := by
    rw [Finset.card_powersetCard]
    exact_mod_cast (Nat.choose_pos hm).ne'
  rw [← add_div, div_eq_one_iff_eq hpos]
  have := Finset.card_filter_add_card_filter_not (s := g.powersetCard m) E
  norm_cast
  convert this using 3
  exact Finset.filter_congr_decidable _ _ _

lemma tau_anti' {i j : ℕ} (h : i ≤ j) : Tau j ≤ Tau i := by
  unfold Tau
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- **Generic form of Lemma 3.2.** The simultaneous hitting property follows from
(i) the conclusion of Lemma 4.11 (uniform approximation with sample size `ApproxSize K ε`), and
(ii) any growth bound of the shape `(Cg · N · m)^{E (|F|+1)}` with `N = L d^{k-1}`
for the approximate bad-set ranges. -/
theorem hitting_of_growth (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) (K : ℝ) (hK : 0 < K)
    (hUA : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      1 ≤ ApproxSize K ε ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (Φ : Instance n k d)
      (F : List (Fin n)), F.Nodup →
      (F.length : ℝ) ≤ 4 * Real.exp d / Tau (ScaleCount ε) + 1 →
      ∃ Q : ApproximatingCollection n k (ApproxSize K ε) F.toFinset,
        ∀ ψ : States n d, IsLocal Φ F ψ →
          |ApproxPotential Φ F ψ Q - Potential Φ F ψ| ≤
            ε / 256 * (n : ℝ) ^ (k - 1))
    (Cg : ℝ) (hCg : 1 ≤ Cg) (E : ℕ)
    (hG : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ (n L : ℕ), 1 ≤ n → 1 ≤ L → ∀ (Φ : Instance n k d)
      (Q : CollectionFamily n k L) (i : ℕ), i ∈ Finset.Icc 1 (ScaleCount ε) →
      ∀ (F : List (Fin n)), F.Nodup →
        (F.length : ℝ) ≤ 4 * Real.exp d / Tau (ScaleCount ε) →
      ∀ (m : ℕ), 1 ≤ m →
        (Growth (ApproxRanges Φ Q F i) m : ℝ) ≤
          (Cg * ((L * d ^ (k - 1) : ℕ) : ℝ) * m) ^ (E * (F.length + 1))) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (A : ℝ), A₀ ≤ A → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      1 ≤ SampleSize A ε ∧ ∀ (n : ℕ), 1 ≤ n → SampleSize A ε ≤ n →
      ∀ Φ : Instance n k d,
        3 / 4 ≤ SubsetProbability Finset.univ (SampleSize A ε) (fun C =>
          ∀ (i : ℕ), i ∈ Finset.Icc 1 (ScaleCount ε) →
          ∀ (F : List (Fin n)) (ψ : States n d), IsLocal Φ F ψ → F.toFinset ⊆ C →
            (F.length : ℝ) ≤ 4 * Real.exp d / Tau i →
            ε * n * (F.length + 1) / (128 * Real.exp d) < (BadSet Φ F ψ i).card →
            ¬ Disjoint C (BadSet Φ F ψ (i + 1))) := by
  classical
  obtain ⟨A₀, hA₀, harith⟩ := arith_main k d hd K Cg hK hCg E
  refine ⟨A₀, hA₀, fun A hA ε hε hε1 => ?_⟩
  obtain ⟨hc1, h2Tc, hterm⟩ := harith A hA ε hε hε1
  refine ⟨hc1, fun n hn hcn Φ => ?_⟩
  obtain ⟨hL1, hUAn⟩ := hUA ε hε hε1
  set L := ApproxSize K ε with hLdef
  set c := SampleSize A ε with hcdef
  set J := ScaleCount ε with hJdef
  set T := ⌊4 * Real.exp d / Tau J⌋₊ with hTdef
  -- the accurate family of approximating collections (Lemma 4.11)
  let Q : CollectionFamily n k L := fun F =>
    if h : F.Nodup ∧ (F.length : ℝ) ≤ 4 * Real.exp d / Tau J + 1 then
      Classical.choose (hUAn n hn Φ F h.1 h.2)
    else ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ => by simp⟩
  have hQ : AccurateFamily Φ ε Q := by
    intro F ψ hloc hlen
    have h : F.Nodup ∧ (F.length : ℝ) ≤ 4 * Real.exp d / Tau J + 1 := ⟨hloc.1, hlen⟩
    have hQF : Q F = Classical.choose (hUAn n hn Φ F h.1 h.2) := dif_pos h
    rw [hQF]
    exact Classical.choose_spec (hUAn n hn Φ F h.1 h.2) ψ hloc
  -- the bad event
  let α : ℕ → ℝ := fun t => ε * (t + 1) / (128 * Real.exp d)
  let ℛ : ℕ → List (Fin n) → Set (Finset (Fin n)) := fun i F => ApproxRanges Φ Q F i
  let B : ℕ → ℝ := fun t => 2 * (Cg * ((L * d ^ (k - 1) : ℕ) : ℝ) *
    ((2 * (c - t) : ℕ) : ℝ)) ^ (E * (t + 1)) *
    Real.exp (-(ε * (t + 1) / (128 * Real.exp d)) * ((c - t : ℕ) : ℝ) / 4)
  have hTauJ : 0 < Tau J := by unfold Tau; positivity
  have hfail : ∀ C : Finset (Fin n), ¬ (∀ (i : ℕ), i ∈ Finset.Icc 1 J →
          ∀ (F : List (Fin n)) (ψ : States n d), IsLocal Φ F ψ → F.toFinset ⊆ C →
            (F.length : ℝ) ≤ 4 * Real.exp d / Tau i →
            ε * n * (F.length + 1) / (128 * Real.exp d) < (BadSet Φ F ψ i).card →
            ¬ Disjoint C (BadSet Φ F ψ (i + 1))) →
      (∃ i ∈ Finset.Icc 1 J, ∃ F : List (Fin n),
        F.Nodup ∧ F.length ≤ T ∧ F.toFinset ⊆ C ∧
          ∃ R ∈ ℛ i F, α F.length * n < (R.card : ℝ) ∧ Disjoint C R) := by
    intro C hC
    push Not at hC
    obtain ⟨i, hi, F, ψ, hloc, hFC, hlen, hbig, hdisj⟩ := hC
    have hiJ : i ≤ J := (Finset.mem_Icc.mp hi).2
    have hlenJ : (F.length : ℝ) ≤ 4 * Real.exp d / Tau J := by
      refine hlen.trans ?_
      apply div_le_div_of_nonneg_left (by positivity) hTauJ (tau_anti' hiJ)
    have hincl := approx_bad_inclusions hn hk hd hL1 Φ ε hε hε1 Q hQ F ψ hloc hlenJ i hi
    refine ⟨i, hi, F, hloc.1, Nat.le_floor hlenJ, hFC, ApproxBadSet Φ Q F ψ i,
      ⟨ψ, hloc, rfl⟩, ?_, hdisj.mono_right hincl.2⟩
    have hcard : ((BadSet Φ F ψ i).card : ℝ) ≤ (ApproxBadSet Φ Q F ψ i).card := by
      exact_mod_cast Finset.card_le_card hincl.1
    have : α F.length * n = ε * n * (F.length + 1) / (128 * Real.exp d) := by
      simp only [α]; ring
    rw [this]; linarith
  -- union bound
  have hTc : T ≤ c := by omega
  have hB0 : ∀ t, 0 ≤ B t := fun t => by simp only [B]; positivity
  have hUB := union_bound c J T hcn hTc ℛ α B hB0 (by
    intro i hi F hnd hlenT
    have hcardF : F.toFinset.card = F.length := List.toFinset_card_of_nodup hnd
    have hm1 : 1 ≤ c - F.length := by omega
    have hlenJ : (F.length : ℝ) ≤ 4 * Real.exp d / Tau J := by
      have : (F.length : ℝ) ≤ T := by exact_mod_cast hlenT
      exact this.trans (Nat.floor_le (by positivity))
    have hℛ : ∀ R ∈ ℛ i F, R ⊆ Finset.univ \ F.toFinset := by
      rintro R ⟨ψ, -, rfl⟩
      unfold ApproxBadSet
      exact Finset.filter_subset _ _
    have hαm := (hterm F.length hlenT).1
    have hpl := per_list_count c F.toFinset (ℛ i F) hℛ (α F.length) (by simp only [α]; positivity)
      (by rw [hcardF]; exact hm1) hcn (by rw [hcardF]; omega)
      (by rw [hcardF]; exact hαm)
    rw [hcardF] at hpl
    refine hpl.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [B]
    have hg := hG ε hε hε1 n L hn hL1 Φ Q i hi F hnd hlenJ (2 * (c - F.length)) (by omega)
    gcongr)
  -- the per-term bound
  have hsum : ∑ i ∈ Finset.Icc 1 J, ∑ t ∈ Finset.range (T + 1), (c : ℝ) ^ t * B t ≤ 1 / 4 := by
    have hJ1 : 1 ≤ J := scaleCount_pos ε hε hε1
    calc ∑ i ∈ Finset.Icc 1 J, ∑ t ∈ Finset.range (T + 1), (c : ℝ) ^ t * B t
        ≤ ∑ i ∈ Finset.Icc 1 J, ∑ t ∈ Finset.range (T + 1),
            1 / (4 * (J : ℝ) * ((T : ℝ) + 1)) := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro t ht
          have htT : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          exact (hterm t htT).2
      _ = 1 / 4 := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Nat.card_Icc]
          simp only [nsmul_eq_mul, Nat.add_sub_cancel]
          have hJr : (0 : ℝ) < J := by exact_mod_cast hJ1
          push_cast
          field_simp
  -- conclude
  have hcomp := subsetProb_add_compl' (Finset.univ : Finset (Fin n)) c (fun C =>
          ∀ (i : ℕ), i ∈ Finset.Icc 1 J →
          ∀ (F : List (Fin n)) (ψ : States n d), IsLocal Φ F ψ → F.toFinset ⊆ C →
            (F.length : ℝ) ≤ 4 * Real.exp d / Tau i →
            ε * n * (F.length + 1) / (128 * Real.exp d) < (BadSet Φ F ψ i).card →
            ¬ Disjoint C (BadSet Φ F ψ (i + 1))) (by simpa using hcn)
  have hmono := subsetProb_mono' (Finset.univ : Finset (Fin n)) c _ _ hfail
  linarith

end DenseProdQSAT.Testing.SH

open DenseProdQSAT.Testing

/-- Lemma 4.12' (polynomial growth) implies the generic growth hypothesis of
`hitting_of_growth`, with `Cg = C` and exponent `2 d E`. -/
theorem solution (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (A : ℝ), A₀ ≤ A → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      1 ≤ SampleSize A ε ∧ ∀ (n : ℕ), 1 ≤ n → SampleSize A ε ≤ n →
      ∀ Φ : Instance n k d,
        3 / 4 ≤ SubsetProbability Finset.univ (SampleSize A ε) (fun C =>
          ∀ (i : ℕ), i ∈ Finset.Icc 1 (ScaleCount ε) →
          ∀ (F : List (Fin n)) (ψ : States n d), IsLocal Φ F ψ → F.toFinset ⊆ C →
            (F.length : ℝ) ≤ 4 * Real.exp d / Tau i →
            ε * n * (F.length + 1) / (128 * Real.exp d) < (BadSet Φ F ψ i).card →
            ¬ Disjoint C (BadSet Φ F ψ (i + 1))) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨K, hK, hUA⟩ := uniform_approximation k d hk hd1
  obtain ⟨C, hC, E', hE', hgrowth⟩ := approximate_growth_poly k d hk hd1
  refine DenseProdQSAT.Testing.SH.hitting_of_growth k d hk hd1 K hK hUA C hC (2 * d * E') ?_
  intro ε hε hε1 n L hn hL Φ Q i hi F hnd hlen m hm
  have hg := hgrowth ε hε hε1 n L hn hL Φ Q i hi F hnd hlen m hm
  refine hg.trans ?_
  have hN : (1 : ℝ) ≤ ((L * d ^ (k - 1) : ℕ) : ℝ) := by
    have : 1 ≤ L * d ^ (k - 1) := Nat.mul_pos (by omega) (pow_pos (by omega) _)
    exact_mod_cast this
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hE0 : E' ≠ 0 := by omega
  have hbase : C * ((L * d ^ (k - 1) : ℕ) : ℝ) ^ E' * m ≤
      (C * ((L * d ^ (k - 1) : ℕ) : ℝ) * m) ^ E' := by
    rw [mul_pow, mul_pow]
    have h1 : C ≤ C ^ E' := le_self_pow₀ hC hE0
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ E' := le_self_pow₀ hm1 hE0
    gcongr
  have hB1 : (1 : ℝ) ≤ C * ((L * d ^ (k - 1) : ℕ) : ℝ) * m := by
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  calc (C * ((L * d ^ (k - 1) : ℕ) : ℝ) ^ E' * m) ^ (2 * d * F.length)
      ≤ ((C * ((L * d ^ (k - 1) : ℕ) : ℝ) * m) ^ E') ^ (2 * d * F.length) :=
        pow_le_pow_left₀ (by positivity) hbase _
    _ = (C * ((L * d ^ (k - 1) : ℕ) : ℝ) * m) ^ (E' * (2 * d * F.length)) := by
        rw [← pow_mul]
    _ ≤ (C * ((L * d ^ (k - 1) : ℕ) : ℝ) * m) ^ (2 * d * E' * (F.length + 1)) := by
        apply pow_le_pow_right₀ hB1
        calc E' * (2 * d * F.length) = (2 * d * E') * F.length := by ring
          _ ≤ (2 * d * E') * (F.length + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
