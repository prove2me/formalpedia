-- Prove2me | solution 1 for CatalanHashing.Dynamic.theorem_1_4
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T10:36:17.631888+00:00
-- url     : https://prove2.me/submissions/bfcbb9c5-3afe-47a0-9528-c4a69cc28471

import Theorems.hex_56.hex_a3.Thm_CatalanHashing_Dynamic_graveyard_window_implementation

open CatalanHashing.Dynamic MeasureTheory
open scoped NNReal ENNReal

namespace GraveyardAccounting

private theorem span_le {N : ℕ} (hN : 1 ≤ N) (A : Finset (Fin N)) : cyclicSpan N A ≤ N := by
  unfold cyclicSpan
  split
  · exact Nat.zero_le _
  · exact Nat.sInf_le ⟨⟨0, hN⟩, fun _ _ => Nat.mod_lt _ hN⟩

private theorem trace_bounds {N w b : ℕ} (hN : 1 ≤ N) (D : Dictionary N w b) (ω : Omega w)
    (σ : List (Op w)) (M : Memory N w b) (g : GlobalState w) :
    (D.runFrom ω M g σ).length = σ.length ∧ ∀ p ∈ D.runFrom ω M g σ, p.2 ≤ N := by
  induction σ generalizing M g with
  | nil => simp [Dictionary.runFrom]
  | cons op ops ih =>
    let o := (D.prog op g).exec ω M
    obtain ⟨hlen,hcost⟩ := ih o.mem o.glob
    change ((o.ans, cyclicSpan N o.touched) :: D.runFrom ω o.mem o.glob ops).length = _ ∧ _
    constructor
    · simp [hlen]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hm
      · exact span_le hN _
      · exact hcost p hm

private theorem scan_facts {N w b : ℕ} (hN : 1 ≤ N) (D : Dictionary N w b)
    (σ : List (Op w)) (ω : Omega w) :
    D.totalCost σ ω = ∑ i, D.scanAt σ ω i ∧ ∀ i, D.scanAt σ ω i ≤ N := by
  obtain ⟨hlen,hcost⟩ := trace_bounds hN D ω σ (initialMemory N w b) []
  change (D.run ω σ).length = σ.length at hlen
  have listed : List.ofFn (D.scanAt σ ω) = (D.run ω σ).map Prod.snd := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i _ hj
      have hi : i < (D.run ω σ).length := by simpa using hj
      simp [Dictionary.scanAt, List.getElem?_eq_getElem hi]
  constructor
  · rw [Dictionary.totalCost, ← listed, Fin.sum_ofFn]
  · intro i
    have hi : i.val < (D.run ω σ).length := hlen.symm ▸ i.isLt
    simpa [Dictionary.scanAt, List.getElem?_eq_getElem hi] using
      hcost _ (List.getElem_mem hi)

/-- Every boundary consumes at least one increment of the monotone epoch index. -/
private theorem boundary_words {w : ℕ} (σ : List (Op w)) (T : ℕ) :
    (ordinaryIndices T σ)ᶜ.card * T ≤ rebuildPrefix σ σ.length := by
  let e := rebuildEpoch T σ
  have mono : Monotone e := monotone_nat_of_le_succ fun i => Nat.div_le_div_right (by
    simp only [rebuildPrefix, Finset.sum_range_succ]; omega)
  have telescope : (∑ i : Fin σ.length, (e (i.val + 1) - e i.val)) = e σ.length := by
    rw [Fin.sum_univ_eq_sum_range (fun i => e (i+1) - e i), Finset.sum_range_tsub mono]
    simp [e, rebuildEpoch, rebuildPrefix]
  have count : (ordinaryIndices T σ)ᶜ.card ≤ e σ.length := by
    rw [Finset.card_eq_sum_ones, ← telescope]
    calc
      _ ≤ ∑ i ∈ (ordinaryIndices T σ)ᶜ, (e (i.val+1) - e i.val) := by
        apply Finset.sum_le_sum
        intro i hi
        have hne : e i.val ≠ e (i.val+1) := by simpa [ordinaryIndices, e] using hi
        have hle : e i.val ≤ e (i.val+1) := mono (Nat.le_succ i.val)
        omega
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  exact (Nat.mul_le_mul_right T count).trans (Nat.div_mul_le_self _ _)

private theorem charge_le {w : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (S : LiveSet w)
    (op : Op w) (ha : OpAdmissible S op) :
    (op.rebuildWords : ℝ) ≤ ε * budget ε δ S op := by
  have update (s : ℕ) : (s : ℝ) ≤ ε * (s * logC s ^ (1 + δ) / ε) := by
    have hlog := Real.one_le_rpow (le_max_left 1 (Real.logb 2 s)) (by linarith : 0 ≤ 1+δ)
    have hm : (s : ℝ) * 1 ≤ s * logC s ^ (1+δ) := mul_le_mul_of_nonneg_left hlog (by positivity)
    calc
      (s : ℝ) ≤ s * logC s ^ (1+δ) := by simpa using hm
      _ = ε * (s * logC s ^ (1+δ) / ε) := by field_simp
  cases op with
  | insert k v => exact update _
  | delete k =>
    cases h : S.lookup k with
    | none => simp [OpAdmissible, h] at ha
    | some v =>
      simp only [Op.rebuildWords, budget, h]
      exact le_trans (by exact_mod_cast (Nat.le_add_right k.val.length v.length)) (update _)
  | query k =>
    simp only [Op.rebuildWords, Nat.cast_zero, budget]
    split <;> positivity

private theorem boundary_budget {w N L : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hL : 0 < L) (σ : List (Op w)) (hv : Valid N ε σ) :
    let T := ⌈ε * N / L⌉₊
    (((ordinaryIndices T σ)ᶜ.card * N : ℕ) : ℝ) ≤ L * totalBudget ε δ σ := by
  let T := ⌈ε * N / L⌉₊
  let R := (ordinaryIndices T σ)ᶜ.card
  have word_sum : rebuildPrefix σ σ.length = ∑ i : Fin σ.length, σ[i].rebuildWords := by
    rw [rebuildPrefix, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp
  have words : (rebuildPrefix σ σ.length : ℝ) ≤ ε * totalBudget ε δ σ := by
    rw [word_sum, Nat.cast_sum, totalBudget, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => charge_le hε hδ _ _ (hv i i.isLt).1
  have hw : (R : ℝ) * T ≤ (rebuildPrefix σ σ.length : ℝ) := by
    exact_mod_cast boundary_words σ T
  have scale : ε * N ≤ T * (L : ℝ) := (div_le_iff₀ (by exact_mod_cast hL)).mp (Nat.le_ceil _)
  change ((R * N : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_left (a := ε) _ hε
  calc
    ε * (R * N) = R * (ε * N) := by ring
    _ ≤ R * (T * (L : ℝ)) := mul_le_mul_of_nonneg_left scale (by positivity)
    _ = (R * T) * (L : ℝ) := by ring
    _ ≤ (ε * totalBudget ε δ σ) * L := mul_le_mul_of_nonneg_right (hw.trans words) (by positivity)
    _ = ε * (L * totalBudget ε δ σ) := by ring

private theorem assemble {N w b L : ℕ} {ε δ : ℝ} (hN : 1 ≤ N) (hε : 0 < ε)
    (hδ : 0 < δ) (hL : 0 < L) (A : ℝ≥0) (D : Dictionary N w b) (σ : List (Op w))
    (hv : Valid N ε σ) (hm : ∀ i, Measurable (fun ω => (D.scanAt σ ω i : ℝ≥0∞)))
    (windows : ∀ e : ℕ, let I := windowIndices ⌈ε * N / L⌉₊ σ e
      (∫⁻ ω, ∑ i ∈ I, (D.scanAt σ ω i : ℝ≥0∞) ∂(omegaMeasure w)) ≤
        (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i])) :
    Measurable (fun ω => (D.totalCost σ ω : ℝ≥0∞)) ∧
      (∫⁻ ω, (D.totalCost σ ω : ℝ≥0∞) ∂(omegaMeasure w)) ≤
        ENNReal.ofReal (((A : ℝ) + L) * totalBudget ε δ σ) := by
  classical
  let _ : IsProbabilityMeasure (omegaMeasure w) := by unfold omegaMeasure; infer_instance
  let T := ⌈ε * N / L⌉₊
  let O := ordinaryIndices T σ
  let μ := omegaMeasure w
  let cost (i : Fin σ.length) (ω : Omega w) : ℝ≥0∞ := D.scanAt σ ω i
  let E (i : Fin σ.length) := ∫⁻ ω, cost i ω ∂μ
  let B (i : Fin σ.length) := ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i])
  have total (ω : Omega w) : (D.totalCost σ ω : ℝ≥0∞) = ∑ i, cost i ω := by
    rw [(scan_facts hN D σ ω).1, Nat.cast_sum]
  constructor
  · simp_rw [total]
    exact Finset.univ.measurable_fun_sum fun i _ => hm i
  have integrate (s : Finset (Fin σ.length)) :
      (∫⁻ ω, ∑ i ∈ s, cost i ω ∂μ) = ∑ i ∈ s, E i := lintegral_finsetSum s fun i _ => hm i
  let labels := O.image fun i => rebuildEpoch T σ i.val
  have regroup (f : Fin σ.length → ℝ≥0∞) :
      ∑ e ∈ labels, ∑ i ∈ windowIndices T σ e, f i = ∑ i ∈ O, f i :=
    Finset.sum_fiberwise_of_maps_to (fun _ hi => Finset.mem_image_of_mem _ hi) f
  have ordinary : ∑ i ∈ O, E i ≤ (A : ℝ≥0∞) * ∑ i, B i := by
    rw [← regroup E]
    calc
      _ ≤ ∑ e ∈ labels, (A : ℝ≥0∞) * ∑ i ∈ windowIndices T σ e, B i := by
        apply Finset.sum_le_sum
        intro e _
        rw [← integrate]
        exact windows e
      _ = (A : ℝ≥0∞) * ∑ i ∈ O, B i := by rw [← Finset.mul_sum, regroup]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le) bot_le
  have rebuilds : ∑ i ∈ Oᶜ, E i ≤ ENNReal.ofReal (L * totalBudget ε δ σ) := by
    calc
      _ ≤ ∑ _i ∈ Oᶜ, (N : ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro i _
        calc
          E i ≤ ∫⁻ _ω, (N : ℝ≥0∞) ∂μ := lintegral_mono fun ω => by
            change (D.scanAt σ ω i : ℝ≥0∞) ≤ N
            exact_mod_cast (scan_facts hN D σ ω).2 i
          _ = _ := by simp [μ]
      _ = ENNReal.ofReal (((Oᶜ.card * N : ℕ) : ℝ)) := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (boundary_budget hε hδ hL σ hv)
  have nonneg (i : Fin σ.length) : 0 ≤ budget ε δ (liveBefore σ i) σ[i] := by
    have h := charge_le hε hδ _ _ (hv i i.isLt).1
    exact nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans h) hε
  have sumB : ∑ i, B i = ENNReal.ofReal (totalBudget ε δ σ) :=
    (ENNReal.ofReal_sum_of_nonneg fun i _ => nonneg i).symm
  have hB : 0 ≤ totalBudget ε δ σ := Finset.sum_nonneg fun i _ => nonneg i
  simp_rw [total]
  rw [integrate, ← Finset.sum_add_sum_compl O E]
  refine (add_le_add ordinary rebuilds).trans_eq ?_
  rw [sumB, add_mul]
  symm
  calc
    _ = ENNReal.ofReal ((A : ℝ) * totalBudget ε δ σ) +
        ENNReal.ofReal ((L : ℝ) * totalBudget ε δ σ) :=
      ENNReal.ofReal_add (mul_nonneg A.2 hB) (mul_nonneg (Nat.cast_nonneg L) hB)
    _ = _ := by
      apply congrArg (· + ENNReal.ofReal ((L : ℝ) * totalBudget ε δ σ))
      exact (ENNReal.ofReal_mul (q := totalBudget ε δ σ) A.2).trans
        (congrArg (· * ENNReal.ofReal (totalBudget ε δ σ)) ENNReal.ofReal_coe_nnreal)

end GraveyardAccounting

theorem solution :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∃ cw b cg : ℕ,
      ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ w : ℕ, (cw : ℝ) * Real.logb 2 N ≤ w →
        ∃ D : Dictionary N w b, D.GlobalBounded (globalAllowance N cg) ∧
          ∀ σ : List (Op w), Valid N ε σ →
            Measurable (fun ω => (D.totalCost σ ω : ℝ≥0∞)) ∧
            (∀ᵐ ω ∂(omegaMeasure w), D.Correct σ ω) ∧
            ∫⁻ ω, (D.totalCost σ ω : ℝ≥0∞) ∂(omegaMeasure w) ≤
              ENNReal.ofReal (C * totalBudget ε δ σ) := by
  intro δ hδ
  obtain ⟨A,L,cw,b,cg,hL,build⟩ := graveyard_window_implementation δ hδ
  refine ⟨(A : ℝ) + L, cw, b, cg, ?_⟩
  intro N hN ε hε hhalf w hw
  obtain ⟨D,hspace,hrun⟩ := build N hN ε hε hhalf w hw
  refine ⟨D,hspace,?_⟩
  intro σ hv
  obtain ⟨hm,hcorrect,hwindow⟩ := hrun σ hv
  obtain ⟨hmeas,hbound⟩ := GraveyardAccounting.assemble hN hε hδ hL A D σ hv hm hwindow
  exact ⟨hmeas,hcorrect,hbound⟩
