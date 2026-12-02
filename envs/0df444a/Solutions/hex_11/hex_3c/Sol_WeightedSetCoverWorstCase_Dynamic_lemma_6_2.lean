-- Prove2me | solution 1 for WeightedSetCoverWorstCase.Dynamic.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:58:14.794599+00:00
-- url     : https://prove2.me/submissions/5c7209f8-b858-4683-ad46-529b65b20bfd

import Mathlib
import Definitions.hex_ed.hex_66.Def_DynSetCover_Instance
import Definitions.hex_35.hex_60.Def_WeightedSetCoverWorstCase_Dynamic_Problem
import Definitions.hex_a5.hex_d4.Def_WeightedSetCoverWorstCase_Dynamic_HPC

section
namespace WSCWC.Dev.RealD

/-- geometric tail -/
theorem geom_tail (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (a b : ℕ) :
    ∑ k ∈ Finset.Ico a b, r ^ k ≤ r ^ a / (1 - r) :=
  geom_sum_Ico_le_of_lt_one h0 h1

theorem main (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hc : 0 < c) (u : ℝ) (hu : 1 ≤ u)
    (n : ℕ → ℕ) (hn1 : ∀ k, (n k : ℝ) ≤ u) (hn2 : ∀ k, (n k : ℝ) < (1 + ε) ^ (k + 1) * c)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, ((1 + ε)⁻¹) ^ k * (n k : ℝ)
      ≤ c * ((1 + ε) * (1 + (1 + ε) / ε)) * (1 + Real.log u) := by
  set q := 1 + ε with hq
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  set r := q⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hq0
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hq1
  have h1r : 1 - r = ε / q := by
    rw [hr]; field_simp; ring
  have hrq : r * q = 1 := by rw [hr]; field_simp
  -- terms
  have hnz : ∀ k, n k ≠ 0 → 1 < q ^ (k + 1) * c := by
    intro k hk
    have : (1 : ℝ) ≤ n k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
    linarith [hn2 k]
  have hex : ∃ k0, 1 < q ^ (k0 + 1) * c := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / c) hq1
    refine ⟨m, ?_⟩
    have : 1 / c < q ^ (m + 1) := lt_of_lt_of_le hm (pow_le_pow_right₀ hq1.le (by omega))
    rw [div_lt_iff₀ hc] at this
    linarith
  classical
  let k0 := Nat.find hex
  have hk0 : 1 < q ^ (k0 + 1) * c := Nat.find_spec hex
  have hk0min : ∀ k, n k ≠ 0 → k0 ≤ k := fun k hk => Nat.find_min' hex (hnz k hk)
  have hrk0 : r ^ k0 < q * c := by
    have h : r ^ (k0 + 1) * (q ^ (k0 + 1) * c) = c := by
      rw [← mul_assoc, ← mul_pow, hrq, one_pow, one_mul]
    have : r ^ (k0 + 1) < c := by
      have hp : 0 < r ^ (k0 + 1) := pow_pos hr0 _
      nlinarith
    have e : r ^ (k0 + 1) = r ^ k0 * r := pow_succ _ _
    rw [e] at this
    calc r ^ k0 = r ^ k0 * r * q := by rw [mul_assoc, hrq, mul_one]
      _ < c * q := by nlinarith [pow_pos hr0 k0]
      _ = q * c := mul_comm _ _
  -- M
  have hexM : ∃ M : ℕ, u < q ^ M := pow_unbounded_of_one_lt u hq1
  let M := Nat.find hexM
  have hM : u < q ^ M := Nat.find_spec hexM
  have hMle : (M : ℝ) ≤ 1 + (q / ε) * Real.log u := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · have : (0:ℝ) ≤ (q / ε) * Real.log u := by
        have := Real.log_nonneg hu
        positivity
      rw [h0]; simp; linarith
    · have hmin : ¬ u < q ^ (M - 1) := Nat.find_min hexM (by omega)
      have h2 : q ^ (M - 1) ≤ u := not_lt.1 hmin
      have h3 : ((M - 1 : ℕ) : ℝ) * Real.log q ≤ Real.log u := by
        rw [← Real.log_pow]
        exact Real.log_le_log (pow_pos hq0 _) h2
      have h4 : ε / q ≤ Real.log q := by
        have := Real.log_le_sub_one_of_pos hr0
        rw [hr, Real.log_inv] at this
        have e : q⁻¹ - 1 = -(ε / q) := by rw [hq]; field_simp; ring
        linarith
      have h5 : ((M - 1 : ℕ) : ℝ) * (ε / q) ≤ Real.log u := by
        have : 0 ≤ ((M - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have h6 : ((M - 1 : ℕ) : ℝ) ≤ (q / ε) * Real.log u := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]
        have : ((M - 1 : ℕ) : ℝ) * ε ≤ q * Real.log u := by
          have h7 : ((M - 1 : ℕ) : ℝ) * (ε / q) * q = ((M - 1 : ℕ) : ℝ) * ε := by field_simp
          nlinarith
        exact this
      have : (M : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub hpos]; simp
      linarith
  -- bound terms
  have ht1 : ∀ k, r ^ k * (n k : ℝ) ≤ q * c := by
    intro k
    have h := hn2 k
    have e : r ^ k * (q ^ (k + 1) * c) = q * c := by
      rw [pow_succ, ← mul_assoc]
      calc r ^ k * (q ^ k * q) * c = (r * q) ^ k * q * c := by rw [mul_pow]; ring
        _ = q * c := by rw [hrq]; ring
    have := mul_lt_mul_of_pos_left h (pow_pos hr0 k)
    linarith
  have ht2 : ∀ k, r ^ k * (n k : ℝ) ≤ u * r ^ k := by
    intro k
    have := mul_le_mul_of_nonneg_left (hn1 k) (pow_pos hr0 k).le
    linarith
  have hnn : ∀ k, 0 ≤ r ^ k * (n k : ℝ) := fun k => by positivity
  have hlow : ∑ k ∈ Finset.range k0, r ^ k * (n k : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have : n k = 0 := by
      by_contra h
      have := hk0min k h
      have := Finset.mem_range.1 hk
      omega
    simp [this]
  have hsplit := Finset.sum_range_add_sum_Ico (fun k => r ^ k * (n k : ℝ)) (show k0 + M ≤ k0 + M + N by omega)
  have hsplit0 := Finset.sum_range_add_sum_Ico (fun k => r ^ k * (n k : ℝ)) (show k0 ≤ k0 + M by omega)
  have hmid : ∑ k ∈ Finset.Ico k0 (k0 + M), r ^ k * (n k : ℝ) ≤ M * (q * c) := by
    calc _ ≤ ∑ k ∈ Finset.Ico k0 (k0 + M), (q * c) := Finset.sum_le_sum (fun k _ => ht1 k)
      _ = M * (q * c) := by simp
  have htail : ∑ k ∈ Finset.Ico (k0 + M) (k0 + M + N), r ^ k * (n k : ℝ) ≤ q * c * (q / ε) := by
    calc _ ≤ ∑ k ∈ Finset.Ico (k0 + M) (k0 + M + N), u * r ^ k := Finset.sum_le_sum (fun k _ => ht2 k)
      _ = u * ∑ k ∈ Finset.Ico (k0 + M) (k0 + M + N), r ^ k := by rw [Finset.mul_sum]
      _ ≤ u * (r ^ (k0 + M) / (1 - r)) := by
          apply mul_le_mul_of_nonneg_left (geom_tail r hr0.le hr1 _ _) (by linarith)
      _ = (u * r ^ M) * r ^ k0 * (q / ε) := by
          rw [h1r, pow_add]; field_simp
      _ ≤ 1 * (q * c) * (q / ε) := by
          have hurM : u * r ^ M ≤ 1 := by
            have : r ^ M * q ^ M = 1 := by rw [← mul_pow, hrq, one_pow]
            have h2 := mul_lt_mul_of_pos_left hM (pow_pos hr0 M)
            nlinarith
          have hqe : 0 ≤ q / ε := by positivity
          apply mul_le_mul_of_nonneg_right _ hqe
          have h3 : 0 ≤ r ^ k0 := (pow_pos hr0 _).le
          calc u * r ^ M * r ^ k0 ≤ 1 * r ^ k0 := mul_le_mul_of_nonneg_right hurM h3
            _ ≤ 1 * (q * c) := by linarith
      _ = q * c * (q / ε) := by ring
  have hmono : ∑ k ∈ Finset.range N, r ^ k * (n k : ℝ) ≤ ∑ k ∈ Finset.range (k0 + M + N), r ^ k * (n k : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) (fun k _ _ => hnn k)
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu
  have hqe : 0 ≤ q / ε := by positivity
  have hcq : 0 < q * c := by positivity
  have hfin : ∑ k ∈ Finset.range (k0 + M + N), r ^ k * (n k : ℝ) ≤ M * (q * c) + q * c * (q / ε) := by
    have e1 : ∑ k ∈ Finset.range (k0 + M), r ^ k * (n k : ℝ) = ∑ k ∈ Finset.Ico k0 (k0 + M), r ^ k * (n k : ℝ) := by
      rw [← hsplit0, hlow]; simp
    linarith
  have hMq : (M : ℝ) * (q * c) ≤ (1 + (q / ε) * Real.log u) * (q * c) :=
    mul_le_mul_of_nonneg_right hMle hcq.le
  have : M * (q * c) + q * c * (q / ε) ≤ c * (q * (1 + q / ε)) * (1 + Real.log u) := by
    have h5 : (q / ε) * Real.log u ≤ (q / ε) * Real.log u := le_refl _
    nlinarith [mul_nonneg hcq.le hqe, mul_nonneg (mul_nonneg hcq.le hqe) hlog]
  show _ ≤ c * (q * (1 + q / ε)) * (1 + Real.log u)
  linarith

end WSCWC.Dev.RealD
end

section
namespace WSCWC.Dev.P62

open WeightedSetCoverWorstCase.Dynamic

theorem list_sum_le {m : ℕ} {V : Type} [DecidableEq V] (f : V → ℝ) (hf : ∀ e, 0 ≤ f e)
    (g : Copy m V → ℝ) (X : Finset V) :
    ∀ l : List (Copy m V), l.Pairwise (fun a b => Disjoint a.cov b.cov) →
      (∀ cp ∈ l, cp.cov ⊆ X) → (∀ cp ∈ l, g cp ≤ ∑ e ∈ cp.cov, f e) →
      (l.map g).sum ≤ ∑ e ∈ X, f e := by
  intro l
  induction l generalizing X with
  | nil => intro _ _ _; simp; exact Finset.sum_nonneg (fun e _ => hf e)
  | cons a t ih =>
    intro hp hs hg
    rw [List.pairwise_cons] at hp
    have ht : ∀ cp ∈ t, cp.cov ⊆ X \ a.cov := by
      intro cp hcp e he
      exact Finset.mem_sdiff.2 ⟨hs cp (by simp [hcp]) he, fun h => Finset.disjoint_left.1 (hp.1 cp hcp) h he⟩
    have h1 := ih (X \ a.cov) hp.2 ht (fun cp hcp => hg cp (by simp [hcp]))
    have h2 := hg a (by simp)
    have haX : a.cov ⊆ X := hs a (by simp)
    have : ∑ e ∈ X, f e = ∑ e ∈ a.cov, f e + ∑ e ∈ X \ a.cov, f e := by
      rw [add_comm, Finset.sum_sdiff haX]
    simp only [List.map_cons, List.sum_cons]
    linarith

variable {inst : Instance} {V : Type} [DecidableEq V]

theorem cost_le (H : HPC inst V) (L : ℕ) (ε : ℝ) (hε : 0 < ε) (hH : H.IsHPC L)
    (hcs : H.CoverageSize inst.c0 ε) :
    copiesCost inst H.C ≤ ∑ e ∈ H.U, ((1 + ε)⁻¹) ^ H.lvl e := by
  have hr0 : 0 < (1 + ε)⁻¹ := by positivity
  have hr1 : (1 + ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  unfold copiesCost
  apply list_sum_le (fun e => ((1 + ε)⁻¹) ^ H.lvl e) (fun e => by positivity) _ H.U H.C hcs.2
  · intro cp hcp e he
    have := hH.2.2 cp hcp he
    simp [HPC.inter] at this
    exact this.1
  · intro cp hcp
    obtain ⟨h1, h2⟩ := hcs.1 cp hcp
    have hpow : ((1 + ε)⁻¹) ^ cp.lvl * (1 + ε) ^ cp.lvl = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
    have h3 : inst.c0 cp.set ≤ (cp.cov.card : ℝ) * ((1 + ε)⁻¹) ^ cp.lvl := by
      have := mul_le_mul_of_nonneg_left h1 (pow_pos hr0 cp.lvl).le
      rw [← mul_assoc, hpow, one_mul] at this
      linarith
    calc inst.c0 cp.set ≤ (cp.cov.card : ℝ) * ((1 + ε)⁻¹) ^ cp.lvl := h3
      _ = ∑ e ∈ cp.cov, ((1 + ε)⁻¹) ^ cp.lvl := by simp
      _ ≤ ∑ e ∈ cp.cov, ((1 + ε)⁻¹) ^ H.lvl e := by
          apply Finset.sum_le_sum
          intro e he
          exact pow_le_pow_of_le_one hr0.le hr1 (h2 e he)



theorem passive_le (H : HPC inst V) (L : ℕ) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 ≤ δ) (hH : H.IsHPC L)
    (ht : H.Tidy δ L) :
    ∑ e ∈ H.U.filter (fun e => ¬ H.lvl e < H.plvl e), ((1 + ε)⁻¹) ^ H.lvl e
      ≤ δ * ((1 + ε) / ε) *
        ∑ e ∈ H.U.filter (fun e => H.lvl e < H.plvl e), ((1 + ε)⁻¹) ^ H.lvl e := by
  set r := (1 + ε)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h1r : 1 / (1 - r) = (1 + ε) / ε := by
    rw [hr]
    have : (1 : ℝ) - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp; ring
    rw [this]; field_simp
  have hmap : ∀ e ∈ H.U.filter (fun e => ¬ H.lvl e < H.plvl e), H.lvl e ∈ Finset.range (L + 1) := by
    intro e he
    have := (hH.2.1 e (Finset.mem_filter.1 he).1).1
    simpa [Nat.lt_succ_iff] using this
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have step1 : ∀ k ∈ Finset.range (L + 1),
      ∑ e ∈ (H.U.filter (fun e => ¬ H.lvl e < H.plvl e)).filter (fun e => H.lvl e = k), r ^ H.lvl e
        ≤ r ^ k * (δ * ((H.Actle k).card : ℝ)) := by
    intro k hk
    have hkL : k ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have e1 : ∑ e ∈ (H.U.filter (fun e => ¬ H.lvl e < H.plvl e)).filter (fun e => H.lvl e = k), r ^ H.lvl e
        = (((H.U.filter (fun e => ¬ H.lvl e < H.plvl e)).filter (fun e => H.lvl e = k)).card : ℝ) * r ^ k := by
      rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.1 he).2])]
      simp
    rw [e1, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (pow_pos hr0 k).le
    have hsub : (H.U.filter (fun e => ¬ H.lvl e < H.plvl e)).filter (fun e => H.lvl e = k) ⊆ H.Passle k := by
      intro e he
      simp only [Finset.mem_filter] at he
      simp only [HPC.Passle, HPC.Ule, HPC.Actle, Finset.mem_sdiff, Finset.mem_filter]
      refine ⟨⟨he.1.1, by omega⟩, ?_⟩
      rintro ⟨_, _, h⟩
      omega
    calc ((((H.U.filter (fun e => ¬ H.lvl e < H.plvl e)).filter (fun e => H.lvl e = k)).card : ℕ) : ℝ)
        ≤ ((H.Passle k).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ δ * (H.Actle k).card := ht k hkL
  refine (Finset.sum_le_sum step1).trans ?_
  -- swap
  have e2 : ∀ k, r ^ k * (δ * ((H.Actle k).card : ℝ)) =
      δ * ∑ e ∈ H.U, if (H.lvl e ≤ k ∧ k < H.plvl e) then r ^ k else 0 := by
    intro k
    rw [← Finset.sum_filter]
    simp only [HPC.Actle, Finset.sum_const, nsmul_eq_mul]
    ring
  simp_rw [e2]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have e3 : δ * ((1 + ε) / ε) * ∑ e ∈ H.U.filter (fun e => H.lvl e < H.plvl e), r ^ H.lvl e
      = δ * ∑ e ∈ H.U, (if H.lvl e < H.plvl e then r ^ H.lvl e * ((1 + ε) / ε) else 0) := by
    rw [mul_assoc, Finset.sum_filter, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  rw [e3]
  apply mul_le_mul_of_nonneg_left _ hδ
  apply Finset.sum_le_sum
  intro e he
  split_ifs with hlt
  · rw [← h1r, ← Finset.sum_filter]
    calc ∑ k ∈ (Finset.range (L + 1)).filter (fun k => H.lvl e ≤ k ∧ k < H.plvl e), r ^ k
        ≤ ∑ k ∈ Finset.Ico (H.lvl e) (L + 1), r ^ k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hk ⊢
            exact ⟨hk.2.1, hk.1⟩
          · intro k _ _; exact (pow_pos hr0 k).le
      _ ≤ r ^ H.lvl e / (1 - r) := geom_sum_Ico_le_of_lt_one hr0.le hr1
      _ = r ^ H.lvl e * (1 / (1 - r)) := by ring
  · apply le_of_eq
    apply Finset.sum_eq_zero
    intro k hk
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hlt (lt_of_le_of_lt h1 h2)



theorem active_le (H : HPC inst V) (L : ℕ) (ε δ : ℝ) (hε : 0 < ε) (hinj : Set.InjOn H.base H.alive)
    (hlc : H.LevelConsistent) (hws : H.WeaklyStable inst.c0 ε L) (hH : H.IsHPC L) :
    ∑ e ∈ H.U.filter (fun e => H.lvl e < H.plvl e), ((1 + ε)⁻¹) ^ H.lvl e
      ≤ ((1 + ε) * (1 + (1 + ε) / ε)) * (1 + Real.log (max 1 (inst.u : ℝ))) * inst.OPT0 H.aliveBase := by
  set r := (1 + ε)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨T, hT, hTc⟩ := Finset.exists_mem_eq_inf' (inst.coversOf_nonempty H.aliveBase) inst.cost0
  have hTcov : inst.Covers T H.aliveBase := (Finset.mem_filter.1 hT).2
  have hOPT : inst.OPT0 H.aliveBase = inst.cost0 T := hTc
  set Aset := H.U.filter (fun e => H.lvl e < H.plvl e) with hA
  have hAalive : ∀ e ∈ Aset, e ∈ H.alive := by
    intro e he
    obtain ⟨heU, hlt⟩ := Finset.mem_filter.1 he
    by_contra hna
    have := (hlc e heU).2 hna
    omega
  set K0 := (1 + ε) * (1 + (1 + ε) / ε) with hK0
  set u' := max 1 (inst.u : ℝ) with hu'
  have hu1 : 1 ≤ u' := le_max_left _ _
  -- per set bound
  have hB : ∀ s : Fin inst.m,
      ∑ e ∈ Aset.filter (H.InSet s), r ^ H.lvl e ≤ inst.c0 s * K0 * (1 + Real.log u') := by
    intro s
    have hmap : ∀ e ∈ Aset.filter (H.InSet s), H.lvl e ∈ Finset.range (L + 1) := by
      intro e he
      have := (hH.2.1 e (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).1).1
      simpa [Nat.lt_succ_iff] using this
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    set n : ℕ → ℕ := fun k => ((Aset.filter (H.InSet s)).filter (fun e => H.lvl e = k)).card with hn
    have e1 : ∀ k ∈ Finset.range (L + 1),
        ∑ e ∈ (Aset.filter (H.InSet s)).filter (fun e => H.lvl e = k), r ^ H.lvl e = r ^ k * (n k : ℝ) := by
      intro k _
      rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.1 he).2])]
      simp [hn]; ring
    rw [Finset.sum_congr rfl e1]
    have hn1 : ∀ k, (n k : ℝ) ≤ u' := by
      intro k
      have hsub : ((Aset.filter (H.InSet s)).filter (fun e => H.lvl e = k)) ⊆ H.alive := by
        intro e he
        exact hAalive e (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).1
      have : ((Aset.filter (H.InSet s)).filter (fun e => H.lvl e = k)).card ≤ (inst.S s).card := by
        apply Finset.card_le_card_of_injOn H.base
        · intro e he
          exact (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).2
        · exact hinj.mono (by exact_mod_cast hsub)
      have h2 : (inst.S s).card ≤ inst.u := by
        simpa using Finset.card_le_univ (inst.S s)
      calc (n k : ℝ) ≤ (inst.u : ℝ) := by exact_mod_cast this.trans h2
        _ ≤ u' := le_max_right _ _
    have hn2 : ∀ k, (n k : ℝ) < (1 + ε) ^ (k + 1) * inst.c0 s := by
      intro k
      by_cases hk : k ≤ L
      · have hsub : ((Aset.filter (H.InSet s)).filter (fun e => H.lvl e = k)) ⊆ H.inter (H.Acteq k) s := by
          intro e he
          have h1 := Finset.mem_filter.1 he
          have h2 := Finset.mem_filter.1 h1.1
          have h3 := Finset.mem_filter.1 h2.1
          have h4 : H.lvl e < H.plvl e := h3.2
          simp only [HPC.inter, HPC.Acteq, Finset.mem_filter]
          exact ⟨⟨h3.1, h1.2, by omega⟩, h2.2⟩
        calc (n k : ℝ) ≤ ((H.inter (H.Acteq k) s).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ < _ := hws k hk s
      · have : n k = 0 := by
          simp only [hn, Finset.card_eq_zero]
          apply Finset.filter_false_of_mem
          intro e he
          have := (hH.2.1 e (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).1).1
          omega
        rw [this]
        have := inst.c0_pos s
        simp
        positivity
    have := WSCWC.Dev.RealD.main ε hε (inst.c0 s) (inst.c0_pos s) u' hu1 n hn1 hn2 (L + 1)
    exact this
  -- cover
  have hcover : ∑ e ∈ Aset, r ^ H.lvl e ≤ ∑ s ∈ T, ∑ e ∈ Aset.filter (H.InSet s), r ^ H.lvl e := by
    have h1 : ∑ e ∈ Aset, r ^ H.lvl e ≤ ∑ e ∈ Aset, ∑ s ∈ T, if H.InSet s e then r ^ H.lvl e else 0 := by
      apply Finset.sum_le_sum
      intro e he
      have hb : H.base e ∈ H.aliveBase := by
        simp only [HPC.aliveBase, Finset.mem_image]
        exact ⟨e, hAalive e he, rfl⟩
      obtain ⟨s, hsT, hs⟩ := hTcov _ hb
      calc r ^ H.lvl e = (if H.InSet s e then r ^ H.lvl e else 0) := by
            rw [if_pos]; exact hs
        _ ≤ ∑ s ∈ T, if H.InSet s e then r ^ H.lvl e else 0 :=
            Finset.single_le_sum (f := fun s => if H.InSet s e then r ^ H.lvl e else 0)
              (fun s _ => by split_ifs <;> [exact (pow_pos hr0 _).le; exact le_refl _]) hsT
    refine h1.trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    exact (Finset.sum_filter (H.InSet s) (fun e => r ^ H.lvl e)).symm
  calc ∑ e ∈ Aset, r ^ H.lvl e ≤ ∑ s ∈ T, ∑ e ∈ Aset.filter (H.InSet s), r ^ H.lvl e := hcover
    _ ≤ ∑ s ∈ T, inst.c0 s * K0 * (1 + Real.log u') := Finset.sum_le_sum (fun s _ => hB s)
    _ = K0 * (1 + Real.log u') * inst.OPT0 H.aliveBase := by
        rw [hOPT, DynSetCover.Instance.cost0, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s _; ring

end WSCWC.Dev.P62
end

section
namespace WeightedSetCoverWorstCase.Dynamic

theorem chk_lemma_6_2 (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ (inst : Instance) (V : Type) [DecidableEq V] (H : HPC inst V) (L : ℕ),
      H.IsHPC L → Set.InjOn H.base H.alive → H.Inv61Weak inst.c0 L ε δ →
      copiesCost inst H.C ≤ K * (1 + Real.log (max 1 (inst.u : ℝ))) * inst.OPT0 H.aliveBase := by
  refine ⟨(1 + δ * ((1 + ε) / ε)) * ((1 + ε) * (1 + (1 + ε) / ε)), ?_⟩
  intro inst V _ H L hH hinj hinv
  obtain ⟨hlc, hws, ht, hcs⟩ := hinv
  have h1 := WSCWC.Dev.P62.cost_le H L ε hε hH hcs
  have h2 := WSCWC.Dev.P62.passive_le H L ε δ hε hδ.le hH ht
  have h3 := WSCWC.Dev.P62.active_le H L ε δ hε hinj hlc hws hH
  have hsplit := Finset.sum_filter_add_sum_filter_not H.U (fun e => H.lvl e < H.plvl e)
    (fun e => ((1 + ε)⁻¹) ^ H.lvl e)
  have hA : 0 ≤ ∑ e ∈ H.U.filter (fun e => H.lvl e < H.plvl e), ((1 + ε)⁻¹) ^ H.lvl e :=
    Finset.sum_nonneg (fun e _ => by positivity)
  set A := ∑ e ∈ H.U.filter (fun e => H.lvl e < H.plvl e), ((1 + ε)⁻¹) ^ H.lvl e
  set K0 := (1 + ε) * (1 + (1 + ε) / ε)
  have : copiesCost inst H.C ≤ (1 + δ * ((1 + ε) / ε)) * A := by nlinarith
  calc copiesCost inst H.C ≤ (1 + δ * ((1 + ε) / ε)) * A := this
    _ ≤ (1 + δ * ((1 + ε) / ε)) * (K0 * (1 + Real.log (max 1 (inst.u : ℝ))) * inst.OPT0 H.aliveBase) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

end WeightedSetCoverWorstCase.Dynamic
end

theorem solution : type_of% @WeightedSetCoverWorstCase.Dynamic.chk_lemma_6_2 := @WeightedSetCoverWorstCase.Dynamic.chk_lemma_6_2
