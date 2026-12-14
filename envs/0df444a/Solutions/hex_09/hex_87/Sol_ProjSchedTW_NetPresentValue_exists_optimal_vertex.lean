-- Prove2me | solution 1 for ProjSchedTW.NetPresentValue.exists_optimal_vertex
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:49:29.300259+00:00
-- url     : https://prove2.me/submissions/21a2f4fe-7ba4-4324-8b9b-13f9dba64441

import Mathlib
import Definitions.hex_ef.hex_8f.Def_ProjSchedTW_NetPresentValue_Project
set_option autoImplicit false
namespace ProjSchedTW.NetPresentValue
open Classical

variable {n : ℕ}

noncomputable def mm (P : Project n) (S : Fin (n+2) → ℝ) : ℕ :=
  (Finset.univ.filter (fun i => S i = 0)).card +
    (P.E.filter (fun e => S e.2 - S e.1 = (P.δ e.1 e.2 : ℝ))).card

theorem step (P : Project n) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (c : Fin (n+2) → ℝ)
    (hbdd : Bornology.IsBounded (timeFeasibleSet P))
    (S : Fin (n+2) → ℝ) (hS : IsTimeOptimal P β c S) (d : Fin (n+2) → ℝ)
    (hz : ∀ i, S i = 0 → d i = 0)
    (ha : ∀ e ∈ P.E, S e.2 - S e.1 = (P.δ e.1 e.2 : ℝ) → d e.2 = d e.1)
    (hpos : ∃ i, 0 < d i) :
    ∃ S', IsTimeOptimal P β c S' ∧ mm P S < mm P S' := by
  obtain ⟨⟨hS0, hSnn, hSarc⟩, hSopt⟩ := hS
  have hS' : S ∈ timeFeasibleSet P := ⟨hS0, hSnn, hSarc⟩
  set u : Fin (n+2) → ℝ := fun i => if 0 < d i then 1 else 0 with hu
  have hu0 : ∀ i, 0 ≤ u i := fun i => by simp only [hu]; split_ifs <;> norm_num
  have hu1 : u 0 = 0 := by
    have : d 0 = 0 := hz 0 hS0
    simp [hu, this]
  have huz : ∀ i, S i = 0 → u i = 0 := fun i h => by simp [hu, hz i h]
  have hua : ∀ e ∈ P.E, S e.2 - S e.1 = (P.δ e.1 e.2 : ℝ) → u e.2 = u e.1 := by
    intro e he h
    simp [hu, ha e he h]
  set Sf : ℝ → Fin (n+2) → ℝ := fun t i => S i + t * u i with hSf
  have hSf0 : Sf 0 = S := by funext i; simp [hSf]
  -- eventually feasible
  have hev : ∀ᶠ t in nhds (0:ℝ), Sf t ∈ timeFeasibleSet P := by
    have h1 : ∀ᶠ t in nhds (0:ℝ), Sf t 0 = 0 := Filter.Eventually.of_forall (fun t => by simp [hSf, hS0, hu1])
    have h2 : ∀ᶠ t in nhds (0:ℝ), ∀ i, 0 ≤ Sf t i := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : S i = 0
      · exact Filter.Eventually.of_forall (fun t => by simp [hSf, hi, huz i hi])
      · have hpos' : 0 < S i := lt_of_le_of_ne (hSnn i) (Ne.symm hi)
        have hc : Continuous (fun t : ℝ => S i + t * u i) := by fun_prop
        have h0 : (0:ℝ) < S i + 0 * u i := by simpa using hpos'
        have := Filter.Tendsto.eventually_const_lt h0 (hc.tendsto 0)
        exact this.mono (fun t ht => by simpa [hSf] using ht.le)
    have h3 : ∀ᶠ t in nhds (0:ℝ), ∀ e ∈ P.E, (P.δ e.1 e.2 : ℝ) ≤ Sf t e.2 - Sf t e.1 := by
      rw [Filter.eventually_all_finset]
      intro e he
      by_cases ht : S e.2 - S e.1 = (P.δ e.1 e.2 : ℝ)
      · exact Filter.Eventually.of_forall (fun t => by
          have h5 := hua e he ht
          simp only [hSf]
          have h4 := hSarc e he
          have h6 : S e.2 + t * u e.2 - (S e.1 + t * u e.1) = S e.2 - S e.1 := by rw [h5]; ring
          linarith)
      · have hlt : (P.δ e.1 e.2 : ℝ) < S e.2 - S e.1 := lt_of_le_of_ne (hSarc e he) (Ne.symm ht)
        have hc : Continuous (fun t : ℝ => (S e.2 + t * u e.2) - (S e.1 + t * u e.1)) := by fun_prop
        have h0 : (P.δ e.1 e.2 : ℝ) < (S e.2 + 0 * u e.2) - (S e.1 + 0 * u e.1) := by simpa using hlt
        have := Filter.Tendsto.eventually_const_lt h0 (hc.tendsto 0)
        exact this.mono (fun t ht => by simpa [hSf] using ht.le)
    filter_upwards [h1, h2, h3] with t a b c' using ⟨a, b, c'⟩
  obtain ⟨ε, hε, hεf⟩ := Metric.eventually_nhds_iff.1 hev
  -- formula for objective
  set g : Fin (n+2) → ℝ := fun i => c i * β ^ (S i + (P.p i : ℝ)) with hg
  set K : ℝ := -∑ i, (if 0 < d i then g i else 0) with hK
  set C : ℝ := -∑ i, (if 0 < d i then 0 else g i) with hC
  have hf : ∀ t, npvObjective P β c (Sf t) = K * β ^ t + C := by
    intro t
    have key : ∀ i, c i * β ^ (Sf t i + (P.p i : ℝ)) =
        β ^ t * (if 0 < d i then g i else 0) + (if 0 < d i then 0 else g i) := by
      intro i
      by_cases h : 0 < d i
      · simp only [hSf, hu, h, if_true, hg]
        rw [show S i + t * 1 + (P.p i : ℝ) = (S i + (P.p i : ℝ)) + t by ring, Real.rpow_add hβ0]
        ring
      · simp only [hSf, hu, h, if_false, hg]
        simp
    unfold npvObjective
    rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [hK, hC]
    ring
  have hfS : npvObjective P β c S = K + C := by
    have := hf 0
    rw [hSf0] at this
    simpa using this
  have hKt : ∀ t : ℝ, K * β ^ t = K := by
    by_cases hb : β = 1
    · intro t; simp [hb]
    · have hlt : β < 1 := lt_of_le_of_ne hβ1 hb
      have hmem : ∀ s : ℝ, |s| < ε → Sf s ∈ timeFeasibleSet P := by
        intro s hs
        apply hεf
        simpa [Real.dist_eq] using hs
      have hεp : |ε/2| < ε := by rw [abs_of_pos (by linarith)]; linarith
      have hεn : |-(ε/2)| < ε := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
      have o1 := hSopt _ (hmem _ hεp)
      have o2 := hSopt _ (hmem _ hεn)
      rw [hf, hfS] at o1 o2
      have b1 : β ^ (ε/2) < 1 := Real.rpow_lt_one hβ0.le hlt (by linarith)
      have b2 : 1 < β ^ (-(ε/2)) :=
        Real.one_lt_rpow_of_pos_of_lt_one_of_neg hβ0 hlt (by linarith)
      have k1 : K ≤ 0 := by nlinarith
      have k2 : 0 ≤ K := by nlinarith
      have : K = 0 := le_antisymm k1 k2
      intro t; simp [this]
  have hconst : ∀ t, npvObjective P β c (Sf t) = npvObjective P β c S := by
    intro t
    rw [hf, hfS, hKt]
  -- shifting
  set Q := P.E.filter (fun e => 0 < d e.1 ∧ ¬ 0 < d e.2) with hQ
  obtain ⟨i0, hi0⟩ := hpos
  by_cases hQe : Q = ∅
  · exfalso
    have hall : ∀ t : ℝ, 0 ≤ t → Sf t ∈ timeFeasibleSet P := by
      intro t ht
      refine ⟨by simp [hSf, hS0, hu1], fun i => ?_, fun e he => ?_⟩
      · have := hSnn i; have := hu0 i
        simp only [hSf]; nlinarith
      · have hnq : ¬ (0 < d e.1 ∧ ¬ 0 < d e.2) := by
          intro h
          have : e ∈ Q := Finset.mem_filter.2 ⟨he, h⟩
          rw [hQe] at this; simp at this
        have hle : u e.1 ≤ u e.2 := by
          by_cases h1 : 0 < d e.1
          · have : 0 < d e.2 := by by_contra h2; exact hnq ⟨h1, h2⟩
            simp [hu, h1, this]
          · simp only [hu, h1, if_false]; exact hu0 _
        have := hSarc e he
        simp only [hSf]; nlinarith
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hbdd
    have hmem := hall (|R| + 1) (by positivity)
    have h1 := hR _ hmem
    have h2 := norm_le_pi_norm (Sf (|R|+1)) i0
    have h3 : Sf (|R|+1) i0 = S i0 + (|R|+1) := by simp [hSf, hu, hi0]
    have h4 := hSnn i0
    have h5 : Sf (|R|+1) i0 ≤ ‖Sf (|R|+1) i0‖ := le_abs_self _
    have := le_abs_self R
    linarith
  · have hne : Q.Nonempty := Finset.nonempty_iff_ne_empty.2 hQe
    set sl : Fin (n+2) × Fin (n+2) → ℝ := fun e => S e.2 - S e.1 - (P.δ e.1 e.2 : ℝ) with hsl
    have hslpos : ∀ e ∈ Q, 0 < sl e := by
      intro e he
      obtain ⟨heE, h1, h2⟩ := Finset.mem_filter.1 he
      have hle := hSarc e heE
      have hne' : S e.2 - S e.1 ≠ (P.δ e.1 e.2 : ℝ) := by
        intro h
        have := ha e heE h
        rw [this] at h2; exact h2 h1
      have := lt_of_le_of_ne hle (Ne.symm hne')
      simp only [hsl]; linarith
    set ts := Q.inf' hne sl with hts
    obtain ⟨e0, he0, he0eq⟩ := Finset.exists_mem_eq_inf' hne sl
    have htpos : 0 < ts := by
      rw [hts, he0eq]; exact hslpos e0 he0
    have hle : ∀ e ∈ Q, ts ≤ sl e := fun e he => Finset.inf'_le sl he
    have hfeas : Sf ts ∈ timeFeasibleSet P := by
      refine ⟨by simp [hSf, hS0, hu1], fun i => ?_, fun e he => ?_⟩
      · have := hSnn i; have := hu0 i
        simp only [hSf]; nlinarith
      · by_cases hq : e ∈ Q
        · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hq
          have := hle e hq
          simp only [hsl] at this
          have e1 : u e.1 = 1 := by simp [hu, h1]
          have e2 : u e.2 = 0 := by simp [hu, h2]
          simp only [hSf, e1, e2]
          linarith
        · have hnq : ¬ (0 < d e.1 ∧ ¬ 0 < d e.2) := fun h => hq (Finset.mem_filter.2 ⟨he, h⟩)
          have hle' : u e.1 ≤ u e.2 := by
            by_cases h1 : 0 < d e.1
            · have : 0 < d e.2 := by by_contra h2; exact hnq ⟨h1, h2⟩
              simp [hu, h1, this]
            · simp only [hu, h1, if_false]; exact hu0 _
          have := hSarc e he
          simp only [hSf]; nlinarith
    refine ⟨Sf ts, ⟨hfeas, fun S'' hS'' => ?_⟩, ?_⟩
    · rw [hconst]; exact hSopt S'' hS''
    · unfold mm
      have hsub1 : Finset.univ.filter (fun i => S i = 0) ⊆ Finset.univ.filter (fun i => Sf ts i = 0) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simp [hSf, hi, huz i hi]
      have hsub2 : P.E.filter (fun e => S e.2 - S e.1 = (P.δ e.1 e.2 : ℝ)) ⊂
          P.E.filter (fun e => Sf ts e.2 - Sf ts e.1 = (P.δ e.1 e.2 : ℝ)) := by
        have hsub : P.E.filter (fun e => S e.2 - S e.1 = (P.δ e.1 e.2 : ℝ)) ⊆
            P.E.filter (fun e => Sf ts e.2 - Sf ts e.1 = (P.δ e.1 e.2 : ℝ)) := by
          intro e he
          obtain ⟨heE, ht⟩ := Finset.mem_filter.1 he
          refine Finset.mem_filter.2 ⟨heE, ?_⟩
          have := hua e heE ht
          simp only [hSf, this]
          linarith
        rw [Finset.ssubset_iff_of_subset hsub]
        obtain ⟨he0E, h1, h2⟩ := Finset.mem_filter.1 he0
        refine ⟨e0, Finset.mem_filter.2 ⟨he0E, ?_⟩, ?_⟩
        · have e1 : u e0.1 = 1 := by simp [hu, h1]
          have e2 : u e0.2 = 0 := by simp [hu, h2]
          have : ts = sl e0 := by rw [hts, he0eq]
          simp only [hSf, e1, e2]
          simp only [hsl] at this
          linarith
        · intro h
          have := (Finset.mem_filter.1 h).2
          have := hslpos e0 he0
          simp only [hsl] at this
          linarith
      exact Nat.add_lt_add_of_le_of_lt (Finset.card_le_card hsub1) (Finset.card_lt_card hsub2)

theorem main {n : ℕ} (P : Project n) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (c : Fin (n + 2) → ℝ) (hne : (timeFeasibleSet P).Nonempty)
    (hbdd : Bornology.IsBounded (timeFeasibleSet P)) :
    ∃ S ∈ (timeFeasibleSet P).extremePoints ℝ, IsTimeOptimal P β c S := by
  have hcl : IsClosed (timeFeasibleSet P) := by
    have : timeFeasibleSet P = ({S : Fin (n+2) → ℝ | S 0 = 0} ∩ ⋂ i, {S | 0 ≤ S i}) ∩
        ⋂ e ∈ P.E, {S | (P.δ e.1 e.2 : ℝ) ≤ S e.2 - S e.1} := by
      ext S; simp [timeFeasibleSet, and_assoc]
    rw [this]
    refine IsClosed.inter (IsClosed.inter (isClosed_eq (continuous_apply 0) continuous_const)
      (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)))
      (isClosed_biInter fun e _ => isClosed_le continuous_const
        ((continuous_apply e.2).sub (continuous_apply e.1)))
  have hcomp : IsCompact (timeFeasibleSet P) := Metric.isCompact_of_isClosed_isBounded hcl hbdd
  have hcont : Continuous (npvObjective P β c) := by
    unfold npvObjective
    refine (continuous_finsetSum _ fun i _ => ?_).neg
    refine continuous_const.mul (Continuous.rpow continuous_const ?_ (fun _ => Or.inl hβ0.ne'))
    exact (continuous_apply i).add continuous_const
  obtain ⟨S0, hS0, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hopt0 : IsTimeOptimal P β c S0 := ⟨hS0, fun S' hS' => hmin hS'⟩
  set B := {k : ℕ | ∃ S, IsTimeOptimal P β c S ∧ mm P S = k} with hB
  have hBne : B.Nonempty := ⟨_, S0, hopt0, rfl⟩
  have hBbdd : BddAbove B := by
    refine ⟨(Finset.univ : Finset (Fin (n+2))).card + P.E.card, ?_⟩
    rintro k ⟨S, _, rfl⟩
    unfold mm
    exact Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
  obtain ⟨S, hSopt, hSm⟩ := Nat.sSup_mem hBne hBbdd
  have hmax : ∀ S', IsTimeOptimal P β c S' → mm P S' ≤ mm P S := by
    intro S' h'
    rw [hSm]; exact le_csSup hBbdd ⟨S', h', rfl⟩
  refine ⟨S, ?_, hSopt⟩
  rw [mem_extremePoints]
  refine ⟨hSopt.1, fun x1 hx1 x2 hx2 hseg => ?_⟩
  by_contra hcon
  obtain ⟨a, b, ha, hb, hab, hS⟩ := hseg
  have hcoord : ∀ i, S i = a * x1 i + b * x2 i := by
    intro i; rw [← hS]; simp
  have aux : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → a * p + b * q = 0 → p = 0 := by
    intro p q hp hq h
    have h1 : 0 ≤ a * p := mul_nonneg ha.le hp
    have h2 : 0 ≤ b * q := mul_nonneg hb.le hq
    have : a * p = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ha.ne'
    · exact h
  have hx1S : x1 ≠ S := by
    intro h
    apply hcon
    refine ⟨h, ?_⟩
    funext i
    have := hcoord i
    rw [h] at this
    have ha1 : a = 1 - b := by linarith
    rw [ha1] at this
    have hb' : b * (x2 i - S i) = 0 := by linarith
    rcases mul_eq_zero.1 hb' with h' | h'
    · exact absurd h' hb.ne'
    · linarith
  have hz : ∀ i, S i = 0 → x1 i - S i = 0 := by
    intro i hi
    have := aux (x1 i) (x2 i) (hx1.2.1 i) (hx2.2.1 i) (by rw [← hcoord i]; exact hi)
    rw [this, hi]; simp
  have ha' : ∀ e ∈ P.E, S e.2 - S e.1 = (P.δ e.1 e.2 : ℝ) →
      (x1 e.2 - S e.2) = (x1 e.1 - S e.1) := by
    intro e he ht
    have p1 := hx1.2.2 e he
    have p2 := hx2.2.2 e he
    have h1 := hcoord e.2
    have h2 := hcoord e.1
    have key : a * (x1 e.2 - x1 e.1 - P.δ e.1 e.2) + b * (x2 e.2 - x2 e.1 - P.δ e.1 e.2)
        = (S e.2 - S e.1) - (a + b) * (P.δ e.1 e.2 : ℝ) := by
      rw [h1, h2]; ring
    rw [hab, ht] at key
    have := aux (x1 e.2 - x1 e.1 - P.δ e.1 e.2) (x2 e.2 - x2 e.1 - P.δ e.1 e.2)
      (by linarith) (by linarith) (by rw [key]; ring)
    linarith
  obtain ⟨i, hi⟩ : ∃ i, x1 i ≠ S i := by
    by_contra h; push_neg at h; exact hx1S (funext h)
  have hex : ∃ d : Fin (n+2) → ℝ, (∀ i, S i = 0 → d i = 0) ∧
      (∀ e ∈ P.E, S e.2 - S e.1 = (P.δ e.1 e.2 : ℝ) → d e.2 = d e.1) ∧ ∃ i, 0 < d i := by
    rcases lt_or_gt_of_ne hi with h | h
    · refine ⟨fun i => S i - x1 i, fun i hi => ?_, fun e he ht => ?_, i, by linarith⟩
      · have := hz i hi; linarith
      · have := ha' e he ht; linarith
    · exact ⟨fun i => x1 i - S i, hz, ha', i, by linarith⟩
  obtain ⟨d, hd1, hd2, hd3⟩ := hex
  obtain ⟨S', hS'opt, hlt⟩ := step P β hβ0 hβ1 c hbdd S hSopt d hd1 hd2 hd3
  exact absurd (hmax S' hS'opt) (not_le.2 hlt)

end ProjSchedTW.NetPresentValue

open ProjSchedTW.NetPresentValue in
theorem solution {n : ℕ} (P : ProjSchedTW.NetPresentValue.Project n) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (c : Fin (n + 2) → ℝ) (hne : (ProjSchedTW.NetPresentValue.timeFeasibleSet P).Nonempty)
    (hbdd : Bornology.IsBounded (ProjSchedTW.NetPresentValue.timeFeasibleSet P)) :
    ∃ S ∈ (ProjSchedTW.NetPresentValue.timeFeasibleSet P).extremePoints ℝ,
      ProjSchedTW.NetPresentValue.IsTimeOptimal P β c S :=
  ProjSchedTW.NetPresentValue.main P β hβ0 hβ1 c hne hbdd
