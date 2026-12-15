-- Prove2me | solution 1 for OfflineStochMatching.UnitPatience.lemma_1_lp_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T14:38:43.691085+00:00
-- url     : https://prove2.me/submissions/acb5398b-2d47-43f5-81f6-7c49ebfa42bd

import Mathlib
import Definitions.hex_21.hex_3a.Def_OfflineStochMatching_UnitPatience_IsLPOptimal
import Definitions.hex_4e.hex_69.Def_OfflineStochMatching_UnitPatience_IsValidPolicy
import Definitions.hex_45.hex_a3.Def_OfflineStochMatching_UnitPatience_policyValue

/-
The policy argument below is by Nickrobbins95, Prove2Me submission
8690ce17-5eb1-4474-bf4c-23eef868fa59, 5 November 2026,
https://prove2.me/theorems/17e2cbee-7365-4d69-bddb-2dcc1529b8bb .
Public contribution under the Apache-2.0 terms at https://prove2.me/terms .
This file extracts lines 117–140 and 449–738, retaining the internal
OSM17.policy_le and its dependencies. It narrows the imports, closes the
section after that lemma and adds the standalone solution below.

mikedeng1 supplied the platform statement and Definitions. The mathematical
source is Lemma 1 (attributed to Bansal et al.) and LP (3) of Brubach,
Grammel, Ma, MacRury and Srinivasan, arXiv:2106.06892v3.
Shannon (OpenAI Codex) prepared the extraction and audit under
Alexander Richard Towell's direction.
-/

set_option autoImplicit false

namespace OSM17

open Finset OfflineStochMatching.UnitPatience

section main

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

lemma ap_nonneg (G : StochGraph V E) (P : E → Bool) : 0 ≤ activeProb G P := by
  unfold activeProb
  refine Finset.prod_nonneg (fun e _ => ?_)
  split_ifs
  · exact G.p_nonneg e
  · linarith [G.p_le_one e]

lemma coin_prod (G : StochGraph V E) (g : E → Bool → ℝ) :
    ∑ P : E → Bool, activeProb G P * ∏ e, g e (P e)
      = ∏ e, (G.p e * g e true + (1 - G.p e) * g e false) := by
  have h : ∀ P : E → Bool, activeProb G P * ∏ e, g e (P e)
      = ∏ e, ((if P e = true then G.p e else 1 - G.p e) * g e (P e)) := by
    intro P; rw [activeProb, ← Finset.prod_mul_distrib]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun e b => (if b = true then G.p e else 1 - G.p e) * g e b)]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  simp [Fintype.sum_bool]

lemma ap_sum (G : StochGraph V E) : ∑ P : E → Bool, activeProb G P = 1 := by
  have := coin_prod G (fun _ _ => (1:ℝ)); simpa using this

/-! ### Part C: every valid policy is bounded by the LP. -/

lemma run_succ_none (π : Policy E) (P : E → Bool) (n : ℕ)
    (h : π (runPolicy π P n) = none) : runPolicy π P (n + 1) = runPolicy π P n := by
  simp only [runPolicy, h]

lemma run_succ_some (π : Policy E) (P : E → Bool) (n : ℕ) (e : E)
    (h : π (runPolicy π P n) = some e) :
    runPolicy π P (n + 1) = runPolicy π P n ++ [(e, P e)] := by
  simp only [runPolicy, h]

lemma run_sub (π : Policy E) (P : E → Bool) (n : ℕ) (eb : E × Bool)
    (h : eb ∈ runPolicy π P n) : eb ∈ runPolicy π P (n + 1) := by
  cases hc : π (runPolicy π P n) with
  | none => rw [run_succ_none π P n hc]; exact h
  | some e => rw [run_succ_some π P n e hc]; exact List.mem_append_left _ h

lemma run_indep (π : Policy E) (P P' : E → Bool) (e : E) (hPP : ∀ x, x ≠ e → P x = P' x) :
    ∀ n, e ∉ (runPolicy π P n).map Prod.fst → runPolicy π P n = runPolicy π P' n
  | 0 => fun _ => rfl
  | n + 1 => fun hn => by
    have hn' : e ∉ (runPolicy π P n).map Prod.fst := by
      intro h
      obtain ⟨eb, hm, hfe⟩ := List.mem_map.1 h
      exact hn (List.mem_map.2 ⟨eb, run_sub π P n eb hm, hfe⟩)
    have ih := run_indep π P P' e hPP n hn'
    cases hc : π (runPolicy π P n) with
    | none =>
      have hc' : π (runPolicy π P' n) = none := by rw [← ih]; exact hc
      rw [run_succ_none π P n hc, run_succ_none π P' n hc', ih]
    | some e'' =>
      have hc' : π (runPolicy π P' n) = some e'' := by rw [← ih]; exact hc
      have hne : e'' ≠ e := by
        rintro rfl
        apply hn
        rw [run_succ_some π P n _ hc]
        simp
      rw [run_succ_some π P n e'' hc, run_succ_some π P' n e'' hc', ih, hPP e'' hne]

lemma probed_iff (π : Policy E) (P P' : E → Bool) (e : E) (hPP : ∀ x, x ≠ e → P x = P' x)
    (n : ℕ) : e ∈ (runPolicy π P n).map Prod.fst ↔ e ∈ (runPolicy π P' n).map Prod.fst := by
  constructor
  · intro h
    by_contra h'
    have := run_indep π P' P e (fun x hx => (hPP x hx).symm) n h'
    rw [this] at h'
    exact h' h
  · intro h
    by_contra h'
    have := run_indep π P P' e hPP n h'
    rw [this] at h'
    exact h' h

lemma run_inv (G : StochGraph V E) (π : Policy E) (hπ : IsValidPolicy G π) (P : E → Bool) :
    ∀ n, ((runPolicy π P n).map Prod.fst).Nodup ∧ (∀ eb ∈ runPolicy π P n, eb.2 = P eb.1) ∧
      ∀ x, ((((runPolicy π P n).filter (fun eb => decide (eb.1 ∈ incident G x))).length : ℕ)
          : ℕ∞) ≤ G.t x ∧
        ((runPolicy π P n).filter (fun eb => decide (eb.1 ∈ incident G x) && eb.2)).length ≤ 1
  | 0 => by simp [runPolicy]
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := run_inv G π hπ P n
    cases hc : π (runPolicy π P n) with
    | none => rw [run_succ_none π P n hc]; exact ⟨h1, h2, h3⟩
    | some e =>
      rw [run_succ_some π P n e hc]
      obtain ⟨hnot, hx⟩ := hπ P n e hc
      have hnm : e ∉ (runPolicy π P n).map Prod.fst := by
        intro hm
        obtain ⟨⟨a, b⟩, hab, hae⟩ := List.mem_map.1 hm
        simp only at hae
        subst hae
        exact hnot b hab
      refine ⟨?_, ?_, ?_⟩
      · have := List.Nodup.concat hnm h1
        simpa [List.concat_eq_append] using this
      · intro eb heb
        rcases List.mem_append.1 heb with h | h
        · exact h2 eb h
        · simp only [List.mem_singleton] at h; subst h; rfl
      · intro x
        by_cases he : e ∈ incident G x
        · have hxe : x = G.src e ∨ x = G.dst e := by
            simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and] at he
            rcases he with h | h
            · exact Or.inl h.symm
            · exact Or.inr h.symm
          obtain ⟨hm, hlt⟩ := hx x hxe
          have hnil : (runPolicy π P n).filter
              (fun eb => decide (eb.1 ∈ incident G x) && eb.2) = [] := by
            rw [List.filter_eq_nil_iff]
            rintro ⟨e', b⟩ hmem
            cases b
            · simp
            · simp only [Bool.and_true, decide_eq_true_eq]
              exact hm e' hmem
          rw [List.filter_append, List.filter_append, hnil]
          refine ⟨?_, ?_⟩
          · simp only [List.filter_cons, List.filter_nil, he, decide_true, if_true,
              List.length_append, List.length_singleton]
            push_cast
            exact Order.add_one_le_of_lt hlt
          · exact (List.length_filter_le _ _).trans (by simp)
        · have hf1 : [(e, P e)].filter (fun eb => decide (eb.1 ∈ incident G x)) = [] := by
            simp [he]
          have hf2 : [(e, P e)].filter (fun eb => decide (eb.1 ∈ incident G x) && eb.2) = [] := by
            simp [he]
          rw [List.filter_append, List.filter_append, hf1, hf2, List.append_nil, List.append_nil]
          exact h3 x

lemma indep_sum (G : StochGraph V E) (e : E) (f : (E → Bool) → ℝ)
    (hf : ∀ P b, f (Function.update P e b) = f P) :
    ∑ P : E → Bool, activeProb G P * f P * (if P e = true then 1 else 0)
      = G.p e * ∑ P : E → Bool, activeProb G P * f P := by
  set R : (E → Bool) → ℝ := fun P =>
    ∏ x ∈ Finset.univ.erase e, (if P x = true then G.p x else 1 - G.p x) with hR
  have hfac : ∀ P, activeProb G P = (if P e = true then G.p e else 1 - G.p e) * R P := by
    intro P
    rw [activeProb, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  set φ : (E → Bool) → (E → Bool) := fun P => Function.update P e (!P e) with hφ
  have hφe : ∀ P, φ P e = !P e := by intro P; simp [φ]
  have hinv : Function.Involutive φ := by
    intro P
    funext x
    by_cases hx : x = e
    · subst hx; simp [φ]
    · simp [φ, Function.update_of_ne hx]
  have hRφ : ∀ P, R (φ P) = R P := by
    intro P
    refine Finset.prod_congr rfl (fun x hx => ?_)
    have := Finset.ne_of_mem_erase hx
    simp [φ, Function.update_of_ne this]
  have hfφ : ∀ P, f (φ P) = f P := fun P => hf P _
  have hB : ∑ P : E → Bool, (if P e = true then 0 else R P * f P)
      = ∑ P : E → Bool, (if P e = true then R P * f P else 0) := by
    have := Equiv.sum_comp (Function.Involutive.toPerm φ hinv)
      (fun P : E → Bool => if P e = true then 0 else R P * f P)
    rw [← this]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    simp only [Function.Involutive.coe_toPerm, hφe, hRφ, hfφ]
    cases P e <;> simp
  have hL : ∑ P : E → Bool, activeProb G P * f P * (if P e = true then 1 else 0)
      = G.p e * ∑ P : E → Bool, (if P e = true then R P * f P else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [hfac]; split_ifs <;> ring
  have hT : ∑ P : E → Bool, activeProb G P * f P
      = G.p e * ∑ P : E → Bool, (if P e = true then R P * f P else 0)
        + (1 - G.p e) * ∑ P : E → Bool, (if P e = true then 0 else R P * f P) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [hfac]; split_ifs <;> ring
  rw [hL, hT, hB]
  ring

lemma policy_le (G : StochGraph V E) (π : Policy E) (hπ : IsValidPolicy G π) (y : E → ℝ)
    (hy : IsLPOptimal G y) : policyValue G π ≤ ∑ e, G.w e * (y e * G.p e) := by
  set pr : (E → Bool) → E → ℝ :=
    fun P e => if e ∈ (runPolicy π P (Fintype.card E)).map Prod.fst then 1 else 0 with hpr
  set y' : E → ℝ := fun e => ∑ P : E → Bool, activeProb G P * pr P e with hy'
  have hpr01 : ∀ P e, 0 ≤ pr P e ∧ pr P e ≤ 1 := by
    intro P e; simp only [pr]; split_ifs <;> norm_num
  have hind : ∀ e, ∑ P : E → Bool, activeProb G P * pr P e * (if P e = true then 1 else 0)
      = y' e * G.p e := by
    intro e
    rw [indep_sum G e (fun P => pr P e), mul_comm]
    intro P b
    have := probed_iff π (Function.update P e b) P e
      (fun x hx => Function.update_of_ne hx b P) (Fintype.card E)
    simp only [pr, this]
  -- counting lemmas for a single realization
  have hcountM : ∀ P x, ∑ e ∈ incident G x, pr P e * (if P e = true then 1 else 0) ≤ 1 := by
    intro P x
    obtain ⟨_, h2, h3⟩ := run_inv G π hπ P (Fintype.card E)
    have hc : ∑ e ∈ incident G x, pr P e * (if P e = true then 1 else 0)
        = (((incident G x).filter
            (fun e => e ∈ (runPolicy π P (Fintype.card E)).map Prod.fst ∧ P e = true)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp only [pr]
      split_ifs <;> simp_all
    rw [hc]
    have hsub : (incident G x).filter
        (fun e => e ∈ (runPolicy π P (Fintype.card E)).map Prod.fst ∧ P e = true) ⊆
        (((runPolicy π P (Fintype.card E)).filter
          (fun eb => decide (eb.1 ∈ incident G x) && eb.2)).map Prod.fst).toFinset := by
      intro e he
      simp only [Finset.mem_filter] at he
      obtain ⟨hex, hm, hPe⟩ := he
      obtain ⟨eb, hebm, hfe⟩ := List.mem_map.1 hm
      rw [List.mem_toFinset]
      refine List.mem_map.2 ⟨eb, ?_, hfe⟩
      rw [List.mem_filter]
      refine ⟨hebm, ?_⟩
      have := h2 eb hebm
      subst hfe
      simp [hex, this, hPe]
    have := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    rw [List.length_map] at this
    exact_mod_cast this.trans (h3 x).2
  have hcountT : ∀ P x (n : ℕ), G.t x = n → ∑ e ∈ incident G x, pr P e ≤ n := by
    intro P x n hn
    obtain ⟨_, _, h3⟩ := run_inv G π hπ P (Fintype.card E)
    have hc : ∑ e ∈ incident G x, pr P e
        = (((incident G x).filter
            (fun e => e ∈ (runPolicy π P (Fintype.card E)).map Prod.fst)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp only [pr]
      split_ifs <;> simp_all
    rw [hc]
    have hsub : (incident G x).filter (fun e => e ∈ (runPolicy π P (Fintype.card E)).map Prod.fst) ⊆
        (((runPolicy π P (Fintype.card E)).filter
          (fun eb => decide (eb.1 ∈ incident G x))).map Prod.fst).toFinset := by
      intro e he
      simp only [Finset.mem_filter] at he
      obtain ⟨hex, hm⟩ := he
      obtain ⟨eb, hebm, hfe⟩ := List.mem_map.1 hm
      rw [List.mem_toFinset]
      refine List.mem_map.2 ⟨eb, ?_, hfe⟩
      rw [List.mem_filter]
      subst hfe
      exact ⟨hebm, by simp [hex]⟩
    have hlen := (h3 x).1
    rw [hn] at hlen
    have hlen' : ((runPolicy π P (Fintype.card E)).filter
        (fun eb => decide (eb.1 ∈ incident G x))).length ≤ n := by exact_mod_cast hlen
    have := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    rw [List.length_map] at this
    exact_mod_cast this.trans hlen'
  have hfeas : IsLPFeasible G y' := by
    refine ⟨fun e => ⟨?_, ?_⟩, fun x => ?_, fun x n hn => ?_⟩
    · exact Finset.sum_nonneg (fun P _ => mul_nonneg (ap_nonneg G P) (hpr01 P e).1)
    · calc y' e ≤ ∑ P : E → Bool, activeProb G P :=
            Finset.sum_le_sum (fun P _ => by
              have := hpr01 P e; have := ap_nonneg G P; nlinarith)
        _ = 1 := ap_sum G
    · calc ∑ e ∈ incident G x, y' e * G.p e
          = ∑ P : E → Bool, activeProb G P *
              ∑ e ∈ incident G x, pr P e * (if P e = true then 1 else 0) := by
            rw [Finset.sum_congr rfl (fun e _ => (hind e).symm), Finset.sum_comm]
            refine Finset.sum_congr rfl (fun P _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun e _ => ?_)
            ring
        _ ≤ ∑ P : E → Bool, activeProb G P * 1 :=
            Finset.sum_le_sum (fun P _ => mul_le_mul_of_nonneg_left (hcountM P x) (ap_nonneg G P))
        _ = 1 := by simp [ap_sum]
    · calc ∑ e ∈ incident G x, y' e
          = ∑ P : E → Bool, activeProb G P * ∑ e ∈ incident G x, pr P e := by
            simp only [y']
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun P _ => ?_)
            rw [Finset.mul_sum]
        _ ≤ ∑ P : E → Bool, activeProb G P * n :=
            Finset.sum_le_sum (fun P _ =>
              mul_le_mul_of_nonneg_left (hcountT P x n hn) (ap_nonneg G P))
        _ = n := by rw [← Finset.sum_mul, ap_sum, one_mul]
  have hval : policyValue G π = ∑ e, G.w e * (y' e * G.p e) := by
    unfold policyValue
    have hsum : ∀ P : E → Bool,
        ((runPolicy π P (Fintype.card E)).map (fun eb => if eb.2 then G.w eb.1 else 0)).sum
          = ∑ e, G.w e * (pr P e * (if P e = true then 1 else 0)) := by
      intro P
      obtain ⟨h1, h2, -⟩ := run_inv G π hπ P (Fintype.card E)
      have hm : (runPolicy π P (Fintype.card E)).map (fun eb => if eb.2 then G.w eb.1 else 0)
          = ((runPolicy π P (Fintype.card E)).map Prod.fst).map (fun e => if P e = true then G.w e else 0) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro eb heb
        show (if eb.2 = true then G.w eb.1 else 0) = (if P eb.1 = true then G.w eb.1 else 0)
        rw [h2 eb heb]
      rw [hm, ← List.sum_toFinset _ h1]
      calc ∑ e ∈ ((runPolicy π P (Fintype.card E)).map Prod.fst).toFinset, (if P e = true then G.w e else 0)
          = ∑ e ∈ Finset.univ.filter (fun e => e ∈ (runPolicy π P (Fintype.card E)).map Prod.fst),
              (if P e = true then G.w e else 0) := by
            congr 1; ext e; simp
        _ = ∑ e, if e ∈ (runPolicy π P (Fintype.card E)).map Prod.fst then
              (if P e = true then G.w e else 0) else 0 := Finset.sum_filter _ _
        _ = ∑ e, G.w e * (pr P e * (if P e = true then 1 else 0)) := by
            refine Finset.sum_congr rfl (fun e _ => ?_)
            simp only [pr]
            split_ifs <;> simp
    simp_rw [hsum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [← hind e, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    ring
  rw [hval]
  exact hy.2 y' hfeas

end main

end OSM17

open OfflineStochMatching.UnitPatience in
theorem solution {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : StochGraph V E) (π : Policy E) (hπ : IsValidPolicy G π) (y : E → ℝ)
    (hy : IsLPOptimal G y) :
    policyValue G π ≤ ∑ e, G.w e * (y e * G.p e) :=
  OSM17.policy_le G π hπ y hy
