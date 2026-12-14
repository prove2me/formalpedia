-- Prove2me | solution 1 for GeneralQPA.lemma_S4_17
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T13:01:53.653125+00:00
-- url     : https://prove2.me/submissions/937b159c-3ff6-4f5f-adab-b533c5985358

import Mathlib
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates
set_option autoImplicit false
namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

lemma rt_mem {d : ℕ} (x : Fin d → ℝ) (k : Fin d) (R : ℝ) :
    (∀ h : (realTerminal x k R).val + 1 < d, R < x k - x (nextRow (realTerminal x k R) h)) ∧
    ∀ j : Fin d, (∀ h : j.val + 1 < d, R < x k - x (nextRow j h)) → realTerminal x k R ≤ j := by
  have hne : (Finset.univ.filter fun i : Fin d =>
      ∀ h : i.val + 1 < d, R < x k - x (nextRow i h)).Nonempty := by
    refine ⟨⟨d - 1, by have := k.2; omega⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; have := k.2; change d - 1 + 1 < d at h; omega
  unfold realTerminal
  rw [dif_pos hne]
  refine ⟨?_, ?_⟩
  · have := Finset.min'_mem _ hne
    simpa using this
  · intro j hj
    exact Finset.min'_le _ _ (by simpa using hj)

lemma rt_ge {d : ℕ} (x : Fin d → ℝ) (hx : Antitone x) (k : Fin d) (R : ℝ) (hR : 0 ≤ R) :
    k ≤ realTerminal x k R := by
  by_contra hlt
  push_neg at hlt
  have h1 : (realTerminal x k R).val + 1 < d := by
    have := k.2; have : (realTerminal x k R).val < k.val := hlt; omega
  have := (rt_mem x k R).1 h1
  have h2 : x k ≤ x (nextRow (realTerminal x k R) h1) := by
    apply hx
    show (realTerminal x k R).val + 1 ≤ k.val
    exact hlt
  linarith

lemma rt_iff {d : ℕ} (x : Fin d → ℝ) (hx : Antitone x) (k i : Fin d) (R : ℝ) (hki : k < i) :
    i ≤ realTerminal x k R ↔ x k - x i ≤ R := by
  constructor
  · intro hi
    by_contra hlt
    push_neg at hlt
    have hk : (k : ℕ) < i := hki
    have hj : (i.val - 1) + 1 < d := by have := i.2; omega
    have hmin := (rt_mem x k R).2 ⟨i.val - 1, by omega⟩ (by
      intro h
      have : nextRow (⟨i.val - 1, by omega⟩ : Fin d) h = i := Fin.ext (by simp [nextRow]; omega)
      rw [this]; exact hlt)
    have : (realTerminal x k R).val ≤ i.val - 1 := hmin
    have : i.val ≤ (realTerminal x k R).val := hi
    omega
  · intro h
    by_contra hlt
    push_neg at hlt
    have hl : (realTerminal x k R).val < i.val := hlt
    have h1 : (realTerminal x k R).val + 1 < d := by have := i.2; omega
    have := (rt_mem x k R).1 h1
    have h2 : x i ≤ x (nextRow (realTerminal x k R) h1) := by
      apply hx
      show (realTerminal x k R).val + 1 ≤ i.val
      omega
    linarith

noncomputable def Ut {d : ℕ} (p : Fin d → ℝ) (k : Fin d) (R : ℝ) (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  if k < i then
    (if nGap x k i ≤ R then nGap x k i * specGap p k i / (p k * R)
      else specGap p k i / (specGap p k i + p i * R / nGap x k i))
  else if i = k then 1 else specGap p k i / (specGap p k i + p i * R / nGap x k i)

lemma main_eq {d : ℕ} (p : Fin d → ℝ) (k : Fin d) (R : ℝ) (hR : 0 ≤ R) (x : Fin d → ℝ)
    (hx : Antitone x) :
    mainTermAll p k R x = ∏ i, Ut p k R i x := by
  unfold mainTermAll
  rw [Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hge := rt_ge x hx k R hR
  unfold Ut
  by_cases hki : k < i
  · have hiff := rt_iff x hx k i R hki
    by_cases hle : nGap x k i ≤ R
    · have : i ≤ realTerminal x k R := hiff.2 hle
      simp [hki, hle, this, hki.le]
    · have : ¬ i ≤ realTerminal x k R := fun h => hle (hiff.1 h)
      simp [hki, hle, this, hki.le]
  · by_cases hik : i = k
    · subst hik; simp [hge]
    · have : ¬ (k ≤ i) := by
        intro h; exact hki (lt_of_le_of_ne h (Ne.symm hik))
      simp [hki, hik, this]

lemma Ut_cont {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) (ϵ : ℝ)
    (hϵ : 0 < ϵ) (R : ℝ) (hR : 0 ≤ R) (i : Fin d) :
    ContinuousOn (Ut p k R i) (typicalRegion p ϵ) := by
  have hp0 : ∀ i, 0 ≤ p i := hp.1.2.1
  have hps : StrictAnti p := hp.2
  have hcg : Continuous fun x : Fin d → ℝ => nGap x k i := by
    unfold nGap; fun_prop
  by_cases hki : k < i
  · have hpk : p i < p k := hps hki
    have hpk0 : 0 < p k := lt_of_le_of_lt (hp0 i) hpk
    have hD : 0 < specGap p k i := by unfold specGap; linarith
    have hpos : ∀ x ∈ typicalRegion p ϵ, 0 < nGap x k i := by
      intro x hx
      have := hx.2.2.2.1 k i hki
      unfold nGap; linarith
    have hg : ContinuousOn (fun x : Fin d → ℝ =>
        specGap p k i / (specGap p k i + p i * R / nGap x k i)) (typicalRegion p ϵ) := by
      apply ContinuousOn.div continuousOn_const
      · exact continuousOn_const.add (continuousOn_const.div hcg.continuousOn
          (fun x hx => (hpos x hx).ne'))
      · intro x hx
        have h2 := hpos x hx
        have h3 : 0 ≤ p i * R / nGap x k i := by have := hp0 i; positivity
        linarith
    have hf : ContinuousOn (fun x : Fin d → ℝ =>
        nGap x k i * specGap p k i / (p k * R)) (typicalRegion p ϵ) :=
      ((hcg.mul continuous_const).div_const _).continuousOn
    have hU : Ut p k R i = fun x => if nGap x k i ≤ R then nGap x k i * specGap p k i / (p k * R)
        else specGap p k i / (specGap p k i + p i * R / nGap x k i) :=
      funext fun x => by simp only [Ut, hki, if_true]
    rw [hU]
    apply ContinuousOn.if
    · intro a ha
      have hfr := frontier_le_subset_eq hcg (continuous_const (y := R)) ha.2
      have hfr : nGap a k i = R := hfr
      have hpa := hpos a ha.1
      have hRp : R ≠ 0 := by rw [← hfr]; exact hpa.ne'
      simp only [hfr]
      have : specGap p k i + p i = p k := by unfold specGap; ring
      have e1 : p i * R / R = p i := mul_div_cancel_right₀ _ hRp
      rw [e1, this]
      field_simp
    · exact hf.mono Set.inter_subset_left
    · exact hg.mono Set.inter_subset_left
  · by_cases hik : i = k
    · subst hik
      have hU : Ut p i R i = fun _ => 1 := funext fun x => by simp [Ut]
      rw [hU]; exact continuousOn_const
    · have hlt : i < k := lt_of_le_of_ne (not_lt.1 hki) hik
      have hpk : p k < p i := hps hlt
      have hD : specGap p k i < 0 := by unfold specGap; linarith
      have hneg : ∀ x ∈ typicalRegion p ϵ, nGap x k i < 0 := by
        intro x hx
        have := hx.2.2.2.1 i k hlt
        unfold nGap; linarith
      have hU : Ut p k R i = fun x => specGap p k i / (specGap p k i + p i * R / nGap x k i) :=
        funext fun x => by simp only [Ut, hki, if_false, hik]
      rw [hU]
      apply ContinuousOn.div continuousOn_const
      · exact continuousOn_const.add (continuousOn_const.div hcg.continuousOn
          (fun x hx => (hneg x hx).ne))
      · intro x hx
        have h2 := hneg x hx
        have h3 : p i * R / nGap x k i ≤ 0 := by
          have := hp0 i
          exact div_nonpos_of_nonneg_of_nonpos (by positivity) h2.le
        linarith

theorem main {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) (ϵ : ℝ)
    (hϵ : IsAdmissibleEps p ϵ) (R : ℝ) (hR : 0 ≤ R) :
    ContinuousOn (mainTermAll p k R) (typicalRegion p ϵ) := by
  have h : ContinuousOn (fun x => ∏ i, Ut p k R i x) (typicalRegion p ϵ) :=
    continuousOn_finsetProd _ fun i _ => Ut_cont p hp k ϵ hϵ.1 R hR i
  refine h.congr fun x hx => ?_
  exact main_eq p k R hR x hx.1

end GeneralQPA

theorem solution {d : ℕ} (p : Fin d → ℝ) (hp : GeneralQPA.IsNondegSpectrum p) (k : Fin d) (ϵ : ℝ)
    (hϵ : GeneralQPA.IsAdmissibleEps p ϵ) (R : ℝ) (hR : 0 ≤ R) :
    ContinuousOn (GeneralQPA.mainTermAll p k R) (GeneralQPA.typicalRegion p ϵ) :=
  GeneralQPA.main p hp k ϵ hϵ R hR
