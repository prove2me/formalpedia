-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.demand_flow_swap_mixture
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:08:07.17056+00:00
-- url     : https://prove2.me/submissions/ca55f9c5-c665-4686-976d-639a058803b7

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace MIX

variable {n m : ℕ}

lemma ite_inst {α : Type} {c : Prop} (i1 i2 : Decidable c) (a b : α) :
    @ite α c i1 a b = @ite α c i2 a b := by
  cases i1 <;> cases i2 <;> first | rfl | contradiction

lemma iteF {α : Type} (i : Decidable False) (a b : α) : @ite α False i a b = b := by
  cases i with
  | isFalse _ => rfl
  | isTrue h => exact h.elim

lemma balance_eq {V : Type} [Fintype V] [DecidableEq V] (H : Network V (V × V))
    (adj : V → V → Prop)
    (hH : H.graph = ⟨Prod.fst, Prod.snd, Finset.univ.filter (fun a => adj a.1 a.2)⟩)
    (g : V × V → ℝ) (v : V) :
    balance H g v = (∑ u, if adj u v then g (u, v) else 0) -
      ∑ w, if adj v w then g (v, w) else 0 := by
  unfold balance
  rw [hH]
  simp only [Finset.filter_filter, Finset.sum_filter]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · rw [Fintype.sum_prod_type]
    simp only
    rw [Finset.sum_eq_single v]
    · apply Finset.sum_congr rfl; intro w _; simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro w _; simp [hb]
    · simp

lemma warm_graph (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ) :
    (warmNetwork G r T q).graph =
      ⟨Prod.fst, Prod.snd, Finset.univ.filter (fun a => warmAdj G r T a.1 a.2)⟩ := by
  unfold warmNetwork; congr

section
variable (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
  (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g)
include hg

lemma bal_s (v : {v : Fin n // v ≠ r}) :
    ∑ e ∈ G.arcs.filter (fun e => G.head e = v.val),
      g (.inl v, .inr (.inl e)) = 1 := by
  have h := hg.2.2 (.inl v)
  rw [balance_eq _ _ (warm_graph G r T q)] at h
  simp only [warmNetwork] at h
  simp only [Fintype.sum_sum_type] at h
  simp only [warmAdj] at h
  simp at h
  rw [← h, Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ G.arcs)]
  · apply Finset.sum_congr rfl; intro e he; simp [he]
  · intro e _ he; simp [he]

lemma bal_y (e : Fin m) :
    ∑ f : {f : Fin m // f ∈ T}, (if e ∈ G.arcs ∧ f.val ∈ pathEdges G T e then
        g (.inr (.inl e), .inr (.inr f)) else 0) =
      ∑ v : {v : Fin n // v ≠ r}, (if e ∈ G.arcs ∧ G.head e = v.val then
        g (.inl v, .inr (.inl e)) else 0) := by
  have h := hg.2.2 (.inr (.inl e))
  rw [balance_eq _ _ (warm_graph G r T q)] at h
  simp only [warmNetwork] at h
  simp only [Fintype.sum_sum_type] at h
  simp only [warmAdj] at h
  simp at h
  rw [sub_eq_zero] at h
  convert h.symm using 2
  all_goals first | exact ite_inst _ _ _ _ | exact Finset.univ_eq_attach T

lemma bal_t (f : {f : Fin m // f ∈ T}) :
    ∑ e : Fin m, (if e ∈ G.arcs ∧ f.val ∈ pathEdges G T e then
        g (.inr (.inl e), .inr (.inr f)) else 0) = 1 := by
  have h := hg.2.2 (.inr (.inr f))
  rw [balance_eq _ _ (warm_graph G r T q)] at h
  simp only [warmNetwork] at h
  simp only [Fintype.sum_sum_type] at h
  simp only [warmAdj] at h
  simp at h
  convert h using 3
  exact ite_inst _ _ _ _

end

lemma proj_eq (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g)
    (e : Fin m) :
    warmProjection G r T g e = ∑ v : {v : Fin n // v ≠ r},
      (if e ∈ G.arcs ∧ G.head e = v.val then g (.inl v, .inr (.inl e)) else 0) := by
  unfold warmProjection
  by_cases h : G.head e ≠ r
  · rw [dif_pos h, Finset.sum_eq_single ⟨G.head e, h⟩]
    · by_cases he : e ∈ G.arcs
      · simp [he]
      · rw [if_neg (by tauto)]
        apply hg.2.1
        rw [warm_graph]
        intro hmem
        rw [Finset.mem_filter] at hmem
        exact he hmem.2.1
    · intro b _ hb
      rw [if_neg]
      rintro ⟨_, h2⟩
      exact hb (Subtype.ext h2.symm)
    · simp
  · rw [dif_neg h]
    symm
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg]
    rintro ⟨_, h2⟩
    exact v.2 (h2 ▸ (not_not.mp h))

lemma sum01 {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hs : ∑ i, x i = 1) : ∃! i, x i = 1 := by
  have hnn : ∀ i, 0 ≤ x i := fun i => by rcases hx i with h | h <;> rw [h] <;> norm_num
  obtain ⟨i, hi⟩ : ∃ i, x i = 1 := by
    by_contra hc
    push_neg at hc
    have : ∑ i, x i = 0 := Finset.sum_eq_zero (fun i _ => (hx i).resolve_right (hc i))
    linarith
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hne
  have : x j + x i ≤ ∑ k, x k := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hnn k)
  linarith

lemma sum01_le {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1)
    {i j : ι} (hij : i ≠ j) (hi : x i = 1) (hj : x j = 1) : 2 ≤ ∑ k, x k := by
  have hnn : ∀ i, 0 ≤ x i := fun i => by rcases hx i with h | h <;> rw [h] <;> norm_num
  have : x i + x j ≤ ∑ k, x k := by
    rw [← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hnn k)
  linarith

lemma ite01 {c : Prop} [Decidable c] {y : ℝ} (hy : y = 0 ∨ y = 1) :
    (if c then y else 0) = 0 ∨ (if c then y else 0) = 1 := by
  split_ifs
  · exact hy
  · exact Or.inl rfl

open Finset

section BV
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

lemma pin_sum (F : V → E → ℝ) (v : V) (e : E) (hrow : ∀ s, s ≠ v → ∑ x, F s x = 1) :
    ∑ χ : V → E, (∏ s, F s (χ s)) * (if χ v = e then 1 else 0) = F v e := by
  classical
  let G : V → E → ℝ := fun s x => F s x * (if s = v then (if x = e then 1 else 0) else 1)
  have hG : ∀ χ : V → E, (∏ s, F s (χ s)) * (if χ v = e then 1 else 0) = ∏ s, G s (χ s) := by
    intro χ
    simp only [G, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  simp_rw [hG]
  rw [← Fintype.prod_sum (fun s x => G s x)]
  rw [Finset.prod_eq_single v]
  · simp only [G, if_true]
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro s _ hs
    simp only [G, if_neg hs, mul_one]
    exact hrow s hs
  · simp

lemma all_sum (F : V → E → ℝ) (hrow : ∀ s, ∑ x, F s x = 1) :
    ∑ χ : V → E, ∏ s, F s (χ s) = 1 := by
  rw [← Fintype.prod_sum (fun s x => F s x)]
  simp [hrow]

theorem core {T : Type} [Fintype T] [DecidableEq T] (ψ : V ≃ T) (c : V → E → T → ℝ)
    (hc0 : ∀ v e f, 0 ≤ c v e f) (hrow : ∀ v, ∑ e, ∑ f, c v e f = 1)
    (hcol : ∀ f, ∑ v, ∑ e, c v e f = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (χ : ι → V → E) (τ : ι → V ≃ T),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, 0 < w i → ∀ v, 0 < c v (χ i v) (τ i v)) ∧
      ∀ v e f, ∑ i, w i * (if χ i v = e ∧ τ i v = f then 1 else 0) = c v e f := by
  classical
  let A : V → T → ℝ := fun v f => ∑ e, c v e f
  have hA0 : ∀ v f, 0 ≤ A v f := fun v f => Finset.sum_nonneg (fun e _ => hc0 v e f)
  have hcA : ∀ v e f, c v e f ≤ A v f := fun v e f =>
    Finset.single_le_sum (f := fun e => c v e f) (fun e _ => hc0 v e f) (Finset.mem_univ e)
  let M : Matrix V V ℝ := fun v u => A v (ψ u)
  have hM : M ∈ doublyStochastic ℝ V := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun v u => hA0 v (ψ u), fun v => ?_, fun u => ?_⟩
    · show ∑ u, A v (ψ u) = 1
      rw [Equiv.sum_comp ψ (fun f => A v f)]
      simp only [A]; rw [Finset.sum_comm]; exact hrow v
    · show ∑ v, A v (ψ u) = 1
      exact hcol (ψ u)
  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hMent : ∀ v u, M v u = ∑ π : Equiv.Perm V, w π * (if π v = u then 1 else 0) := by
    intro v u
    have := congrFun (congrFun hwM v) u
    rw [← this]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro π _
    congr 1
    simp [Equiv.Perm.permMatrix, Pi.single_apply]
  have hpos : ∀ π : Equiv.Perm V, 0 < w π → ∀ v, 0 < A v (ψ (π v)) := by
    intro π hπ v
    have h := hMent v (π v)
    have : w π * (if π v = π v then 1 else 0) ≤ ∑ π' : Equiv.Perm V, w π' * (if π' v = π v then 1 else 0) :=
      Finset.single_le_sum (f := fun π' => w π' * (if π' v = π v then (1 : ℝ) else 0))
        (fun π' _ => mul_nonneg (hw0 π') (by split_ifs <;> norm_num)) (Finset.mem_univ π)
    simp only [if_true, mul_one] at this
    show 0 < M v (π v)
    rw [h]; linarith
  let ρ : V → T → E → ℝ := fun v f e => c v e f / A v f
  have hρ0 : ∀ v f e, 0 ≤ ρ v f e := fun v f e => div_nonneg (hc0 v e f) (hA0 v f)
  have hρs : ∀ v f, 0 < A v f → ∑ e, ρ v f e = 1 := by
    intro v f h
    simp only [ρ]; rw [← Finset.sum_div]; exact div_self (ne_of_gt h)
  let ι := Equiv.Perm V × (V → E)
  let W : ι → ℝ := fun i => w i.1 * ∏ s, ρ s (ψ (i.1 s)) (i.2 s)
  let τ : ι → V ≃ T := fun i => i.1.trans ψ
  refine ⟨ι, inferInstance, W, fun i => i.2, τ, fun i => ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg (hw0 _) (Finset.prod_nonneg (fun s _ => hρ0 _ _ _))
  · show ∑ i : Equiv.Perm V × (V → E), w i.1 * ∏ s, ρ s (ψ (i.1 s)) (i.2 s) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← hw1]
    apply Finset.sum_congr rfl
    intro π _
    by_cases hπ : w π = 0
    · simp [hπ]
    · have hp := hpos π (lt_of_le_of_ne (hw0 π) (Ne.symm hπ))
      rw [all_sum (fun s e => ρ s (ψ (π s)) e) (fun s => hρs s _ (hp s)), mul_one]
  · rintro ⟨π, χ⟩ hW v
    have hW' : 0 < w π * ∏ s, ρ s (ψ (π s)) (χ s) := hW
    have hπ : 0 < w π := by
      by_contra h
      have : w π = 0 := le_antisymm (not_lt.1 h) (hw0 π)
      rw [this, zero_mul] at hW'; exact lt_irrefl _ hW'
    have hprod : 0 < ∏ s, ρ s (ψ (π s)) (χ s) := by
      by_contra h
      have : ∏ s, ρ s (ψ (π s)) (χ s) = 0 :=
        le_antisymm (not_lt.1 h) (Finset.prod_nonneg (fun s _ => hρ0 _ _ _))
      rw [this, mul_zero] at hW'; exact lt_irrefl _ hW'
    have hne : ρ v (ψ (π v)) (χ v) ≠ 0 := by
      intro h0
      rw [Finset.prod_eq_zero (Finset.mem_univ v) h0] at hprod
      exact lt_irrefl _ hprod
    have hρp : 0 < ρ v (ψ (π v)) (χ v) := lt_of_le_of_ne (hρ0 _ _ _) (Ne.symm hne)
    simp only [ρ] at hρp
    show 0 < c v (χ v) (ψ (π v))
    rcases lt_or_eq_of_le (hc0 v (χ v) (ψ (π v))) with h | h
    · exact h
    · rw [← h, zero_div] at hρp; exact absurd hρp (lt_irrefl _)
  · intro v e f
    show ∑ i : Equiv.Perm V × (V → E), w i.1 * (∏ s, ρ s (ψ (i.1 s)) (i.2 s)) *
        (if i.2 v = e ∧ ψ (i.1 v) = f then 1 else 0) = c v e f
    rw [Fintype.sum_prod_type]
    have step : ∀ π : Equiv.Perm V, ∑ χ : V → E, w π * (∏ s, ρ s (ψ (π s)) (χ s)) *
        (if χ v = e ∧ ψ (π v) = f then 1 else 0) =
        w π * (if ψ (π v) = f then 1 else 0) * ρ v f e := by
      intro π
      by_cases hπ : w π = 0
      · simp [hπ]
      have hp := hpos π (lt_of_le_of_ne (hw0 π) (Ne.symm hπ))
      by_cases hf : ψ (π v) = f
      · have := pin_sum (fun s x => ρ s (ψ (π s)) x) v e (fun s _ => hρs s _ (hp s))
        simp only [hf, and_true, if_true, mul_one] at this ⊢
        rw [← this, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro χ _; ring
      · simp [hf]
    simp_rw [step]
    rw [← Finset.sum_mul]
    have hsum : ∑ π : Equiv.Perm V, w π * (if ψ (π v) = f then 1 else 0) = A v f := by
      have := hMent v (ψ.symm f)
      simp only [M, Equiv.apply_symm_apply] at this
      rw [this]
      apply Finset.sum_congr rfl; intro π _
      congr 1
      by_cases h : π v = ψ.symm f
      · rw [if_pos h, if_pos (by rw [h]; simp)]
      · rw [if_neg h, if_neg (fun h' => h (by rw [← h']; simp))]
    rw [hsum]
    simp only [ρ]
    by_cases hA : A v f = 0
    · have : c v e f = 0 := le_antisymm (hA ▸ hcA v e f) (hc0 v e f)
      rw [hA, this]; simp
    · field_simp

end BV

theorem main (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (R : ι → Finset (Fin m)) (σ : ι → {f // f ∈ T} → Fin m),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, 0 < w i → R i ⊆ G.arcs ∧ (∀ a ∈ R i, G.head a ≠ r) ∧
        (∀ v, v ≠ r → ∃! a, a ∈ R i ∧ G.head a = v) ∧ Function.Injective (σ i) ∧
        (∀ e ∈ R i, ∃ f, σ i f = e) ∧ (∀ f, σ i f ∈ R i ∧ f.1 ∈ pathEdges G T (σ i f))) ∧
      ∀ e, warmProjection G r T g e = ∑ i, w i * incidence (R i) e := by
  set P := warmProjection G r T g with hPdef
  have hPe : ∀ e, P e = ∑ v : {v : Fin n // v ≠ r},
      (if e ∈ G.arcs ∧ G.head e = v.val then g (.inl v, .inr (.inl e)) else 0) :=
    fun e => proj_eq G r T q g hg e
  let X : {f // f ∈ T} → Fin m → ℝ := fun f e =>
    if e ∈ G.arcs ∧ f.val ∈ pathEdges G T e then g (.inr (.inl e), .inr (.inr f)) else 0
  have hX0 : ∀ f e, 0 ≤ X f e := fun f e => by
    simp only [X]; split_ifs
    · exact hg.1 _
    · exact le_refl _
  have hXs : ∀ f, ∑ e, X f e = 1 := fun f => bal_t G r T q g hg f
  have hY : ∀ e, ∑ f, X f e = P e := fun e => by rw [hPe]; exact bal_y G r T q g hg e
  have hProot : ∀ e, G.head e = r → P e = 0 := by
    intro e hr; rw [hPdef]; unfold warmProjection; rw [dif_neg (not_not.2 hr)]
  have hXroot : ∀ f e, G.head e = r → X f e = 0 := by
    intro f e hr
    have h1 : ∑ f', X f' e = 0 := by rw [hY]; exact hProot e hr
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun f' _ => hX0 f' e)).1 h1 f (Finset.mem_univ f)
  have hPv : ∀ v : {v : Fin n // v ≠ r}, ∑ e, (if G.head e = v.val then P e else 0) = 1 := by
    intro v
    rw [← bal_s G r T q g hg v, Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ G.arcs)]
    · apply Finset.sum_congr rfl; intro e he
      by_cases hh : G.head e = v.val
      · rw [if_pos hh, if_pos hh, hPdef]; unfold warmProjection
        have hne : G.head e ≠ r := hh ▸ v.2
        rw [dif_pos hne]
        have hsv : (⟨G.head e, hne⟩ : {v : Fin n // v ≠ r}) = v := Subtype.ext hh
        rw [hsv]
      · rw [if_neg hh, if_neg hh]
    · intro e _ he
      by_cases hh : G.head e = v.val
      · rw [if_pos hh, hPe]
        apply Finset.sum_eq_zero; intro u _; rw [if_neg (fun h => he h.1)]
      · rw [if_neg hh]

  have hcard : Fintype.card {v : Fin n // v ≠ r} = Fintype.card {f // f ∈ T} := by
    obtain ⟨A, hv, hr, ha⟩ := hT
    rw [Fintype.card_coe]
    have : T.card = (Finset.univ.erase r).card := by
      apply Finset.card_bij (fun a _ => G.head a)
      · intro a h
        rw [Finset.mem_erase]
        exact ⟨by rw [← hr]; exact A.root_inDeg a (ha ▸ h), Finset.mem_univ _⟩
      · intro a h b h' hab
        obtain ⟨c, _, hcu⟩ := A.inDeg_one (G.head a) (by rw [hv]; exact Finset.mem_univ _)
          (by rw [hr]; intro h0; exact A.root_inDeg a (ha ▸ h) (h0.trans hr.symm))
        exact (hcu a ⟨ha ▸ h, rfl⟩).trans (hcu b ⟨ha ▸ h', hab.symm⟩).symm
      · intro v hvm
        have hvr : v ≠ r := Finset.ne_of_mem_erase hvm
        obtain ⟨a, ⟨haA, hav⟩, _⟩ := A.inDeg_one v (by rw [hv]; exact Finset.mem_univ _) (by rw [hr]; exact hvr)
        exact ⟨a, ha ▸ haA, hav⟩
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let ψ : {v : Fin n // v ≠ r} ≃ {f // f ∈ T} := Fintype.equivOfCardEq hcard
  let c : {v : Fin n // v ≠ r} → Fin m → {f // f ∈ T} → ℝ := fun v e f =>
    if G.head e = v.val then X f e else 0
  have hc0 : ∀ v e f, 0 ≤ c v e f := fun v e f => by
    simp only [c]; split_ifs
    · exact hX0 f e
    · exact le_refl _
  have hrow : ∀ v, ∑ e, ∑ f, c v e f = 1 := by
    intro v
    rw [← hPv v]
    apply Finset.sum_congr rfl; intro e _
    simp only [c]
    split_ifs
    · exact hY e
    · simp
  have hcol : ∀ f, ∑ v, ∑ e, c v e f = 1 := by
    intro f
    rw [← hXs f, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    by_cases hr : G.head e = r
    · rw [hXroot f e hr]
      apply Finset.sum_eq_zero; intro v _
      simp only [c]; rw [if_neg (fun (h : G.head e = v.val) => v.2 (h ▸ hr))]
    · rw [Finset.sum_eq_single ⟨G.head e, hr⟩]
      · simp [c]
      · intro b _ hb
        simp only [c]
        rw [if_neg (fun h => hb (Subtype.ext h.symm))]
      · simp
  obtain ⟨ι, hι, w, χ, τ, hw0, hw1, hpos, hmarg⟩ := core ψ c hc0 hrow hcol
  have hvalid : ∀ i, 0 < w i → ∀ v, G.head (χ i v) = v.val ∧ χ i v ∈ G.arcs ∧
      (τ i v).val ∈ pathEdges G T (χ i v) := by
    intro i hi v
    have h := hpos i hi v
    simp only [c] at h
    split_ifs at h with hh
    · simp only [X] at h
      split_ifs at h with hx
      · exact ⟨hh, hx.1, hx.2⟩
      · exact absurd h (lt_irrefl _)
    · exact absurd h (lt_irrefl _)
  have hinj : ∀ i, 0 < w i → Function.Injective (χ i) := by
    intro i hi v v' h
    apply Subtype.ext
    rw [← (hvalid i hi v).1, ← (hvalid i hi v').1, h]
  refine ⟨ι, hι, w, fun i => Finset.univ.image (χ i), fun i f => χ i ((τ i).symm f), hw0, hw1, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 ha
      exact (hvalid i hi v).2.1
    · intro a ha
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 ha
      rw [(hvalid i hi v).1]; exact v.2
    · intro v hv
      refine ⟨χ i ⟨v, hv⟩, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (hvalid i hi _).1⟩, ?_⟩
      rintro a ⟨ha, hav⟩
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 ha
      have : u = ⟨v, hv⟩ := Subtype.ext ((hvalid i hi u).1.symm.trans hav)
      rw [this]
    · intro f f' h
      have := hinj i hi h
      exact (τ i).symm.injective this
    · intro e he
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 he
      exact ⟨τ i v, by simp⟩
    · intro f
      refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      have := (hvalid i hi ((τ i).symm f)).2.2
      simpa using this
  · intro e
    have hterm : ∀ i, w i * incidence (Finset.univ.image (χ i)) e =
        ∑ v, ∑ f, w i * (if χ i v = e ∧ τ i v = f then 1 else 0) := by
      intro i
      by_cases hi : w i = 0
      · simp [hi]
      have hi' : 0 < w i := lt_of_le_of_ne (hw0 i) (Ne.symm hi)
      have hsplit : ∀ v, ∑ f, w i * (if χ i v = e ∧ τ i v = f then (1 : ℝ) else 0) =
          w i * (if χ i v = e then 1 else 0) := by
        intro v
        rw [Finset.sum_eq_single (τ i v)]
        · by_cases h : χ i v = e <;> simp [h]
        · intro b _ hb; rw [if_neg (fun h => hb h.2.symm), mul_zero]
        · simp
      simp_rw [hsplit]
      rw [← Finset.mul_sum]
      congr 1
      unfold incidence
      by_cases he : e ∈ Finset.univ.image (χ i)
      · rw [if_pos he]
        obtain ⟨v, _, hv⟩ := Finset.mem_image.1 he
        rw [Finset.sum_eq_single v]
        · simp [hv]
        · intro b _ hb; rw [if_neg]; intro h; exact hb (hinj i hi' (h.trans hv.symm))
        · simp
      · rw [if_neg he]; symm
        apply Finset.sum_eq_zero; intro v _
        rw [if_neg]; intro h; exact he (Finset.mem_image.2 ⟨v, Finset.mem_univ _, h⟩)
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (γ := ι) (s := Finset.univ) (t := Finset.univ)]
    simp_rw [hmarg]
    rw [← hY e]
    symm
    by_cases hr : G.head e = r
    · rw [show ∑ f, X f e = 0 from Finset.sum_eq_zero (fun f _ => hXroot f e hr)]
      apply Finset.sum_eq_zero; intro v _
      apply Finset.sum_eq_zero; intro f _
      simp only [c]; rw [if_neg (fun (h : G.head e = v.val) => v.2 (h ▸ hr))]
    · rw [Finset.sum_eq_single ⟨G.head e, hr⟩]
      · simp [c]
      · intro b _ hb
        apply Finset.sum_eq_zero; intro f _
        simp only [c]; rw [if_neg (fun h => hb (Subtype.ext h.symm))]
      · simp

end MIX

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (q : Fin m → ℝ) (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (R : ι → Finset (Fin m)) (σ : ι → {f // f ∈ T} → Fin m),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, 0 < w i → R i ⊆ G.arcs ∧ (∀ a ∈ R i, G.head a ≠ r) ∧
        (∀ v, v ≠ r → ∃! a, a ∈ R i ∧ G.head a = v) ∧ Function.Injective (σ i) ∧
        (∀ e ∈ R i, ∃ f, σ i f = e) ∧ (∀ f, σ i f ∈ R i ∧ f.1 ∈ pathEdges G T (σ i f))) ∧
      ∀ e, warmProjection G r T g e = ∑ i, w i * incidence (R i) e :=
  MIX.main G r T hT q g hg
