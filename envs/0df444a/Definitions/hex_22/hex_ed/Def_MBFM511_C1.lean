-- Prove2me | Definitions.hex_22.hex_ed.Def_MBFM511_C1
-- name    : MBFM511_C1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T05:10:43.071285+00:00
-- url     : https://prove2.me/theorems/22ed819e-2315-5316-9a2d-f94f22b11f62
-- title:
--   Theorem 5.11 program library (C1)
-- statement:
--   Library chunk of the verified oracle-RAM implementation of the Theorem 5.11 mechanism (Multidimensional Budget-Feasible Mechanism Design, Sections 5 and 8). It contains the modified XOS-Gen mechanism with an approximate $V_1$ (universal budget feasibility and the value bound), the $(2+\varepsilon)$-approximation of $V^*(A)$ for superadditive costs and monotone XOS valuations (enumeration of small sets plus a constrained-demand sweep), the high-level program realizing the mixture, and the correctness, work bounds and output law of each program stage. It builds on the Theorem 4.7 library `MBFM47_C7` and is consumed by the proof of `MultidimBFM.theorem_5_11_v3_poly`.
--
--   **Formalization Note** This file is a proof library (definitions together with supporting lemmas), split into chunks only to stay within the compile limit.
-- source:
--   Neogi–Pashkovich–Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 5.11 and Section 8.1 (polynomial-time implementation)

import Definitions.hex_55.hex_db.Def_MBFM47_C7
import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs
import Theorems.hex_3c.hex_e7.Thm_MultidimBFM_claim_4_1
import Theorems.hex_55.hex_a7.Thm_MultidimBFM_lemma_4_5
import Theorems.hex_dd.hex_1b.Thm_MultidimBFM_lemma_4_6


open Finset

namespace T511Aux
open MultidimBFM

theorem le_fmax {α : Type*} {F : Finset α} {f : α → ℝ} {a : α} (ha : a ∈ F) : f a ≤ fmax F f := by
  unfold fmax
  rw [dif_pos ⟨a, ha⟩]
  exact Finset.le_sup' f ha

theorem fmax_le {α : Type*} {F : Finset α} {f : α → ℝ} {b : ℝ} (hF : F.Nonempty)
    (h : ∀ a ∈ F, f a ≤ b) : fmax F f ≤ b := by
  unfold fmax
  rw [dif_pos hF]
  exact Finset.sup'_le hF f h

theorem fmax_le' {α : Type*} {F : Finset α} {f : α → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ a ∈ F, f a ≤ b) : fmax F f ≤ b := by
  by_cases hF : F.Nonempty
  · exact fmax_le hF h
  · unfold fmax; rw [dif_neg hF]; exact hb

theorem exists_fmax {α : Type*} {F : Finset α} {f : α → ℝ} (hF : F.Nonempty) :
    ∃ a ∈ F, f a = fmax F f := by
  unfold fmax
  rw [dif_pos hF]
  obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup' hF f
  exact ⟨a, ha, h.symm⟩

theorem fmin_le {α : Type*} {F : Finset α} {f : α → ℝ} {a : α} (ha : a ∈ F) : fmin F f ≤ f a := by
  unfold fmin
  rw [dif_pos ⟨a, ha⟩]
  exact Finset.inf'_le f ha

theorem le_fmin {α : Type*} {F : Finset α} {f : α → ℝ} {b : ℝ} (hF : F.Nonempty)
    (h : ∀ a ∈ F, b ≤ f a) : b ≤ fmin F f := by
  unfold fmin
  rw [dif_pos hF]
  exact Finset.le_inf' hF f h

section costs
variable {n k : ℕ} (owner : Fin n → Fin k)

theorem costfn_nonneg {i : Fin k} {c : CostFn n} (hc : IsCostFn owner i c) (S : Finset (Fin n)) :
    0 ≤ c S := by
  have := hc.2.2 ∅ S (Finset.empty_subset S)
  rw [hc.2.1] at this
  exact this

theorem totalCost_nonneg {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) (S : Finset (Fin n)) :
    0 ≤ totalCost owner c S :=
  Finset.sum_nonneg (fun i _ => costfn_nonneg owner (hc i) _)

theorem totalCost_mono {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) {S T : Finset (Fin n)}
    (h : S ⊆ T) : totalCost owner c S ≤ totalCost owner c T :=
  Finset.sum_le_sum (fun i _ => (hc i).2.2 _ _ (Finset.inter_subset_inter_right h))

theorem G_disj {i j : Fin k} (h : i ≠ j) : Disjoint (G owner i) (G owner j) := by
  rw [Finset.disjoint_left]
  intro e hi hj
  simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  exact h (hi.symm.trans hj)

theorem inter_G_of_subset {i j : Fin k} (hij : j ≠ i) {S : Finset (Fin n)} (hS : S ⊆ G owner i) :
    S ∩ G owner j = ∅ := by
  rw [← Finset.disjoint_iff_inter_eq_empty]
  exact Finset.disjoint_of_subset_left hS (G_disj owner (Ne.symm hij))

theorem totalCost_of_subset_G {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) {i : Fin k}
    {S : Finset (Fin n)} (hS : S ⊆ G owner i) : totalCost owner c S = c i S := by
  unfold totalCost
  rw [Finset.sum_eq_single i]
  · rw [Finset.inter_eq_left.mpr hS]
  · intro j _ hj
    rw [inter_G_of_subset owner hj hS, (hc j).2.1]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem totalCost_sdiff_G {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) (i : Fin k)
    (S : Finset (Fin n)) :
    totalCost owner c S = totalCost owner c (S \ G owner i) + c i (S ∩ G owner i) := by
  unfold totalCost
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : (S \ G owner i) ∩ G owner i = ∅ := by
    ext e; simp
  rw [h1, (hc i).2.1, zero_add, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  congr 1
  ext e
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    intro h3
    exact Finset.disjoint_left.mp (G_disj owner hji) h2 h3
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

theorem totalCost_update_of_disj {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) {i : Fin k}
    {ci' : CostFn n} (hci' : IsCostFn owner i ci') {T : Finset (Fin n)} (hT : T ∩ G owner i = ∅) :
    totalCost owner (Function.update c i ci') T = totalCost owner c T := by
  unfold totalCost
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    rw [hT, hci'.2.1, (hc j).2.1]
  · simp only [Function.update_of_ne hj]

end costs

theorem xos_subadditive {n : ℕ} {v : Finset (Fin n) → ℝ} (hxos : CompDesignBFM.IsXOS v)
    (hmono : IsMonotone v) : IsSubadditive v := by
  intro S T
  obtain ⟨I, hI⟩ := hxos
  obtain ⟨a, ha, hav⟩ := (hI (S ∪ T)).1
  have h1 : ∑ i ∈ S, a i ≤ v S := (hI S).2 ⟨a, ha, rfl⟩
  have h2 : ∑ i ∈ T \ S, a i ≤ v (T \ S) := (hI (T \ S)).2 ⟨a, ha, rfl⟩
  have h3 : v (T \ S) ≤ v T := hmono _ _ Finset.sdiff_subset
  have h4 : ∑ i ∈ S ∪ T, a i = ∑ i ∈ S, a i + ∑ i ∈ T \ S, a i := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  simp only at hav
  linarith

section step3
variable {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
  (sel : Split k → Profile n k → Finset (Fin n)) (ω : Split k)

noncomputable def Wm (c : Profile n k) (i : Fin k) : ℝ :=
  fmax (((U2 owner ω) \ G owner i).powerset.filter
      (fun T => v T ≤ 1 / 2 * xosGenV1 owner v B c ω))
    (fun T => v T - 1 / 2 * xosGenV1 owner v B c ω / B * totalCost owner c T)

noncomputable def pay3 (c : Profile n k) (i : Fin k) : ℝ :=
  if 0 < xosGenV1 owner v B c ω then
    c i (sel ω c ∩ G owner i) +
      (v (sel ω c) - 1 / 2 * xosGenV1 owner v B c ω / B * totalCost owner c (sel ω c)
        - Wm owner v B ω c i) / (1 / 2 * xosGenV1 owner v B c ω / B)
  else 0

noncomputable def mech3 : DetMech n k :=
  ⟨fun c => if 0 < xosGenV1 owner v B c ω then sel ω c else ∅, pay3 owner v B sel ω⟩

theorem U2_inter_G_of_false {i : Fin k} (hi : ω i = false) : U2 owner ω ∩ G owner i = ∅ := by
  ext e
  simp only [U2, G, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_and]
  intro h1 h2
  rw [h2, hi] at h1
  exact Bool.false_ne_true h1

theorem U1_inter_G_of_true {i : Fin k} (hi : ω i = true) : U1 owner ω ∩ G owner i = ∅ := by
  ext e
  simp only [U1, G, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_and]
  intro h1 h2
  rw [h2, hi] at h1
  exact absurd h1 (by decide)

theorem V1_update {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) {i : Fin k}
    (hi : ω i = true) {ci' : CostFn n} (hci' : IsCostFn owner i ci') :
    xosGenV1 owner v B (Function.update c i ci') ω = xosGenV1 owner v B c ω := by
  unfold xosGenV1 vStar
  congr 1
  apply Finset.filter_congr
  intro S hS
  rw [Finset.mem_powerset] at hS
  have hdisj : S ∩ G owner i = ∅ := by
    apply Finset.subset_empty.mp
    calc S ∩ G owner i ⊆ U1 owner ω ∩ G owner i := Finset.inter_subset_inter_right hS
      _ = ∅ := U1_inter_G_of_true owner ω hi
  rw [totalCost_update_of_disj owner hc hci' hdisj]

theorem Wm_update {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) {i : Fin k}
    (hi : ω i = true) {ci' : CostFn n} (hci' : IsCostFn owner i ci') :
    Wm owner v B ω (Function.update c i ci') i = Wm owner v B ω c i := by
  unfold Wm
  rw [V1_update owner v B ω hc hi hci']
  unfold fmax
  have hF : ∀ T ∈ (((U2 owner ω) \ G owner i).powerset.filter
      (fun T => v T ≤ 1 / 2 * xosGenV1 owner v B c ω)),
      totalCost owner (Function.update c i ci') T = totalCost owner c T := by
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    apply totalCost_update_of_disj owner hc hci'
    ext e
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro he hg
    exact (Finset.mem_sdiff.mp (hT.1 he)).2 hg
  split_ifs with h
  · apply Finset.sup'_congr h rfl
    intro T hT
    rw [hF T hT]
  · rfl

variable {C : Fin k → Set (CostFn n)}

theorem Wm_le (hv : IsValuation v) {c : Profile n k} (hsel : IsXOSGenSel owner C v B (1 / 2) sel) (hcC : InClass C c)
    (hV : 0 < xosGenV1 owner v B c ω) (hB : 0 < B) (i : Fin k) :
    Wm owner v B ω c i ≤ v (sel ω c) - 1 / 2 * xosGenV1 owner v B c ω / B *
      totalCost owner c (sel ω c) := by
  have hs := hsel ω c hcC hV
  unfold Wm
  apply fmax_le
  · refine ⟨∅, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
    rw [hv.1]; positivity
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    exact hs.2.2 T (hT.1.trans Finset.sdiff_subset) hT.2

theorem sel_sub_U2 {c : Profile n k} (hsel : IsXOSGenSel owner C v B (1 / 2) sel)
    (hcC : InClass C c) (hV : 0 < xosGenV1 owner v B c ω) : sel ω c ⊆ U2 owner ω :=
  (hsel ω c hcC hV).1

theorem pay3_eq {d : Profile n k} (hd : ∀ i, IsCostFn owner i (d i))
    (hV : 0 < xosGenV1 owner v B d ω) (hB : 0 < B) (i : Fin k) (ci : CostFn n) :
    pay3 owner v B sel ω d i - ci (sel ω d ∩ G owner i) =
      (v (sel ω d) - 1 / 2 * xosGenV1 owner v B d ω / B * totalCost owner d (sel ω d \ G owner i)
        - 1 / 2 * xosGenV1 owner v B d ω / B * ci (sel ω d ∩ G owner i)
        - Wm owner v B ω d i) / (1 / 2 * xosGenV1 owner v B d ω / B) := by
  have hκ : 0 < 1 / 2 * xosGenV1 owner v B d ω / B := by positivity
  unfold pay3
  rw [if_pos hV, totalCost_sdiff_G owner hd i (sel ω d)]
  field_simp
  ring

theorem pay3_npt {d : Profile n k} (hv : IsValuation v) (hmono : IsMonotone v)
    (hd : ∀ i, IsCostFn owner i (d i)) (hsel : IsXOSGenSel owner C v B (1 / 2) sel)
    (hdC : InClass C d) (hB : 0 < B) (i : Fin k)
    (h : (mech3 owner v B sel ω).alloc d ∩ G owner i = ∅) : pay3 owner v B sel ω d i = 0 := by
  unfold pay3
  split_ifs with hV
  · simp only [mech3, if_pos hV] at h
    rw [h, (hd i).2.1, zero_add]
    have hle := Wm_le owner v B sel ω hv hsel hdC hV hB i
    have hge : v (sel ω d) - 1 / 2 * xosGenV1 owner v B d ω / B * totalCost owner d (sel ω d)
        ≤ Wm owner v B ω d i := by
      unfold Wm
      apply le_fmax (f := fun T => v T - 1 / 2 * xosGenV1 owner v B d ω / B * totalCost owner d T)
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, (hsel ω d hdC hV).2.1⟩
      intro e he
      rw [Finset.mem_sdiff]
      refine ⟨sel_sub_U2 owner v B sel ω hsel hdC hV he, fun hg => ?_⟩
      have : e ∈ sel ω d ∩ G owner i := Finset.mem_inter.mpr ⟨he, hg⟩
      rw [h] at this
      exact Finset.notMem_empty e this
    rw [show v (sel ω d) - 1 / 2 * xosGenV1 owner v B d ω / B * totalCost owner d (sel ω d)
        - Wm owner v B ω d i = 0 by linarith]
    simp
  · rfl

theorem mech3_isBF (hC : IsCostClass owner C) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (hmono : IsMonotone v) (hB : 0 < B) (hsel : IsXOSGenSel owner C v B (1 / 2) sel) :
    (mech3 owner v B sel ω).IsBF owner C B := by
  have hcost : ∀ d, InClass C d → ∀ i, IsCostFn owner i (d i) := fun d hd i => hC i _ (hd i)

  have hnpt : (mech3 owner v B sel ω).IsNPT owner C := by
    intro d hdC i h
    exact pay3_npt owner v B sel ω hv hmono (hcost d hdC) hsel hdC hB i h
  have hutil0 : ∀ d, InClass C d → ∀ i, (mech3 owner v B sel ω).alloc d ∩ G owner i = ∅ →
      (mech3 owner v B sel ω).utility owner i (d i) d = 0 := by
    intro d hdC i h
    unfold DetMech.utility
    rw [h, (hcost d hdC i).2.1, hnpt d hdC i h]
    simp

  have hir : (mech3 owner v B sel ω).IsIR owner C := by
    intro d hdC i
    by_cases hV : 0 < xosGenV1 owner v B d ω
    · unfold DetMech.utility
      simp only [mech3, if_pos hV]
      have hκ : 0 < 1 / 2 * xosGenV1 owner v B d ω / B := by positivity
      unfold pay3
      rw [if_pos hV]
      have hle := Wm_le owner v B sel ω hv hsel hdC hV hB i
      have : 0 ≤ (v (sel ω d) - 1 / 2 * xosGenV1 owner v B d ω / B * totalCost owner d (sel ω d)
          - Wm owner v B ω d i) / (1 / 2 * xosGenV1 owner v B d ω / B) :=
        div_nonneg (by linarith) hκ.le
      linarith
    · have h : (mech3 owner v B sel ω).alloc d ∩ G owner i = ∅ := by
        simp [mech3, if_neg hV]
      rw [hutil0 d hdC i h]
  refine ⟨?_, hir, hnpt, ?_⟩
  ·
    intro c hcC i ci' hci'
    have hcC' : InClass C (Function.update c i ci') := by
      intro j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact hci'
      · simp only [Function.update_of_ne hj]; exact hcC j
    have hci'f : IsCostFn owner i ci' := hC i _ hci'
    cases hωi : ω i with
    | false =>
      have h1 : ∀ d, InClass C d → (mech3 owner v B sel ω).alloc d ∩ G owner i = ∅ := by
        intro d hdC
        simp only [mech3]
        split_ifs with hV
        · apply Finset.subset_empty.mp
          calc sel ω d ∩ G owner i ⊆ U2 owner ω ∩ G owner i :=
                Finset.inter_subset_inter_right (sel_sub_U2 owner v B sel ω hsel hdC hV)
            _ = ∅ := U2_inter_G_of_false owner ω hωi
        · simp
      have hu1 : (mech3 owner v B sel ω).utility owner i (c i) (Function.update c i ci') = 0 := by
        unfold DetMech.utility
        rw [h1 _ hcC', (hcost c hcC i).2.1, hnpt _ hcC' i (h1 _ hcC')]
        simp
      rw [hu1, hutil0 c hcC i (h1 c hcC)]
    | true =>
      have hVeq := V1_update owner v B ω (hcost c hcC) hωi hci'f
      by_cases hV : 0 < xosGenV1 owner v B c ω
      · have hV' : 0 < xosGenV1 owner v B (Function.update c i ci') ω := by rw [hVeq]; exact hV
        have hκ : 0 < 1 / 2 * xosGenV1 owner v B c ω / B := by positivity
        unfold DetMech.utility
        simp only [mech3, if_pos hV, if_pos hV']
        rw [pay3_eq owner v B sel ω (hcost _ hcC') hV' hB i (c i),
          pay3_eq owner v B sel ω (hcost _ hcC) hV hB i (c i), hVeq,
          Wm_update owner v B ω (hcost c hcC) hωi hci'f]
        apply div_le_div_of_nonneg_right _ hκ.le

        set S' := sel ω (Function.update c i ci')
        have hS'adm := hsel ω (Function.update c i ci') hcC' hV'
        rw [hVeq] at hS'adm
        have hopt := (hsel ω c hcC hV).2.2 S' hS'adm.1 hS'adm.2.1
        have e1 : totalCost owner (Function.update c i ci') (S' \ G owner i) =
            totalCost owner c (S' \ G owner i) := by
          apply totalCost_update_of_disj owner (hcost c hcC) hci'f
          ext e; simp
        rw [e1]
        rw [totalCost_sdiff_G owner (hcost c hcC) i S',
          totalCost_sdiff_G owner (hcost c hcC) i (sel ω c)] at hopt
        nlinarith [hopt]
      · have hV' : ¬ 0 < xosGenV1 owner v B (Function.update c i ci') ω := by rw [hVeq]; exact hV
        have h1 : (mech3 owner v B sel ω).alloc c ∩ G owner i = ∅ := by simp [mech3, if_neg hV]
        have h2 : (mech3 owner v B sel ω).alloc (Function.update c i ci') ∩ G owner i = ∅ := by
          simp [mech3, if_neg hV']
        have hu1 : (mech3 owner v B sel ω).utility owner i (c i) (Function.update c i ci') = 0 := by
          unfold DetMech.utility
          rw [h2, (hcost c hcC i).2.1, hnpt _ hcC' i h2]
          simp
        rw [hu1, hutil0 c hcC i h1]
  ·
    intro c hcC
    show ∑ i, pay3 owner v B sel ω c i ≤ B
    by_cases hV : 0 < xosGenV1 owner v B c ω
    · have hκ : 0 < 1 / 2 * xosGenV1 owner v B c ω / B := by positivity
      set κ := 1 / 2 * xosGenV1 owner v B c ω / B with hκdef
      set S := sel ω c
      have hSadm := hsel ω c hcC hV
      have hb : ∀ i, pay3 owner v B sel ω c i ≤ (v S - v (S \ G owner i)) / κ := by
        intro i
        unfold pay3
        rw [if_pos hV]
        have hge : v (S \ G owner i) - κ * totalCost owner c (S \ G owner i) ≤ Wm owner v B ω c i := by
          unfold Wm
          apply le_fmax (f := fun T => v T - 1 / 2 * xosGenV1 owner v B c ω / B * totalCost owner c T)
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.sdiff_subset_sdiff hSadm.1 le_rfl,
            (hmono _ _ Finset.sdiff_subset).trans hSadm.2.1⟩
        rw [totalCost_sdiff_G owner (hcost c hcC) i S]
        have : c i (S ∩ G owner i) + (v S - κ * (totalCost owner c (S \ G owner i) + c i (S ∩ G owner i))
            - Wm owner v B ω c i) / κ
            = (v S - κ * totalCost owner c (S \ G owner i) - Wm owner v B ω c i) / κ := by
          field_simp; ring
        rw [this]
        apply div_le_div_of_nonneg_right _ hκ.le
        linarith
      calc ∑ i, pay3 owner v B sel ω c i ≤ ∑ i, (v S - v (S \ G owner i)) / κ :=
            Finset.sum_le_sum (fun i _ => hb i)
        _ = (∑ i, (v S - v (S \ G owner i))) / κ := by rw [Finset.sum_div]
        _ ≤ v S / κ := by
            apply div_le_div_of_nonneg_right _ hκ.le
            exact MultidimBFM.claim_4_1 v hv hxos S owner
        _ ≤ (1 / 2 * xosGenV1 owner v B c ω) / κ :=
            div_le_div_of_nonneg_right hSadm.2.1 hκ.le
        _ = B := by rw [hκdef]; field_simp
    · simp only [pay3, if_neg hV, Finset.sum_const_zero]
      exact hB.le

end step3

theorem card_filter_comp_invol {α : Type*} [Fintype α] (σ : α → α) (hσ : ∀ x, σ (σ x) = x)
    (P : α → Prop) [DecidablePred P] :
    (univ.filter (fun x => P (σ x))).card = (univ.filter P).card := by
  apply Finset.card_bij' (fun x _ => σ x) (fun x _ => σ x)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [hσ]; exact ha
  · intro a _; exact hσ a
  · intro a _; exact hσ a

theorem card_half_of_invol {α : Type*} [Fintype α] [DecidableEq α] (σ : α → α) (hσ : ∀ x, σ (σ x) = x)
    (P : α → Prop) [DecidablePred P] (h : ∀ x, P x ∨ P (σ x)) :
    Fintype.card α ≤ 2 * (univ.filter P).card := by
  have h1 : (univ : Finset α) ⊆ univ.filter P ∪ univ.filter (fun x => P (σ x)) := by
    intro x _
    rcases h x with hx | hx
    · exact Finset.mem_union_left _ (by simp [hx])
    · exact Finset.mem_union_right _ (by simp [hx])
  calc Fintype.card α = (univ : Finset α).card := rfl
    _ ≤ (univ.filter P ∪ univ.filter (fun x => P (σ x))).card := Finset.card_le_card h1
    _ ≤ (univ.filter P).card + (univ.filter (fun x => P (σ x))).card := Finset.card_union_le _ _
    _ = 2 * (univ.filter P).card := by rw [card_filter_comp_invol σ hσ P]; ring

theorem card_split (k : ℕ) : Fintype.card (Split k) = 2 ^ k := by
  simp [Split]

section l42
variable {n k : ℕ} (owner : Fin n → Fin k)

def pref (S : Finset (Fin n)) (j : ℕ) : Finset (Fin n) := S.filter (fun e => (owner e : ℕ) < j)

theorem lemma42a_mono (hk : 0 < k) (g : Finset (Fin n) → ℝ)
    (hg0 : g ∅ = 0) (hgnn : ∀ S, 0 ≤ g S) (hsub : IsSubadditive g) (hmono : IsMonotone g)
    (S : Finset (Fin n)) :
    2 ^ k ≤ 2 * (univ.filter (fun ω : Split k => vMinusOne owner g S / 4 ≤ g (S ∩ U2 owner ω) ∧
        vMinusOne owner g S / 4 ≤ g (S ∩ U1 owner ω))).card := by
  classical
  set m := vMinusOne owner g S with hm
  by_cases hm0 : m ≤ 0
  · have : (univ.filter (fun ω : Split k => m / 4 ≤ g (S ∩ U2 owner ω) ∧
        m / 4 ≤ g (S ∩ U1 owner ω))) = univ := by
      apply Finset.filter_true_of_mem
      intro ω _
      exact ⟨by linarith [hgnn (S ∩ U2 owner ω)], by linarith [hgnn (S ∩ U1 owner ω)]⟩
    rw [this, Finset.card_univ, card_split]
    omega
  push Not at hm0

  have hQk : m / 2 ≤ g (pref owner S k) := by
    have hpk : pref owner S k = S := by
      unfold pref; apply Finset.filter_true_of_mem; intro e _; exact (owner e).2
    rw [hpk]
    have h1 : m ≤ g (S \ G owner ⟨0, hk⟩) := by
      rw [hm]; unfold vMinusOne
      exact fmin_le (f := fun i => g (S \ G owner i)) (Finset.mem_univ _)
    have h2 := hmono _ _ (Finset.sdiff_subset (s := S) (t := G owner ⟨0, hk⟩))
    linarith
  have hex : ∃ j, m / 2 ≤ g (pref owner S j) := ⟨k, hQk⟩
  set j := Nat.find hex with hj
  have hjQ : m / 2 ≤ g (pref owner S j) := Nat.find_spec hex
  have hjk : j ≤ k := Nat.find_min' hex hQk
  have hj0 : j ≠ 0 := by
    intro h0
    have : pref owner S 0 = ∅ := by
      unfold pref; apply Finset.filter_false_of_mem; intro e _; omega
    rw [h0, this, hg0] at hjQ
    linarith
  have hjm : g (pref owner S (j - 1)) < m / 2 := by
    have := Nat.find_min hex (show j - 1 < j by omega)
    push Not at this; exact this
  set ℓ : Fin k := ⟨j - 1, by omega⟩
  set A1 := pref owner S j
  set A2 := S \ pref owner S j
  have hA2 : m / 2 < g A2 := by
    have h1 : m ≤ g (S \ G owner ℓ) := by
      rw [hm]; unfold vMinusOne
      exact fmin_le (f := fun i => g (S \ G owner i)) (Finset.mem_univ _)
    have h2 : S \ G owner ℓ ⊆ pref owner S (j - 1) ∪ A2 := by
      intro e he
      simp only [Finset.mem_sdiff, G, Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [A2, pref, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
      by_cases hlt : (owner e : ℕ) < j - 1
      · left; exact ⟨he.1, hlt⟩
      · right
        refine ⟨he.1, fun h => he.2 ?_⟩
        apply Fin.ext
        simp only [ℓ]
        omega
    have h3 := hmono _ _ h2
    have h4 := hsub (pref owner S (j - 1)) A2
    linarith

  set φ : Split k → Split k := fun ω i => if (i : ℕ) < j then !ω i else ω i
  have hφ : ∀ ω, φ (φ ω) = ω := by
    intro ω; funext i; simp only [φ]; split_ifs <;> simp
  have hA1sub : A1 ⊆ S := Finset.filter_subset _ _
  have hA2sub : A2 ⊆ S := Finset.sdiff_subset
  have eA1 : ∀ ω, A1 ∩ U2 owner (φ ω) = A1 ∩ U1 owner ω := by
    intro ω; ext e
    simp only [A1, pref, U1, U2, φ, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [if_pos h2] at h3; exact ⟨⟨h1, h2⟩, by simpa using h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [if_pos h2]; exact ⟨⟨h1, h2⟩, by simpa using h3⟩
  have eA1' : ∀ ω, A1 ∩ U1 owner (φ ω) = A1 ∩ U2 owner ω := by
    intro ω
    have := eA1 (φ ω)
    rw [hφ] at this
    exact this.symm
  have eA2 : ∀ ω, A2 ∩ U2 owner (φ ω) = A2 ∩ U2 owner ω := by
    intro ω; ext e
    simp only [A2, pref, U2, φ, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, not_and, not_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [if_neg (by have := h2 h1; omega)] at h3; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [if_neg (by have := h2 h1; omega)]; exact ⟨⟨h1, h2⟩, h3⟩
  have eA2' : ∀ ω, A2 ∩ U1 owner (φ ω) = A2 ∩ U1 owner ω := by
    intro ω; ext e
    simp only [A2, pref, U1, φ, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, not_and, not_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [if_neg (by have := h2 h1; omega)] at h3; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [if_neg (by have := h2 h1; omega)]; exact ⟨⟨h1, h2⟩, h3⟩
  have split_le : ∀ (A : Finset (Fin n)) (ω : Split k),
      g A ≤ g (A ∩ U1 owner ω) + g (A ∩ U2 owner ω) := by
    intro A ω
    have : A = (A ∩ U1 owner ω) ∪ (A ∩ U2 owner ω) := by
      ext e
      simp only [U1, U2, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and]
      cases ω (owner e) <;> simp
    conv_lhs => rw [this]
    exact hsub _ _
  have mono_inter : ∀ (A : Finset (Fin n)) (U : Finset (Fin n)), A ⊆ S → g (A ∩ U) ≤ g (S ∩ U) :=
    fun A U hA => hmono _ _ (Finset.inter_subset_inter_right hA)
  have key : ∀ ω : Split k, (m / 4 ≤ g (S ∩ U2 owner ω) ∧ m / 4 ≤ g (S ∩ U1 owner ω)) ∨
      (m / 4 ≤ g (S ∩ U2 owner (φ ω)) ∧ m / 4 ≤ g (S ∩ U1 owner (φ ω))) := by
    intro ω
    have s1 := split_le A1 ω
    have s2 := split_le A2 ω
    have u1 := mono_inter A1 (U1 owner ω) hA1sub
    have u2 := mono_inter A1 (U2 owner ω) hA1sub
    have u3 := mono_inter A2 (U1 owner ω) hA2sub
    have u4 := mono_inter A2 (U2 owner ω) hA2sub
    have v1 := mono_inter A1 (U1 owner (φ ω)) hA1sub
    have v2 := mono_inter A1 (U2 owner (φ ω)) hA1sub
    have v3 := mono_inter A2 (U1 owner (φ ω)) hA2sub
    have v4 := mono_inter A2 (U2 owner (φ ω)) hA2sub
    rw [eA1 ω] at v2
    rw [eA1' ω] at v1
    rw [eA2 ω] at v4
    rw [eA2' ω] at v3
    by_cases b1 : m / 4 ≤ g (A1 ∩ U2 owner ω)
    · by_cases b2 : m / 4 ≤ g (A2 ∩ U1 owner ω)
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    · by_cases b2 : m / 4 ≤ g (A2 ∩ U1 owner ω)
      · right; constructor <;> linarith
      · left; constructor <;> linarith
  have := card_half_of_invol φ hφ
    (fun ω : Split k => m / 4 ≤ g (S ∩ U2 owner ω) ∧ m / 4 ≤ g (S ∩ U1 owner ω)) key
  rw [card_split] at this
  exact this

end l42

theorem card_le_two_mul_of_invol {α : Type*} [Fintype α] [DecidableEq α] (σ : α → α)
    (hσ : ∀ x, σ (σ x) = x) (Q P : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, Q x → P x ∨ P (σ x)) :
    (univ.filter Q).card ≤ 2 * (univ.filter P).card := by
  have h1 : univ.filter Q ⊆ univ.filter P ∪ univ.filter (fun x => P (σ x)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases h x hx with hx | hx
    · exact Finset.mem_union_left _ (by simp [hx])
    · exact Finset.mem_union_right _ (by simp [hx])
  calc (univ.filter Q).card
      ≤ (univ.filter P ∪ univ.filter (fun x => P (σ x))).card := Finset.card_le_card h1
    _ ≤ (univ.filter P).card + (univ.filter (fun x => P (σ x))).card := Finset.card_union_le _ _
    _ = 2 * (univ.filter P).card := by rw [card_filter_comp_invol σ hσ P]; ring

section value
variable {n k : ℕ} (owner : Fin n → Fin k)

theorem inter_U2_flip {A : Finset (Fin n)} {i : Fin k} (hA : A ∩ G owner i = ∅) (ω : Split k)
    (b : Bool) : A ∩ U2 owner (Function.update ω i b) = A ∩ U2 owner ω := by
  ext e
  simp only [U2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    have hne : owner e ≠ i := by
      intro h; have : e ∈ A ∩ G owner i := by simp [G, h1, h]
      rw [hA] at this; exact Finset.notMem_empty e this
    rw [Function.update_of_ne hne] at h2; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hne : owner e ≠ i := by
      intro h; have : e ∈ A ∩ G owner i := by simp [G, h1, h]
      rw [hA] at this; exact Finset.notMem_empty e this
    rw [Function.update_of_ne hne]; exact ⟨h1, h2⟩

theorem inter_U1_flip {A : Finset (Fin n)} {i : Fin k} (hA : A ∩ G owner i = ∅) (ω : Split k)
    (b : Bool) : A ∩ U1 owner (Function.update ω i b) = A ∩ U1 owner ω := by
  ext e
  simp only [U1, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    have hne : owner e ≠ i := by
      intro h; have : e ∈ A ∩ G owner i := by simp [G, h1, h]
      rw [hA] at this; exact Finset.notMem_empty e this
    rw [Function.update_of_ne hne] at h2; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hne : owner e ≠ i := by
      intro h; have : e ∈ A ∩ G owner i := by simp [G, h1, h]
      rw [hA] at this; exact Finset.notMem_empty e this
    rw [Function.update_of_ne hne]; exact ⟨h1, h2⟩

theorem U2_sdiff_flip (i : Fin k) (ω : Split k) (b : Bool) :
    U2 owner (Function.update ω i b) \ G owner i = U2 owner ω \ G owner i := by
  ext e
  simp only [U2, G, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; rw [Function.update_of_ne h2] at h1; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; rw [Function.update_of_ne h2]; exact ⟨h1, h2⟩

theorem U1_sdiff_flip (i : Fin k) (ω : Split k) (b : Bool) :
    U1 owner (Function.update ω i b) \ G owner i = U1 owner ω \ G owner i := by
  ext e
  simp only [U1, G, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; rw [Function.update_of_ne h2] at h1; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; rw [Function.update_of_ne h2]; exact ⟨h1, h2⟩

theorem U1_compl (ω : Split k) : U1 owner (fun i => !ω i) = U2 owner ω := by
  ext e; simp [U1, U2]

theorem U2_compl (ω : Split k) : U2 owner (fun i => !ω i) = U1 owner ω := by
  ext e; simp [U1, U2]

end value

section valuebound
variable {n k : ℕ} (owner : Fin n → Fin k)

theorem good_count (hk : 0 < k) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (hsub : IsSubadditive v) (hmono : IsMonotone v) (B : ℝ) (c : Profile n k) (istar : Fin k)
    (O : Finset (Fin n)) (hO : O ∩ G owner istar = ∅) :
    2 ^ k ≤ 8 * (univ.filter (fun ω : Split k =>
      (vMinusOne owner v O / 4 ≤ v (O ∩ U2 owner ω) ∧ vMinusOne owner v O / 4 ≤ v (O ∩ U1 owner ω)) ∧
      vStar owner v B c (U1 owner ω \ G owner istar) ≤ vStar owner v B c (U2 owner ω \ G owner istar)
      ∧ ω istar = true)).card := by
  classical
  set Γ : Split k → Prop := fun ω =>
    vMinusOne owner v O / 4 ≤ v (O ∩ U2 owner ω) ∧ vMinusOne owner v O / 4 ≤ v (O ∩ U1 owner ω)
  set F : Split k → Prop := fun ω => Γ ω ∧
      vStar owner v B c (U1 owner ω \ G owner istar) ≤ vStar owner v B c (U2 owner ω \ G owner istar)
  have h1 : 2 ^ k ≤ 2 * (univ.filter Γ).card :=
    lemma42a_mono owner hk v hv.1 hv.2 hsub hmono O
  have h2 : (univ.filter Γ).card ≤ 2 * (univ.filter F).card := by
    apply card_le_two_mul_of_invol (fun ω i => !ω i) (by intro ω; funext i; simp)
    intro ω hΓ
    rcases le_total (vStar owner v B c (U1 owner ω \ G owner istar))
        (vStar owner v B c (U2 owner ω \ G owner istar)) with h | h
    · left; exact ⟨hΓ, h⟩
    · right
      refine ⟨?_, ?_⟩
      · show _ ∧ _
        rw [U1_compl, U2_compl]; exact ⟨hΓ.2, hΓ.1⟩
      · show vStar owner v B c (U1 owner (fun i => !ω i) \ G owner istar) ≤
          vStar owner v B c (U2 owner (fun i => !ω i) \ G owner istar)
        rw [U1_compl, U2_compl]; exact h
  have h3 : (univ.filter F).card ≤ 2 * (univ.filter (fun ω => F ω ∧ ω istar = true)).card := by
    apply card_le_two_mul_of_invol (fun ω => Function.update ω istar (!ω istar))
    · intro ω; funext i
      by_cases hi : i = istar
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    · intro ω hF
      by_cases hω : ω istar = true
      · left; exact ⟨hF, hω⟩
      · right
        refine ⟨?_, by simp [hω]⟩
        show (_ ∧ _) ∧ _
        rw [inter_U2_flip owner hO, inter_U1_flip owner hO, U1_sdiff_flip, U2_sdiff_flip]
        exact hF
  have : (univ.filter (fun ω => F ω ∧ ω istar = true)) = (univ.filter (fun ω : Split k =>
      (vMinusOne owner v O / 4 ≤ v (O ∩ U2 owner ω) ∧ vMinusOne owner v O / 4 ≤ v (O ∩ U1 owner ω)) ∧
      vStar owner v B c (U1 owner ω \ G owner istar) ≤ vStar owner v B c (U2 owner ω \ G owner istar)
      ∧ ω istar = true)) := by
    apply Finset.filter_congr; intro ω _; simp only [F, Γ, and_assoc]
  rw [← this]
  omega

end valuebound

section valuebound2
variable {n k : ℕ} (owner : Fin n → Fin k)

theorem value_bound (hk : 0 < k) (C : Fin k → Set (CostFn n)) (hC : IsCostClass owner C)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hsub : IsSubadditive v)
    (hmono : IsMonotone v) (B : ℝ) (hB : 0 < B)
    (sel : Split k → Profile n k → Finset (Fin n)) (hsel : IsXOSGenSel owner C v B (1 / 2) sel)
    (c : Profile n k) (hcC : InClass C c) :
    (2 ^ k / 8 : ℝ) * ((optBench owner v B c - optSecond owner v B c) / 16 - optSecond owner v B c) ≤
      ∑ ω : Split k, v (if 0 < xosGenV1 owner v B c ω then sel ω c else ∅) := by
  classical
  have hcf : ∀ i, IsCostFn owner i (c i) := fun i => hC i _ (hcC i)
  have hcost0 : totalCost owner c ∅ = 0 := by
    unfold totalCost; simp [(hcf _).2.1]

  obtain ⟨istar, -, histar⟩ := Finset.exists_max_image (univ : Finset (Fin k))
    (fun i => optI owner v B c i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  set opt2 := optSecond owner v B c with hopt2
  have hoptI_nn : ∀ i, 0 ≤ optI owner v B c i := by
    intro i; unfold optI
    have := le_fmax (f := v) (F := (G owner i).powerset.filter (fun S => totalCost owner c S ≤ B))
      (a := ∅) (by simp [hcost0, hB.le])
    rw [hv.1] at this; exact this
  have hopt2_nn : 0 ≤ opt2 := by
    rw [hopt2]; unfold optSecond fmax
    split_ifs with h
    · obtain ⟨p, hp⟩ := h
      exact le_trans (le_min (hoptI_nn p.1) (hoptI_nn p.2))
        (Finset.le_sup' (fun p : Fin k × Fin k => min (optI owner v B c p.1) (optI owner v B c p.2)) hp)
    · exact le_rfl
  have hle_opt2 : ∀ i, i ≠ istar → optI owner v B c i ≤ opt2 := by
    intro i hi
    have hmem : (i, istar) ∈ (univ.offDiag : Finset (Fin k × Fin k)) := by simp [hi]
    have := le_fmax (f := fun p : Fin k × Fin k => min (optI owner v B c p.1) (optI owner v B c p.2))
      hmem
    simp only at this
    rw [min_eq_left (histar i (Finset.mem_univ _))] at this
    exact this
  have hval_le : ∀ i, i ≠ istar → ∀ T, T ⊆ G owner i → totalCost owner c T ≤ B → v T ≤ opt2 := by
    intro i hi T hT hTc
    refine le_trans ?_ (hle_opt2 i hi)
    unfold optI
    exact le_fmax (f := v) (by simp [hT, hTc])

  have hvm1 : ∀ T, T ∩ G owner istar = ∅ → totalCost owner c T ≤ B →
      v T - opt2 ≤ vMinusOne owner v T := by
    intro T hT hTc
    unfold vMinusOne
    apply le_fmin ⟨istar, Finset.mem_univ _⟩
    intro i _
    by_cases hi : i = istar
    · subst hi
      have : T \ G owner i = T := by
        rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_iff_inter_eq_empty]
        exact hT
      rw [this]; linarith
    · have h1 : v T ≤ v (T \ G owner i) + v (T ∩ G owner i) := by
        have := hsub (T \ G owner i) (T ∩ G owner i)
        rwa [Finset.sdiff_union_inter] at this
      have h2 := hval_le i hi (T ∩ G owner i) Finset.inter_subset_right
        ((totalCost_mono owner hcf Finset.inter_subset_left).trans hTc)
      linarith

  set OPT := optBench owner v B c with hOPT
  obtain ⟨Ostar, hOstar, hOstarv⟩ := exists_fmax (f := vMinusOne owner v)
    (F := univ.filter (fun S => totalCost owner c S ≤ B)) ⟨∅, by simp [hcost0, hB.le]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hOstar
  set O := Ostar \ G owner istar with hOdef
  have hO : O ∩ G owner istar = ∅ := by ext e; simp [O]
  have hOc : totalCost owner c O ≤ B := (totalCost_mono owner hcf Finset.sdiff_subset).trans hOstar
  have hvO : OPT ≤ v O := by
    rw [hOPT]; unfold optBench; rw [← hOstarv]
    unfold vMinusOne
    exact fmin_le (f := fun i => v (Ostar \ G owner i)) (Finset.mem_univ istar)
  have hvm1O : OPT - opt2 ≤ vMinusOne owner v O := by
    have := hvm1 O hO hOc; linarith

  set E : Split k → Prop := fun ω =>
      (vMinusOne owner v O / 4 ≤ v (O ∩ U2 owner ω) ∧ vMinusOne owner v O / 4 ≤ v (O ∩ U1 owner ω)) ∧
      vStar owner v B c (U1 owner ω \ G owner istar) ≤ vStar owner v B c (U2 owner ω \ G owner istar)
      ∧ ω istar = true
  have hcount : 2 ^ k ≤ 8 * (univ.filter E).card :=
    good_count owner hk v hv hsub hmono B c istar O hO
  set X := (OPT - opt2) / 16 - opt2 with hX

  have hgood : ∀ ω, E ω → X ≤ v ((if 0 < xosGenV1 owner v B c ω then sel ω c else ∅)) := by
    intro ω hE
    obtain ⟨hΓ, hV12, hωi⟩ := hE
    set V1 := xosGenV1 owner v B c ω with hV1def
    have hU1 : U1 owner ω \ G owner istar = U1 owner ω := by
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_iff_inter_eq_empty]
      exact U1_inter_G_of_true owner ω hωi
    have hV1O : v (O ∩ U1 owner ω) ≤ V1 := by
      rw [hV1def]; unfold xosGenV1 vStar
      apply le_fmax (f := v)
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right,
        (totalCost_mono owner hcf Finset.inter_subset_left).trans hOc⟩
    have hV1lb : (OPT - opt2) / 4 ≤ V1 := by linarith [hΓ.2]
    have hstep : V1 / 4 - opt2 ≤ v ((if 0 < xosGenV1 owner v B c ω then sel ω c else ∅)) := by
      split_ifs with hV
      ·
        obtain ⟨T2, hT2mem, hT2v⟩ := exists_fmax (f := v)
          (F := (U2 owner ω \ G owner istar).powerset.filter (fun S => totalCost owner c S ≤ B))
          ⟨∅, by simp [hcost0, hB.le]⟩
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT2mem
        have hT2V : V1 ≤ v T2 := by
          rw [hT2v]
          have := hV12; unfold vStar at this; rw [hU1] at this
          exact this
        have hT2G : T2 ∩ G owner istar = ∅ := by
          ext e; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro he; exact (Finset.mem_sdiff.mp (hT2mem.1 he)).2
        have hvm1T2 := hvm1 T2 hT2G hT2mem.2
        have hθ : fmax T2 (fun e => v {e}) ≤ opt2 := by
          apply fmax_le' hopt2_nn
          intro e he
          have hne : owner e ≠ istar := by
            intro h
            have : e ∈ T2 ∩ G owner istar := by simp [G, he, h]
            rw [hT2G] at this; exact Finset.notMem_empty e this
          apply hval_le (owner e) hne {e}
          · intro x hx; rw [Finset.mem_singleton] at hx; subst hx; simp [G]
          · exact (totalCost_mono owner hcf (Finset.singleton_subset_iff.mpr he)).trans hT2mem.2
        obtain ⟨T, hTsub, hTc, hTlt, hTle⟩ := MultidimBFM.lemma_4_5 hk owner c hcf B v hv.1 hv.2 hsub
          (1 / 2 * V1) (by positivity) T2 (Or.inl (by positivity)) hT2mem.2
        have hlow : 1 / 2 * V1 - opt2 < v T := by
          refine lt_of_le_of_lt (le_min ?_ ?_) hTlt
          · linarith
          · linarith
        have hadm := (hsel ω c hcC hV).2.2 T
          (hTsub.trans (hT2mem.1.trans Finset.sdiff_subset)) hTle
        have hκ : 0 ≤ 1 / 2 * V1 / B := by positivity
        have hcS := totalCost_nonneg owner hcf (sel ω c)
        have h1 : 1 / 2 * V1 / B * totalCost owner c T ≤ 1 / 2 * V1 / B * (B / 2) :=
          mul_le_mul_of_nonneg_left hTc hκ
        have h2 : 1 / 2 * V1 / B * (B / 2) = V1 / 4 := by field_simp; ring
        have h3 : 0 ≤ 1 / 2 * V1 / B * totalCost owner c (sel ω c) := mul_nonneg hκ hcS
        linarith
      · push Not at hV
        rw [hv.1]; linarith
    linarith

  have hsum_true : (2 ^ k / 8 : ℝ) * X ≤ ∑ ω : Split k, v ((if 0 < xosGenV1 owner v B c ω then sel ω c else ∅)) := by
    have hcountR : (2 ^ k : ℝ) ≤ 8 * ((univ.filter E).card : ℝ) := by exact_mod_cast hcount
    by_cases hX0 : 0 ≤ X
    · calc (2 ^ k / 8 : ℝ) * X ≤ ((univ.filter E).card : ℝ) * X := by
            apply mul_le_mul_of_nonneg_right _ hX0; linarith
        _ = ∑ ω ∈ univ.filter E, X := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ univ.filter E, v ((if 0 < xosGenV1 owner v B c ω then sel ω c else ∅)) := by
            apply Finset.sum_le_sum; intro ω hω
            exact hgood ω (Finset.mem_filter.mp hω).2
        _ ≤ ∑ ω : Split k, v ((if 0 < xosGenV1 owner v B c ω then sel ω c else ∅)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun ω _ _ => hv.2 _)
    · push Not at hX0
      have : (2 ^ k / 8 : ℝ) * X ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos (by positivity) hX0.le
      exact this.trans (Finset.sum_nonneg (fun ω _ => hv.2 _))
  exact hsum_true

end valuebound2
end T511Aux

namespace T511Aux
open MultidimBFM

theorem fmax_congr {α : Type*} {F : Finset α} {f g : α → ℝ} (h : ∀ a ∈ F, f a = g a) :
    fmax F f = fmax F g := by
  unfold fmax
  split_ifs with hF
  · exact Finset.sup'_congr hF rfl h
  · rfl

section single
variable {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)) (v : Finset (Fin n) → ℝ)
  (B : ℝ) (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)) (m2sel : Fin k → ℝ → CostFn n → Fin n)

theorem m1_flag_false {i : Fin k} {Val : ℝ} {ci : CostFn n}
    (h : (mechM1 v B m1sel i Val).flag ci = false) :
    (mechM1 v B m1sel i Val).alloc ci = ∅ ∧ (mechM1 v B m1sel i Val).pay ci = 0 := by
  unfold mechM1 at h ⊢
  simp only [decide_eq_false_iff_not] at h
  simp only [h, if_false, and_self]

theorem m2_flag_false {i : Fin k} {Val : ℝ} {ci : CostFn n}
    (h : (mechM2 owner v B m2sel i Val).flag ci = false) :
    (mechM2 owner v B m2sel i Val).alloc ci = ∅ ∧ (mechM2 owner v B m2sel i Val).pay ci = 0 := by
  unfold mechM2 at h ⊢
  simp only [decide_eq_false_iff_not] at h
  simp only [h, if_false, and_self]

theorem mj_flag_false (j : Bool) {i : Fin k} {Val : ℝ} {ci : CostFn n}
    (h : (mechMj owner v B m1sel m2sel j i Val).flag ci = false) :
    (mechMj owner v B m1sel m2sel j i Val).alloc ci = ∅ ∧
      (mechMj owner v B m1sel m2sel j i Val).pay ci = 0 := by
  cases j
  · exact m1_flag_false v B m1sel h
  · exact m2_flag_false owner v B m2sel h

theorem m1_isBF (hC : IsCostClass owner C) (hv : IsValuation v) (hB : 0 < B)
    (hm1 : IsM1Sel owner C v B m1sel) (i : Fin k) (Val : ℝ) (hVal : 0 < Val) :
    (mechM1 v B m1sel i Val).IsBF owner i (C i) B := by
  classical
  have hcf : ∀ ci ∈ C i, IsCostFn owner i ci := fun ci h => hC i ci h
  have e1 : 2 * B / Val * (Val / (2 * B)) = 1 := by field_simp
  have hpos : 0 < 2 * B / Val := by positivity
  have e3 : 2 * B / Val * (Val / 8) = B / 4 := by field_simp; ring
  have expand : ∀ (x y : ℝ), 2 * B / Val * (x - Val / (2 * B) * y) = 2 * B / Val * x - y := by
    intro x y; rw [mul_sub, ← mul_assoc, e1, one_mul]
  have key : ∀ ci ∈ C i, ∀ T, T ⊆ G owner i → v T ≤ Val / 2 →
      2 * B / Val * v T - B / 4 - ci T ≤
        2 * B / Val * v (m1sel i Val ci) - B / 4 - ci (m1sel i Val ci) := by
    intro ci hci T hT hTv
    have h := (hm1 i Val hVal ci hci).2.2 T hT hTv
    have := mul_le_mul_of_nonneg_left h hpos.le
    rw [expand, expand] at this
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ci hci
    unfold mechM1; dsimp only; split_ifs
    · exact (hm1 i Val hVal ci hci).1
    · exact Finset.empty_subset _
  · intro ci hci ci' hci'
    have hc0 : ci ∅ = 0 := (hcf ci hci).2.1
    unfold mechM1; dsimp only
    split_ifs with h1 h2 h2
    · exact key ci hci _ (hm1 i Val hVal ci' hci').1 (hm1 i Val hVal ci' hci').2.1
    · have := key ci hci _ (hm1 i Val hVal ci' hci').1 (hm1 i Val hVal ci' hci').2.1
      push Not at h2
      have h4 := mul_lt_mul_of_pos_left h2 hpos
      rw [expand, e3] at h4
      rw [hc0]; linarith
    · have h4 := mul_le_mul_of_nonneg_left h2 hpos.le
      rw [expand, e3] at h4
      rw [hc0]; linarith
    · simp
  · intro ci hci
    have hc0 : ci ∅ = 0 := (hcf ci hci).2.1
    unfold mechM1; dsimp only
    split_ifs with h1
    · have h4 := mul_le_mul_of_nonneg_left h1 hpos.le
      rw [expand, e3] at h4
      linarith
    · rw [hc0]
  · intro ci hci hal
    have hc0 : ci ∅ = 0 := (hcf ci hci).2.1
    unfold mechM1 at hal ⊢; dsimp only at hal ⊢
    split_ifs with h1
    · rw [if_pos h1] at hal
      rw [hal, hv.1, hc0] at h1
      linarith
    · rfl
  · intro ci hci
    unfold mechM1; dsimp only
    split_ifs with h1
    · have hle := (hm1 i Val hVal ci hci).2.1
      have := mul_le_mul_of_nonneg_left hle hpos.le
      have e4 : 2 * B / Val * (Val / 2) = B := by field_simp
      linarith
    · exact hB.le

theorem m2_isBF (hC : IsCostClass owner C) (hB : 0 < B)
    (hm2 : IsM2Sel owner C v m2sel) (i : Fin k) (Val : ℝ) :
    (mechM2 owner v B m2sel i Val).IsBF owner i (C i) B := by
  classical
  have hcf : ∀ ci ∈ C i, IsCostFn owner i ci := fun ci h => hC i ci h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ci hci
    unfold mechM2; dsimp only; split_ifs with h1
    · exact Finset.singleton_subset_iff.mpr (hm2 i Val ci hci h1.1).1
    · exact Finset.empty_subset _
  · intro ci hci ci' hci'
    have hc0 : ci ∅ = 0 := (hcf ci hci).2.1
    unfold mechM2; dsimp only
    split_ifs with h1 h2 h2
    · have := (hm2 i Val ci hci h2.1).2.2 (m2sel i Val ci') (hm2 i Val ci' hci' h1.1).1
        (hm2 i Val ci' hci' h1.1).2.1
      linarith
    · have := (hm2 i Val ci hci h1.1).2.2 (m2sel i Val ci') (hm2 i Val ci' hci' h1.1).1
        (hm2 i Val ci' hci' h1.1).2.1
      have h3 : B < ci {m2sel i Val ci} := by
        by_contra h5; push Not at h5; exact h2 ⟨h1.1, h5⟩
      rw [hc0]; linarith
    · rw [hc0]; linarith [h2.2]
    · simp
  · intro ci hci
    have hc0 : ci ∅ = 0 := (hcf ci hci).2.1
    unfold mechM2; dsimp only; split_ifs with h1
    · exact h1.2
    · rw [hc0]
  · intro ci hci hal
    unfold mechM2 at hal ⊢; dsimp only at hal ⊢
    split_ifs with h1
    · rw [if_pos h1] at hal; exact absurd hal (Finset.singleton_ne_empty _)
    · rfl
  · intro ci hci
    unfold mechM2; dsimp only; split_ifs
    · exact le_rfl
    · exact hB.le

theorem mj_isBF (hC : IsCostClass owner C) (hv : IsValuation v) (hB : 0 < B)
    (hm1 : IsM1Sel owner C v B m1sel) (hm2 : IsM2Sel owner C v m2sel) (j : Bool) (i : Fin k)
    (Val : ℝ) (hVal : 0 < Val) :
    (mechMj owner v B m1sel m2sel j i Val).IsBF owner i (C i) B := by
  cases j
  · exact m1_isBF owner C v B m1sel hC hv hB hm1 i Val hVal
  · exact m2_isBF owner C v B m2sel hC hB hm2 i Val

theorem mj_value (hC : IsCostClass owner C) (hv : IsValuation v) (hB : 0 < B)
    (hm2 : IsM2Sel owner C v m2sel) (j : Bool) (i : Fin k) (Val : ℝ) (ci : CostFn n) (hci : ci ∈ C i)
    (hf : (mechMj owner v B m1sel m2sel j i Val).flag ci = true) :
    Val / 8 ≤ v ((mechMj owner v B m1sel m2sel j i Val).alloc ci) := by
  classical
  have hcf : IsCostFn owner i ci := hC i ci hci
  cases j
  · simp only [mechMj, Bool.false_eq_true, if_false] at hf ⊢
    unfold mechM1 at hf ⊢
    simp only [decide_eq_true_eq] at hf
    dsimp only
    rw [if_pos hf]
    have : 0 ≤ Val / (2 * B) * ci (m1sel i Val ci) ∨ Val / (2 * B) * ci (m1sel i Val ci) < 0 :=
      le_or_gt _ _
    rcases this with h | h
    · linarith
    ·
      have hc := costfn_nonneg owner hcf (m1sel i Val ci)
      have : Val / (2 * B) < 0 := by
        by_contra h6; push Not at h6; exact absurd h (not_lt.mpr (mul_nonneg h6 hc))
      have hV : Val < 0 := by
        by_contra h6; push Not at h6; exact absurd this (not_lt.mpr (by positivity))
      linarith [hv.2 (m1sel i Val ci)]
  · simp only [mechMj, if_true] at hf ⊢
    unfold mechM2 at hf ⊢
    simp only [decide_eq_true_eq] at hf
    dsimp only
    rw [if_pos hf]
    exact (hm2 i Val ci hci hf.1).2.1

end single
end T511Aux

namespace T511Aux
open MultidimBFM

section single2
variable {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)) (v : Finset (Fin n) → ℝ)
  (B : ℝ) (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)) (m2sel : Fin k → ℝ → CostFn n → Fin n)

theorem mj_flag_exists (hC : IsCostClass owner C) (hv : IsValuation v) (hsub : IsSubadditive v)
    (hB : 0 < B) (hm1 : IsM1Sel owner C v B m1sel) (hm2 : IsM2Sel owner C v m2sel) (i : Fin k)
    (Val : ℝ) (hVal : 0 < Val) (ci : CostFn n) (hci : ci ∈ C i) (hsup : IsSuperadditive ci)
    (hopt : Val ≤ optOf owner v B i ci) :
    ∃ j : Bool, (mechMj owner v B m1sel m2sel j i Val).flag ci = true := by
  classical
  have hcf : IsCostFn owner i ci := hC i ci hci
  obtain ⟨S, hSmem, hSv⟩ := exists_fmax (f := v)
    (F := (G owner i).powerset.filter (fun S => ci S ≤ B)) ⟨∅, by simp [hcf.2.1, hB.le]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hSmem
  have hSV : Val ≤ v S := by rw [hSv]; exact hopt
  by_cases hbig : ∃ e ∈ S, Val / 8 ≤ v {e}
  · obtain ⟨e, heS, he⟩ := hbig
    refine ⟨true, ?_⟩
    have hex : ∃ e ∈ G owner i, Val / 8 ≤ v {e} := ⟨e, hSmem.1 heS, he⟩
    have hmin := (hm2 i Val ci hci hex).2.2 e (hSmem.1 heS) he
    have hmo := hcf.2.2 {e} S (Finset.singleton_subset_iff.mpr heS)
    simp only [mechMj, if_true]
    unfold mechM2; dsimp only
    simp only [decide_eq_true_eq]
    exact ⟨hex, by linarith [hSmem.2]⟩
  · push Not at hbig
    refine ⟨false, ?_⟩
    have hcnn : ∀ T, 0 ≤ ci T := costfn_nonneg owner hcf
    obtain ⟨T, hTS, hTc, hTlt, hTle⟩ := MultidimBFM.lemma_4_6 ci hcnn hsup B v hv.1 hv.2 hsub
      (Val / 2) (by positivity) S (Or.inl (by positivity)) hSmem.2
    have hθ : fmax S (fun e => v {e}) ≤ Val / 8 :=
      fmax_le' (by positivity) (fun e he => (hbig e he).le)
    have hmin : min (v S - Val / 2) (Val / 2) = Val / 2 := min_eq_right (by linarith)
    rw [hmin] at hTlt
    have hopt' := (hm1 i Val hVal ci hci).2.2 T (hTS.trans hSmem.1) hTle
    have hc1 : Val / (2 * B) * ci T ≤ Val / (2 * B) * (B / 2) :=
      mul_le_mul_of_nonneg_left hTc (by positivity)
    have e5 : Val / (2 * B) * (B / 2) = Val / 4 := by field_simp; ring
    simp only [mechMj, Bool.false_eq_true, if_false]
    unfold mechM1; dsimp only
    simp only [decide_eq_true_eq]
    linarith

end single2

section cdemd
variable {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)) (v : Finset (Fin n) → ℝ)
  (B : ℝ) (apx : Fin k → CostFn n → ℝ) (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n))
  (m2sel : Fin k → ℝ → CostFn n → Fin n)

theorem targetVal_update (ω : Split k) (c : Profile n k) {i : Fin k} (hi : ω i = true)
    (ci' : CostFn n) : targetVal apx ω (Function.update c i ci') = targetVal apx ω c := by
  unfold targetVal
  apply fmax_congr
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have : j ≠ i := by rintro rfl; rw [hi] at hj; exact absurd hj (by decide)
  rw [Function.update_of_ne this]

theorem min'_eq_iff' {s : Finset (Fin k)} (hs : s.Nonempty) (w : Fin k) :
    s.min' hs = w ↔ w ∈ s ∧ ∀ j ∈ s, w ≤ j := by
  constructor
  · rintro rfl; exact ⟨Finset.min'_mem s hs, fun j hj => Finset.min'_le s j hj⟩
  · rintro ⟨hw, hmin⟩
    exact le_antisymm (Finset.min'_le s w hw) (hmin _ (Finset.min'_mem s hs))

theorem winner_eq_some (x : Split k × Bool) (c : Profile n k) (w : Fin k) :
    cdemdWinner owner v B apx m1sel m2sel x c = some w ↔
      0 < targetVal apx x.1 c ∧ x.1 w = true ∧
        (mechMj owner v B m1sel m2sel x.2 w (targetVal apx x.1 c)).flag (c w) = true ∧
        ∀ j, j < w → x.1 j = true →
          (mechMj owner v B m1sel m2sel x.2 j (targetVal apx x.1 c)).flag (c j) = false := by
  classical
  unfold cdemdWinner
  simp only
  split_ifs with h
  · obtain ⟨hV, hne⟩ := h
    rw [Option.some_inj, min'_eq_iff']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hw1, hw2⟩, hmin⟩
      refine ⟨hV, hw1, hw2, ?_⟩
      intro j hj hjω
      by_contra hf
      simp only [Bool.not_eq_false] at hf
      exact absurd (hmin j ⟨hjω, hf⟩) (not_le.mpr hj)
    · rintro ⟨-, hw1, hw2, hlt⟩
      refine ⟨⟨hw1, hw2⟩, ?_⟩
      rintro j ⟨hj1, hj2⟩
      by_contra hjw
      push Not at hjw
      have := hlt j hjw hj1
      rw [hj2] at this; exact absurd this (by decide)
  · simp only [reduceCtorEq, false_iff]
    rintro ⟨hV, hw1, hw2, -⟩
    exact h ⟨hV, ⟨w, by simp [hw1, hw2]⟩⟩

theorem winner_exists (x : Split k × Bool) (c : Profile n k) (i : Fin k)
    (hV : 0 < targetVal apx x.1 c) (hi : x.1 i = true)
    (hf : (mechMj owner v B m1sel m2sel x.2 i (targetVal apx x.1 c)).flag (c i) = true) :
    ∃ w, cdemdWinner owner v B apx m1sel m2sel x c = some w := by
  classical
  unfold cdemdWinner
  simp only
  split_ifs with h
  · exact ⟨_, rfl⟩
  · exact absurd ⟨hV, ⟨i, by simp [hi, hf]⟩⟩ h

theorem cdemd_alloc_some {x : Split k × Bool} {c : Profile n k} {w : Fin k}
    (h : cdemdWinner owner v B apx m1sel m2sel x c = some w) :
    (cdemdMech owner v B apx m1sel m2sel x).alloc c =
      (mechMj owner v B m1sel m2sel x.2 w (targetVal apx x.1 c)).alloc (c w) := by
  simp only [cdemdMech, h]

theorem cdemd_alloc_none {x : Split k × Bool} {c : Profile n k}
    (h : cdemdWinner owner v B apx m1sel m2sel x c = none) :
    (cdemdMech owner v B apx m1sel m2sel x).alloc c = ∅ := by
  simp only [cdemdMech, h]

theorem cdemd_pay_some {x : Split k × Bool} {c : Profile n k} {w : Fin k}
    (h : cdemdWinner owner v B apx m1sel m2sel x c = some w) (j : Fin k) :
    (cdemdMech owner v B apx m1sel m2sel x).pay c j =
      if w = j then (mechMj owner v B m1sel m2sel x.2 w (targetVal apx x.1 c)).pay (c w) else 0 := by
  simp only [cdemdMech, h]

theorem cdemd_pay_none {x : Split k × Bool} {c : Profile n k}
    (h : cdemdWinner owner v B apx m1sel m2sel x c = none) (j : Fin k) :
    (cdemdMech owner v B apx m1sel m2sel x).pay c j = 0 := by
  simp only [cdemdMech, h]

theorem cdemd_util (hC : IsCostClass owner C) (hv : IsValuation v) (hB : 0 < B)
    (hm1 : IsM1Sel owner C v B m1sel) (hm2 : IsM2Sel owner C v m2sel)
    (x : Split k × Bool) (d : Profile n k) (hd : InClass C d) (i : Fin k) (ci : CostFn n)
    (hci : ci ∈ C i) :
    (cdemdMech owner v B apx m1sel m2sel x).utility owner i ci d =
      if cdemdWinner owner v B apx m1sel m2sel x d = some i then
        (mechMj owner v B m1sel m2sel x.2 i (targetVal apx x.1 d)).pay (d i) -
          ci ((mechMj owner v B m1sel m2sel x.2 i (targetVal apx x.1 d)).alloc (d i))
      else 0 := by
  have hc0 : ci ∅ = 0 := (hC i ci hci).2.1
  unfold DetMech.utility
  rcases hw : cdemdWinner owner v B apx m1sel m2sel x d with _ | w
  · rw [cdemd_alloc_none owner v B apx m1sel m2sel hw, cdemd_pay_none owner v B apx m1sel m2sel hw]
    simp [hc0]
  · have hV := ((winner_eq_some owner v B apx m1sel m2sel x d w).mp hw).1
    have hsubw := (mj_isBF owner C v B m1sel m2sel hC hv hB hm1 hm2 x.2 w _ hV).1 (d w) (hd w)
    rw [cdemd_alloc_some owner v B apx m1sel m2sel hw, cdemd_pay_some owner v B apx m1sel m2sel hw]
    by_cases hwi : w = i
    · subst hwi
      rw [Finset.inter_eq_left.mpr hsubw]
      simp
    · rw [inter_G_of_subset owner (Ne.symm hwi) hsubw, hc0, if_neg hwi]
      simp [hwi]

theorem inClass_update {c : Profile n k} (hc : InClass C c) {i : Fin k} {ci' : CostFn n}
    (hci' : ci' ∈ C i) : InClass C (Function.update c i ci') := by
  intro j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact hci'
  · rw [Function.update_of_ne hj]; exact hc j

theorem cdemd_isBF (hC : IsCostClass owner C) (hv : IsValuation v) (hB : 0 < B)
    (hm1 : IsM1Sel owner C v B m1sel) (hm2 : IsM2Sel owner C v m2sel) (x : Split k × Bool) :
    (cdemdMech owner v B apx m1sel m2sel x).IsBF owner C B := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro c hc i ci' hci'
    set d' := Function.update c i ci' with hd'def
    have hd' : InClass C d' := inClass_update C hc hci'
    rw [cdemd_util owner C v B apx m1sel m2sel hC hv hB hm1 hm2 x d' hd' i (c i) (hc i),
      cdemd_util owner C v B apx m1sel m2sel hC hv hB hm1 hm2 x c hc i (c i) (hc i)]
    have hdi : d' i = ci' := Function.update_self i ci' c
    cases hωi : x.1 i
    · have h1 : cdemdWinner owner v B apx m1sel m2sel x d' ≠ some i := by
        intro h
        have := ((winner_eq_some owner v B apx m1sel m2sel x d' i).mp h).2.1
        rw [hωi] at this; exact absurd this (by decide)
      have h2 : cdemdWinner owner v B apx m1sel m2sel x c ≠ some i := by
        intro h
        have := ((winner_eq_some owner v B apx m1sel m2sel x c i).mp h).2.1
        rw [hωi] at this; exact absurd this (by decide)
      rw [if_neg h1, if_neg h2]
    · have hV : targetVal apx x.1 d' = targetVal apx x.1 c := targetVal_update apx x.1 c hωi ci'
      have hother : ∀ j, j ≠ i → d' j = c j := fun j hj => Function.update_of_ne hj ci' c
      set M := mechMj owner v B m1sel m2sel x.2 i (targetVal apx x.1 c) with hM
      have hBF := mj_isBF owner C v B m1sel m2sel hC hv hB hm1 hm2 x.2 i
      by_cases hpre : 0 < targetVal apx x.1 c ∧ ∀ j, j < i → x.1 j = true →
          (mechMj owner v B m1sel m2sel x.2 j (targetVal apx x.1 c)).flag (c j) = false
      · have hgen : ∀ (e : Profile n k), targetVal apx x.1 e = targetVal apx x.1 c →
            (∀ j, j ≠ i → e j = c j) →
            (if cdemdWinner owner v B apx m1sel m2sel x e = some i then
              (mechMj owner v B m1sel m2sel x.2 i (targetVal apx x.1 e)).pay (e i) -
                c i ((mechMj owner v B m1sel m2sel x.2 i (targetVal apx x.1 e)).alloc (e i))
            else 0) = M.pay (e i) - c i (M.alloc (e i)) := by
          intro e he1 he2
          rw [he1]
          by_cases hf : M.flag (e i) = true
          · rw [if_pos]
            apply (winner_eq_some owner v B apx m1sel m2sel x e i).mpr
            rw [he1]
            refine ⟨hpre.1, hωi, hf, fun j hj hjω => ?_⟩
            rw [he2 j (ne_of_lt hj)]; exact hpre.2 j hj hjω
          · rw [if_neg]
            · have := mj_flag_false owner v B m1sel m2sel x.2 (Bool.eq_false_iff.mpr hf)
              rw [this.1, this.2, (hC i (c i) (hc i)).2.1]; ring
            · intro h
              have := ((winner_eq_some owner v B apx m1sel m2sel x e i).mp h).2.2.1
              rw [he1] at this; exact hf this
        rw [hgen d' hV hother, hgen c rfl (fun j _ => rfl), hdi]
        exact (hBF _ hpre.1).2.1 (c i) (hc i) ci' hci'
      · have h1 : cdemdWinner owner v B apx m1sel m2sel x d' ≠ some i := by
          intro h
          obtain ⟨hV1, -, -, hlt⟩ := (winner_eq_some owner v B apx m1sel m2sel x d' i).mp h
          apply hpre
          rw [hV] at hV1 hlt
          refine ⟨hV1, fun j hj hjω => ?_⟩
          have := hlt j hj hjω
          rwa [hother j (ne_of_lt hj)] at this
        have h2 : cdemdWinner owner v B apx m1sel m2sel x c ≠ some i := by
          intro h
          obtain ⟨hV1, -, -, hlt⟩ := (winner_eq_some owner v B apx m1sel m2sel x c i).mp h
          exact hpre ⟨hV1, hlt⟩
        rw [if_neg h1, if_neg h2]
  ·
    intro c hc i
    rw [cdemd_util owner C v B apx m1sel m2sel hC hv hB hm1 hm2 x c hc i (c i) (hc i)]
    split_ifs with h
    · have hV := ((winner_eq_some owner v B apx m1sel m2sel x c i).mp h).1
      exact sub_nonneg.mpr
        ((mj_isBF owner C v B m1sel m2sel hC hv hB hm1 hm2 x.2 i _ hV).2.2.1 (c i) (hc i))
    · exact le_rfl
  ·
    intro c hc i hal
    rcases hw : cdemdWinner owner v B apx m1sel m2sel x c with _ | w
    · exact cdemd_pay_none owner v B apx m1sel m2sel hw i
    · rw [cdemd_pay_some owner v B apx m1sel m2sel hw]
      split_ifs with hwi
      · subst hwi
        have hV := ((winner_eq_some owner v B apx m1sel m2sel x c w).mp hw).1
        have hBF := mj_isBF owner C v B m1sel m2sel hC hv hB hm1 hm2 x.2 w _ hV
        rw [cdemd_alloc_some owner v B apx m1sel m2sel hw,
          Finset.inter_eq_left.mpr (hBF.1 (c w) (hc w))] at hal
        exact hBF.2.2.2.1 (c w) (hc w) hal
      · rfl
  ·
    intro c hc
    rcases hw : cdemdWinner owner v B apx m1sel m2sel x c with _ | w
    · simp only [cdemd_pay_none owner v B apx m1sel m2sel hw, Finset.sum_const_zero]; exact hB.le
    · simp only [cdemd_pay_some owner v B apx m1sel m2sel hw, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      have hV := ((winner_eq_some owner v B apx m1sel m2sel x c w).mp hw).1
      exact (mj_isBF owner C v B m1sel m2sel hC hv hB hm1 hm2 x.2 w _ hV).2.2.2.2 (c w) (hc w)

theorem cdemd_value_of_flag (hC : IsCostClass owner C) (hv : IsValuation v) (hB : 0 < B)
    (hm2 : IsM2Sel owner C v m2sel) (x : Split k × Bool) (c : Profile n k) (hc : InClass C c)
    (i : Fin k) (hi : x.1 i = true) (hV : 0 < targetVal apx x.1 c)
    (hf : (mechMj owner v B m1sel m2sel x.2 i (targetVal apx x.1 c)).flag (c i) = true) :
    targetVal apx x.1 c / 8 ≤ v ((cdemdMech owner v B apx m1sel m2sel x).alloc c) := by
  obtain ⟨w, hw⟩ := winner_exists owner v B apx m1sel m2sel x c i hV hi hf
  have hwf := ((winner_eq_some owner v B apx m1sel m2sel x c w).mp hw).2.2.1
  rw [cdemd_alloc_some owner v B apx m1sel m2sel hw]
  exact mj_value owner C v B m1sel m2sel hC hv hB hm2 x.2 w _ (c w) (hc w) hwf

end cdemd

end T511Aux

namespace T511Aux
open MultidimBFM

theorem card_filter_half {α : Type*} [Fintype α] [DecidableEq α] (σ : α → α)
    (hσ : ∀ x, σ (σ x) = x) (Q P : α → Prop) [DecidablePred Q] [DecidablePred P]
    (hQ : ∀ x, Q (σ x) ↔ Q x) (h : ∀ x, Q x → P x ∨ P (σ x)) :
    (univ.filter Q).card ≤ 2 * (univ.filter (fun x => Q x ∧ P x)).card := by
  have h1 : univ.filter Q ⊆
      univ.filter (fun x => Q x ∧ P x) ∪ univ.filter (fun x => Q (σ x) ∧ P (σ x)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases h x hx with h2 | h2
    · exact Finset.mem_union_left _ (by simp [hx, h2])
    · exact Finset.mem_union_right _ (by simp [(hQ x).mpr hx, h2])
  have h2 := card_filter_comp_invol σ hσ (fun x => Q x ∧ P x)
  have h3 := Finset.card_le_card h1
  have h4 := Finset.card_union_le (univ.filter (fun x => Q x ∧ P x))
    (univ.filter (fun x => Q (σ x) ∧ P (σ x)))
  omega

def flipAt {k : ℕ} (i : Fin k) (ω : Split k) : Split k := Function.update ω i (!ω i)

theorem flipAt_invol {k : ℕ} (i : Fin k) (ω : Split k) : flipAt i (flipAt i ω) = ω := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [flipAt]
  · simp [flipAt, Function.update_of_ne hj]

theorem quarter_count {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    2 ^ k ≤ 4 * (univ.filter (fun ω : Split k => ω a = true ∧ ω b = false)).card := by
  classical
  have s1 := card_filter_half (flipAt a) (flipAt_invol a) (fun _ => True)
    (fun ω : Split k => ω a = true) (fun _ => Iff.rfl)
    (by intro ω _; cases h : ω a <;> simp [flipAt, h])
  have s2 := card_filter_half (flipAt b) (flipAt_invol b) (fun ω : Split k => ω a = true)
    (fun ω : Split k => ω b = false)
    (by intro ω; simp [flipAt, Function.update_of_ne hab])
    (by intro ω _; cases h : ω b <;> simp [flipAt, h])
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ, card_split] at s1
  simp only [true_and] at s1
  omega

section cdemdval
variable {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)) (v : Finset (Fin n) → ℝ)
  (B : ℝ) (apx : Fin k → CostFn n → ℝ) (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n))
  (m2sel : Fin k → ℝ → CostFn n → Fin n)

theorem cdemd_value_sum (hk : 0 < k) (hC : IsCostClass owner C) (hv : IsValuation v)
    (hsub : IsSubadditive v) (hB : 0 < B) (hm1 : IsM1Sel owner C v B m1sel)
    (hm2 : IsM2Sel owner C v m2sel) (γ : ℝ) (hγ : 1 ≤ γ) (hapx : IsOptApprox owner C v B γ apx)
    (hsupC : ∀ i, ∀ ci ∈ C i, IsSuperadditive ci) (c : Profile n k) (hc : InClass C c) :
    (2 ^ k / 4 : ℝ) * (optSecond owner v B c / (8 * γ)) ≤
      ∑ y : Split k × Bool, v ((cdemdMech owner v B apx m1sel m2sel y).alloc c) := by
  classical
  have hcf : ∀ i, IsCostFn owner i (c i) := fun i => hC i _ (hc i)
  have hcost0 : totalCost owner c ∅ = 0 := by
    unfold totalCost; simp [(hcf _).2.1]
  have hγpos : 0 < γ := by linarith
  have hnn : 0 ≤ ∑ y : Split k × Bool, v ((cdemdMech owner v B apx m1sel m2sel y).alloc c) :=
    Finset.sum_nonneg (fun y _ => hv.2 _)
  set opt2 := optSecond owner v B c with hopt2
  by_cases h2 : opt2 ≤ 0
  · have : (2 ^ k / 4 : ℝ) * (opt2 / (8 * γ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (div_nonpos_of_nonpos_of_nonneg h2 (by positivity))
    linarith
  push Not at h2
  have hoptEq : ∀ i, optOf owner v B i (c i) = optI owner v B c i := by
    intro i; unfold optOf optI; congr 1
    apply Finset.filter_congr; intro S hS; rw [Finset.mem_powerset] at hS
    rw [totalCost_of_subset_G owner hcf hS]
  have hoptI_nn : ∀ i, 0 ≤ optI owner v B c i := by
    intro i; unfold optI
    have := le_fmax (f := v) (F := (G owner i).powerset.filter (fun S => totalCost owner c S ≤ B))
      (a := ∅) (by simp [hcost0, hB.le])
    rw [hv.1] at this; exact this
  obtain ⟨istar, -, histar⟩ := Finset.exists_max_image (univ : Finset (Fin k))
    (fun i => optI owner v B c i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hne : (univ.erase istar).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hoff : (univ.offDiag : Finset (Fin k × Fin k)) = ∅ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hab
      by_cases ha : a = istar
      · have : b ∈ univ.erase istar := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          rw [← ha]; exact fun h => hab h.symm
        rw [hemp] at this; exact Finset.notMem_empty _ this
      · have : a ∈ univ.erase istar := by simp [ha]
        rw [hemp] at this; exact Finset.notMem_empty _ this
    have : opt2 = 0 := by
      rw [hopt2]; unfold optSecond fmax; rw [hoff]; simp
    linarith
  obtain ⟨i2, hi2mem, hi2max⟩ := Finset.exists_max_image (univ.erase istar)
    (fun i => optI owner v B c i) hne
  have hi2ne : i2 ≠ istar := Finset.ne_of_mem_erase hi2mem
  have hopt2_le : opt2 ≤ optI owner v B c i2 := by
    rw [hopt2]; unfold optSecond
    apply fmax_le' (hoptI_nn i2)
    intro p hp
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
    by_cases ha : p.1 = istar
    · have hb : p.2 ∈ univ.erase istar := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        rw [← ha]; exact fun h => hp h.symm
      exact (min_le_right _ _).trans (hi2max _ hb)
    · exact (min_le_left _ _).trans (hi2max _ (by simp [ha]))
  set E := univ.filter (fun ω : Split k => ω istar = true ∧ ω i2 = false) with hE
  have hcount : (2 ^ k : ℝ) ≤ 4 * (E.card : ℝ) := by
    exact_mod_cast quarter_count (Ne.symm hi2ne)
  have hper : ∀ ω ∈ E, opt2 / (8 * γ) ≤
      ∑ b : Bool, v ((cdemdMech owner v B apx m1sel m2sel (ω, b)).alloc c) := by
    intro ω hω
    simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    set Val := targetVal apx ω c with hValdef
    have hValge : apx i2 (c i2) ≤ Val := by
      rw [hValdef]; unfold targetVal
      exact le_fmax (f := fun i => apx i (c i)) (by simp [hω.2])
    have happ := (hapx i2 (c i2) (hc i2)).1
    rw [hoptEq] at happ
    have hVal_lb : opt2 / γ ≤ Val :=
      le_trans (div_le_div_of_nonneg_right hopt2_le hγpos.le) (happ.trans hValge)
    have hVpos : 0 < Val := lt_of_lt_of_le (div_pos h2 hγpos) hVal_lb
    have hVal_ub : Val ≤ optOf owner v B istar (c istar) := by
      rw [hoptEq, hValdef]; unfold targetVal
      apply fmax_le ⟨i2, by simp [hω.2]⟩
      intro j _
      exact ((hapx j (c j) (hc j)).2.trans (le_of_eq (hoptEq j))).trans
        (histar j (Finset.mem_univ _))
    obtain ⟨j0, hj0⟩ := mj_flag_exists owner C v B m1sel m2sel hC hv hsub hB hm1 hm2 istar Val
      hVpos (c istar) (hc istar) (hsupC istar _ (hc istar)) hVal_ub
    have hval := cdemd_value_of_flag owner C v B apx m1sel m2sel hC hv hB hm2 (ω, j0) c hc istar
      hω.1 hVpos hj0
    have h8 : opt2 / (8 * γ) ≤ Val / 8 := by
      rw [show opt2 / (8 * γ) = opt2 / γ / 8 by field_simp]
      linarith
    have hsum : v ((cdemdMech owner v B apx m1sel m2sel (ω, j0)).alloc c) ≤
        ∑ b : Bool, v ((cdemdMech owner v B apx m1sel m2sel (ω, b)).alloc c) :=
      Finset.single_le_sum (f := fun b => v ((cdemdMech owner v B apx m1sel m2sel (ω, b)).alloc c))
        (fun b _ => hv.2 _) (Finset.mem_univ j0)
    have : targetVal apx (ω, j0).1 c = Val := rfl
    rw [this] at hval
    linarith
  have hq : 0 ≤ opt2 / (8 * γ) := div_nonneg h2.le (by positivity)
  have hA : (2 ^ k / 4 : ℝ) * (opt2 / (8 * γ)) ≤ (E.card : ℝ) * (opt2 / (8 * γ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hq
  have hB' : (E.card : ℝ) * (opt2 / (8 * γ)) ≤
      ∑ ω ∈ E, ∑ b : Bool, v ((cdemdMech owner v B apx m1sel m2sel (ω, b)).alloc c) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hper
  have hC' : ∑ ω ∈ E, ∑ b : Bool, v ((cdemdMech owner v B apx m1sel m2sel (ω, b)).alloc c) ≤
      ∑ ω : Split k, ∑ b : Bool, v ((cdemdMech owner v B apx m1sel m2sel (ω, b)).alloc c) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Finset.sum_nonneg (fun b _ => hv.2 _))
  rw [Fintype.sum_prod_type]
  linarith

end cdemdval

end T511Aux

namespace T511Aux
open MultidimBFM

theorem expValue_split {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (sel : Split k → Profile n k → Finset (Fin n)) (apx : Fin k → CostFn n → ℝ)
    (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)) (m2sel : Fin k → ℝ → CostFn n → Fin n)
    (p : ℝ) (pay : Split k × Bool × (Split k × Bool) → Profile n k → Fin k → ℝ)
    (c : Profile n k) :
    (FinMixMech.ofRules (xosGenCDemdProb p) (xosGenCDemdAlloc owner v B sel apx m1sel m2sel)
        pay).expValue v c =
      p / 2 ^ k * ∑ ω : Split k, v (if 0 < xosGenV1 owner v B c ω then sel ω c else ∅) +
      (1 - p) / (2 ^ k * 2) *
        ∑ y : Split k × Bool, v ((cdemdMech owner v B apx m1sel m2sel y).alloc c) := by
  unfold FinMixMech.expValue FinMixMech.ofRules xosGenCDemdProb coinProb halfSplitProb
  simp only [xosGenCDemdAlloc]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (f := fun x : Bool × (Split k × Bool) => _),
    Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  rw [Finset.sum_add_distrib]
  have hk2 : (0 : ℝ) < 2 ^ k := by positivity
  have e1 : ∀ ω : Split k, ∑ y : Split k × Bool,
      1 / 2 ^ k * p * (1 / 2 ^ k * (1 / 2)) *
        v (if 0 < xosGenV1 owner v B c ω then sel ω c else ∅) =
      p / 2 ^ k * v (if 0 < xosGenV1 owner v B c ω then sel ω c else ∅) := by
    intro ω
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_split, Fintype.card_bool,
      nsmul_eq_mul]
    push_cast
    field_simp
  have e2 : ∑ ω : Split k, ∑ y : Split k × Bool,
      1 / 2 ^ k * (1 - p) * (1 / 2 ^ k * (1 / 2)) *
        v ((cdemdMech owner v B apx m1sel m2sel y).alloc c) =
      (1 - p) / (2 ^ k * 2) *
        ∑ y : Split k × Bool, v ((cdemdMech owner v B apx m1sel m2sel y).alloc c) := by
    rw [Finset.sum_const, Finset.card_univ, card_split, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl (fun ω _ => e1 ω), ← Finset.mul_sum, e2]

theorem conj1 :
    ∀ γ : ℝ, 1 ≤ γ → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧
      ∀ {n k : ℕ}, 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v → IsMonotone v →
      ∀ (B : ℝ), 0 < B →
      ∀ (sel : Split k → Profile n k → Finset (Fin n)), IsXOSGenSel owner C v B (1 / 2) sel →
      ∀ (apx : Fin k → CostFn n → ℝ), IsOptApprox owner C v B γ apx →
      ∀ (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)), IsM1Sel owner C v B m1sel →
      ∀ (m2sel : Fin k → ℝ → CostFn n → Fin n), IsM2Sel owner C v m2sel →
      ∃ pay : Split k × Bool × (Split k × Bool) → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (xosGenCDemdProb p) (xosGenCDemdAlloc owner v B sel apx m1sel m2sel)
            pay).IsUniversallyBF owner C B ∧
        ∀ c, InClass C c →
          α * optBench owner v B c ≤
            (FinMixMech.ofRules (xosGenCDemdProb p) (xosGenCDemdAlloc owner v B sel apx m1sel m2sel)
              pay).expValue v c := by
  intro γ hγ
  have hden : 0 < 2 + 17 * γ := by linarith
  have hγpos : 0 < γ := by linarith
  set p : ℝ := 2 / (2 + 17 * γ) with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hden]; linarith
  refine ⟨p, hp0, hp1, 1 / (64 * (2 + 17 * γ)), by positivity, ?_⟩
  intro n k hk owner C hC hsupC v hv hxos hmono B hB sel hsel apx hapx m1sel hm1 m2sel hm2
  have hsub : IsSubadditive v := xos_subadditive hxos hmono
  have hdist : IsDistribution (xosGenCDemdProb (k := k) p) := by
    constructor
    · intro x
      unfold xosGenCDemdProb coinProb halfSplitProb
      apply mul_nonneg
      · apply mul_nonneg (by positivity)
        split_ifs
        · exact hp0
        · linarith
      · positivity
    · unfold xosGenCDemdProb coinProb halfSplitProb
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type (f := fun x : Bool × (Split k × Bool) => _),
        Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, card_split, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      field_simp
      ring
  refine ⟨fun x c i => if x.2.1 then pay3 owner v B sel x.1 c i
      else (cdemdMech owner v B apx m1sel m2sel x.2.2).pay c i, ⟨hdist, ?_⟩, ?_⟩
  · rintro ⟨ω, b, y⟩ _
    cases b
    · exact cdemd_isBF owner C v B apx m1sel m2sel hC hv hB hm1 hm2 y
    · exact mech3_isBF owner v B sel ω hC hv hxos hmono hB hsel
  · intro c hc
    rw [expValue_split]
    have h3 := value_bound owner hk C hC v hv hsub hmono B hB sel hsel c hc
    have h4 := cdemd_value_sum owner C v B apx m1sel m2sel hk hC hv hsub hB hm1 hm2 γ hγ hapx
      hsupC c hc
    set S3 := ∑ ω : Split k, v (if 0 < xosGenV1 owner v B c ω then sel ω c else ∅)
    set SC := ∑ y : Split k × Bool, v ((cdemdMech owner v B apx m1sel m2sel y).alloc c)
    set OPT := optBench owner v B c
    set o2 := optSecond owner v B c
    have hk2 : (0 : ℝ) < 2 ^ k := by positivity
    have m1 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ p / 2 ^ k by positivity)
    have m2 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (1 - p) / (2 ^ k * 2) by
      apply div_nonneg (by linarith) (by positivity))
    have e1 : p / 2 ^ k * ((2 ^ k / 8 : ℝ) * ((OPT - o2) / 16 - o2)) =
        p / 8 * ((OPT - o2) / 16 - o2) := by field_simp
    have e2 : (1 - p) / (2 ^ k * 2) * ((2 ^ k / 4 : ℝ) * (o2 / (8 * γ))) =
        (1 - p) * o2 / (64 * γ) := by field_simp; ring
    have e3 : p / 8 * ((OPT - o2) / 16 - o2) + (1 - p) * o2 / (64 * γ) =
        1 / (64 * (2 + 17 * γ)) * OPT := by
      rw [hp]; field_simp; ring
    linarith

end T511Aux



open Finset

namespace T511Aux
open MultidimBFM

section step3
variable {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
  (knap : Split k → Profile n k → ℝ) (sel : Split k → Profile n k → Finset (Fin n)) (ω : Split k)

noncomputable def WmK (c : Profile n k) (i : Fin k) : ℝ :=
  fmax (((U2 owner ω) \ G owner i).powerset.filter
      (fun T => v T ≤ 1 / 2 * knap ω c))
    (fun T => v T - 1 / 2 * knap ω c / B * totalCost owner c T)

noncomputable def pay3K (c : Profile n k) (i : Fin k) : ℝ :=
  if 0 < knap ω c then
    c i (sel ω c ∩ G owner i) +
      (v (sel ω c) - 1 / 2 * knap ω c / B * totalCost owner c (sel ω c)
        - WmK owner v B knap ω c i) / (1 / 2 * knap ω c / B)
  else 0

noncomputable def mech3K : DetMech n k :=
  ⟨fun c => if 0 < knap ω c then sel ω c else ∅, pay3K owner v B knap sel ω⟩

theorem knap_update
    (hkd : ∀ ω (c c' : Profile n k), (∀ i, ω i = false → c i = c' i) → knap ω c = knap ω c')
    {c : Profile n k} {i : Fin k} (hi : ω i = true) (ci' : CostFn n) :
    knap ω (Function.update c i ci') = knap ω c := by
  apply hkd
  intro j hj
  by_cases h : j = i
  · subst h; rw [hi] at hj; exact absurd hj (by decide)
  · simp [Function.update_of_ne h]

theorem WmK_update
    (hkd : ∀ ω (c c' : Profile n k), (∀ i, ω i = false → c i = c' i) → knap ω c = knap ω c')
    {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) {i : Fin k}
    (hi : ω i = true) {ci' : CostFn n} (hci' : IsCostFn owner i ci') :
    WmK owner v B knap ω (Function.update c i ci') i = WmK owner v B knap ω c i := by
  unfold WmK
  rw [knap_update knap ω hkd hi ci']
  unfold fmax
  have hF : ∀ T ∈ (((U2 owner ω) \ G owner i).powerset.filter
      (fun T => v T ≤ 1 / 2 * knap ω c)),
      totalCost owner (Function.update c i ci') T = totalCost owner c T := by
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    apply totalCost_update_of_disj owner hc hci'
    ext e
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro he hg
    exact (Finset.mem_sdiff.mp (hT.1 he)).2 hg
  split_ifs with h
  · apply Finset.sup'_congr h rfl
    intro T hT
    rw [hF T hT]
  · rfl

variable {C : Fin k → Set (CostFn n)}

theorem WmK_le (hv : IsValuation v) {c : Profile n k} (hsel : IsXOSGenApxSel owner C v B (1 / 2) knap sel) (hcC : InClass C c)
    (hV : 0 < knap ω c) (hB : 0 < B) (i : Fin k) :
    WmK owner v B knap ω c i ≤ v (sel ω c) - 1 / 2 * knap ω c / B *
      totalCost owner c (sel ω c) := by
  have hs := hsel ω c hcC hV
  unfold WmK
  apply fmax_le
  · refine ⟨∅, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
    rw [hv.1]; positivity
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    exact hs.2.2 T (hT.1.trans Finset.sdiff_subset) hT.2

theorem selK_sub_U2 {c : Profile n k} (hsel : IsXOSGenApxSel owner C v B (1 / 2) knap sel)
    (hcC : InClass C c) (hV : 0 < knap ω c) : sel ω c ⊆ U2 owner ω :=
  (hsel ω c hcC hV).1

theorem pay3K_eq {d : Profile n k} (hd : ∀ i, IsCostFn owner i (d i))
    (hV : 0 < knap ω d) (hB : 0 < B) (i : Fin k) (ci : CostFn n) :
    pay3K owner v B knap sel ω d i - ci (sel ω d ∩ G owner i) =
      (v (sel ω d) - 1 / 2 * knap ω d / B * totalCost owner d (sel ω d \ G owner i)
        - 1 / 2 * knap ω d / B * ci (sel ω d ∩ G owner i)
        - WmK owner v B knap ω d i) / (1 / 2 * knap ω d / B) := by
  have hκ : 0 < 1 / 2 * knap ω d / B := by positivity
  unfold pay3K
  rw [if_pos hV, totalCost_sdiff_G owner hd i (sel ω d)]
  field_simp
  ring

theorem pay3K_npt {d : Profile n k} (hv : IsValuation v) (hmono : IsMonotone v)
    (hd : ∀ i, IsCostFn owner i (d i)) (hsel : IsXOSGenApxSel owner C v B (1 / 2) knap sel)
    (hdC : InClass C d) (hB : 0 < B) (i : Fin k)
    (h : (mech3K owner v B knap sel ω).alloc d ∩ G owner i = ∅) : pay3K owner v B knap sel ω d i = 0 := by
  unfold pay3K
  split_ifs with hV
  · simp only [mech3K, if_pos hV] at h
    rw [h, (hd i).2.1, zero_add]
    have hle := WmK_le owner v B knap sel ω hv hsel hdC hV hB i
    have hge : v (sel ω d) - 1 / 2 * knap ω d / B * totalCost owner d (sel ω d)
        ≤ WmK owner v B knap ω d i := by
      unfold WmK
      apply le_fmax (f := fun T => v T - 1 / 2 * knap ω d / B * totalCost owner d T)
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, (hsel ω d hdC hV).2.1⟩
      intro e he
      rw [Finset.mem_sdiff]
      refine ⟨selK_sub_U2 owner v B knap sel ω hsel hdC hV he, fun hg => ?_⟩
      have : e ∈ sel ω d ∩ G owner i := Finset.mem_inter.mpr ⟨he, hg⟩
      rw [h] at this
      exact Finset.notMem_empty e this
    rw [show v (sel ω d) - 1 / 2 * knap ω d / B * totalCost owner d (sel ω d)
        - WmK owner v B knap ω d i = 0 by linarith]
    simp
  · rfl

theorem mech3K_isBF
    (hkd : ∀ ω (c c' : Profile n k), (∀ i, ω i = false → c i = c' i) → knap ω c = knap ω c')
    (hC : IsCostClass owner C) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (hmono : IsMonotone v) (hB : 0 < B) (hsel : IsXOSGenApxSel owner C v B (1 / 2) knap sel) :
    (mech3K owner v B knap sel ω).IsBF owner C B := by
  have hcost : ∀ d, InClass C d → ∀ i, IsCostFn owner i (d i) := fun d hd i => hC i _ (hd i)

  have hnpt : (mech3K owner v B knap sel ω).IsNPT owner C := by
    intro d hdC i h
    exact pay3K_npt owner v B knap sel ω hv hmono (hcost d hdC) hsel hdC hB i h
  have hutil0 : ∀ d, InClass C d → ∀ i, (mech3K owner v B knap sel ω).alloc d ∩ G owner i = ∅ →
      (mech3K owner v B knap sel ω).utility owner i (d i) d = 0 := by
    intro d hdC i h
    unfold DetMech.utility
    rw [h, (hcost d hdC i).2.1, hnpt d hdC i h]
    simp

  have hir : (mech3K owner v B knap sel ω).IsIR owner C := by
    intro d hdC i
    by_cases hV : 0 < knap ω d
    · unfold DetMech.utility
      simp only [mech3K, if_pos hV]
      have hκ : 0 < 1 / 2 * knap ω d / B := by positivity
      unfold pay3K
      rw [if_pos hV]
      have hle := WmK_le owner v B knap sel ω hv hsel hdC hV hB i
      have : 0 ≤ (v (sel ω d) - 1 / 2 * knap ω d / B * totalCost owner d (sel ω d)
          - WmK owner v B knap ω d i) / (1 / 2 * knap ω d / B) :=
        div_nonneg (by linarith) hκ.le
      linarith
    · have h : (mech3K owner v B knap sel ω).alloc d ∩ G owner i = ∅ := by
        simp [mech3K, if_neg hV]
      rw [hutil0 d hdC i h]
  refine ⟨?_, hir, hnpt, ?_⟩
  ·
    intro c hcC i ci' hci'
    have hcC' : InClass C (Function.update c i ci') := by
      intro j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact hci'
      · simp only [Function.update_of_ne hj]; exact hcC j
    have hci'f : IsCostFn owner i ci' := hC i _ hci'
    cases hωi : ω i with
    | false =>
      have h1 : ∀ d, InClass C d → (mech3K owner v B knap sel ω).alloc d ∩ G owner i = ∅ := by
        intro d hdC
        simp only [mech3K]
        split_ifs with hV
        · apply Finset.subset_empty.mp
          calc sel ω d ∩ G owner i ⊆ U2 owner ω ∩ G owner i :=
                Finset.inter_subset_inter_right (selK_sub_U2 owner v B knap sel ω hsel hdC hV)
            _ = ∅ := U2_inter_G_of_false owner ω hωi
        · simp
      have hu1 : (mech3K owner v B knap sel ω).utility owner i (c i) (Function.update c i ci') = 0 := by
        unfold DetMech.utility
        rw [h1 _ hcC', (hcost c hcC i).2.1, hnpt _ hcC' i (h1 _ hcC')]
        simp
      rw [hu1, hutil0 c hcC i (h1 c hcC)]
    | true =>
      have hVeq := knap_update knap ω hkd (c := c) hωi ci'
      by_cases hV : 0 < knap ω c
      · have hV' : 0 < knap ω (Function.update c i ci') := by rw [hVeq]; exact hV
        have hκ : 0 < 1 / 2 * knap ω c / B := by positivity
        unfold DetMech.utility
        simp only [mech3K, if_pos hV, if_pos hV']
        rw [pay3K_eq owner v B knap sel ω (hcost _ hcC') hV' hB i (c i),
          pay3K_eq owner v B knap sel ω (hcost _ hcC) hV hB i (c i), hVeq,
          WmK_update owner v B knap ω hkd (hcost c hcC) hωi hci'f]
        apply div_le_div_of_nonneg_right _ hκ.le

        set S' := sel ω (Function.update c i ci')
        have hS'adm := hsel ω (Function.update c i ci') hcC' hV'
        rw [hVeq] at hS'adm
        have hopt := (hsel ω c hcC hV).2.2 S' hS'adm.1 hS'adm.2.1
        have e1 : totalCost owner (Function.update c i ci') (S' \ G owner i) =
            totalCost owner c (S' \ G owner i) := by
          apply totalCost_update_of_disj owner (hcost c hcC) hci'f
          ext e; simp
        rw [e1]
        rw [totalCost_sdiff_G owner (hcost c hcC) i S',
          totalCost_sdiff_G owner (hcost c hcC) i (sel ω c)] at hopt
        nlinarith [hopt]
      · have hV' : ¬ 0 < knap ω (Function.update c i ci') := by rw [hVeq]; exact hV
        have h1 : (mech3K owner v B knap sel ω).alloc c ∩ G owner i = ∅ := by simp [mech3K, if_neg hV]
        have h2 : (mech3K owner v B knap sel ω).alloc (Function.update c i ci') ∩ G owner i = ∅ := by
          simp [mech3K, if_neg hV']
        have hu1 : (mech3K owner v B knap sel ω).utility owner i (c i) (Function.update c i ci') = 0 := by
          unfold DetMech.utility
          rw [h2, (hcost c hcC i).2.1, hnpt _ hcC' i h2]
          simp
        rw [hu1, hutil0 c hcC i h1]
  ·
    intro c hcC
    show ∑ i, pay3K owner v B knap sel ω c i ≤ B
    by_cases hV : 0 < knap ω c
    · have hκ : 0 < 1 / 2 * knap ω c / B := by positivity
      set κ := 1 / 2 * knap ω c / B with hκdef
      set S := sel ω c
      have hSadm := hsel ω c hcC hV
      have hb : ∀ i, pay3K owner v B knap sel ω c i ≤ (v S - v (S \ G owner i)) / κ := by
        intro i
        unfold pay3K
        rw [if_pos hV]
        have hge : v (S \ G owner i) - κ * totalCost owner c (S \ G owner i) ≤ WmK owner v B knap ω c i := by
          unfold WmK
          apply le_fmax (f := fun T => v T - 1 / 2 * knap ω c / B * totalCost owner c T)
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.sdiff_subset_sdiff hSadm.1 le_rfl,
            (hmono _ _ Finset.sdiff_subset).trans hSadm.2.1⟩
        rw [totalCost_sdiff_G owner (hcost c hcC) i S]
        have : c i (S ∩ G owner i) + (v S - κ * (totalCost owner c (S \ G owner i) + c i (S ∩ G owner i))
            - WmK owner v B knap ω c i) / κ
            = (v S - κ * totalCost owner c (S \ G owner i) - WmK owner v B knap ω c i) / κ := by
          field_simp; ring
        rw [this]
        apply div_le_div_of_nonneg_right _ hκ.le
        linarith
      calc ∑ i, pay3K owner v B knap sel ω c i ≤ ∑ i, (v S - v (S \ G owner i)) / κ :=
            Finset.sum_le_sum (fun i _ => hb i)
        _ = (∑ i, (v S - v (S \ G owner i))) / κ := by rw [Finset.sum_div]
        _ ≤ v S / κ := by
            apply div_le_div_of_nonneg_right _ hκ.le
            exact MultidimBFM.claim_4_1 v hv hxos S owner
        _ ≤ (1 / 2 * knap ω c) / κ :=
            div_le_div_of_nonneg_right hSadm.2.1 hκ.le
        _ = B := by rw [hκdef]; field_simp
    · simp only [pay3K, if_neg hV, Finset.sum_const_zero]
      exact hB.le

end step3

section valueboundK
variable {n k : ℕ} (owner : Fin n → Fin k)

theorem value_boundK (hk : 0 < k) (C : Fin k → Set (CostFn n)) (hC : IsCostClass owner C)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hsub : IsSubadditive v)
    (hmono : IsMonotone v) (B : ℝ) (hB : 0 < B)
    (γ : ℝ) (hγ : 1 ≤ γ) (knap : Split k → Profile n k → ℝ)
    (hknap : IsKnapApprox owner C v B γ knap)
    (sel : Split k → Profile n k → Finset (Fin n)) (hsel : IsXOSGenApxSel owner C v B (1 / 2) knap sel)
    (c : Profile n k) (hcC : InClass C c) :
    (2 ^ k / 8 : ℝ) * ((optBench owner v B c - optSecond owner v B c) / (16 * γ) - optSecond owner v B c) ≤
      ∑ ω : Split k, v (if 0 < knap ω c then sel ω c else ∅) := by
  classical
  have hcf : ∀ i, IsCostFn owner i (c i) := fun i => hC i _ (hcC i)
  have hcost0 : totalCost owner c ∅ = 0 := by
    unfold totalCost; simp [(hcf _).2.1]

  obtain ⟨istar, -, histar⟩ := Finset.exists_max_image (univ : Finset (Fin k))
    (fun i => optI owner v B c i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  set opt2 := optSecond owner v B c with hopt2
  have hoptI_nn : ∀ i, 0 ≤ optI owner v B c i := by
    intro i; unfold optI
    have := le_fmax (f := v) (F := (G owner i).powerset.filter (fun S => totalCost owner c S ≤ B))
      (a := ∅) (by simp [hcost0, hB.le])
    rw [hv.1] at this; exact this
  have hopt2_nn : 0 ≤ opt2 := by
    rw [hopt2]; unfold optSecond fmax
    split_ifs with h
    · obtain ⟨p, hp⟩ := h
      exact le_trans (le_min (hoptI_nn p.1) (hoptI_nn p.2))
        (Finset.le_sup' (fun p : Fin k × Fin k => min (optI owner v B c p.1) (optI owner v B c p.2)) hp)
    · exact le_rfl
  have hle_opt2 : ∀ i, i ≠ istar → optI owner v B c i ≤ opt2 := by
    intro i hi
    have hmem : (i, istar) ∈ (univ.offDiag : Finset (Fin k × Fin k)) := by simp [hi]
    have := le_fmax (f := fun p : Fin k × Fin k => min (optI owner v B c p.1) (optI owner v B c p.2))
      hmem
    simp only at this
    rw [min_eq_left (histar i (Finset.mem_univ _))] at this
    exact this
  have hval_le : ∀ i, i ≠ istar → ∀ T, T ⊆ G owner i → totalCost owner c T ≤ B → v T ≤ opt2 := by
    intro i hi T hT hTc
    refine le_trans ?_ (hle_opt2 i hi)
    unfold optI
    exact le_fmax (f := v) (by simp [hT, hTc])

  have hvm1 : ∀ T, T ∩ G owner istar = ∅ → totalCost owner c T ≤ B →
      v T - opt2 ≤ vMinusOne owner v T := by
    intro T hT hTc
    unfold vMinusOne
    apply le_fmin ⟨istar, Finset.mem_univ _⟩
    intro i _
    by_cases hi : i = istar
    · subst hi
      have : T \ G owner i = T := by
        rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_iff_inter_eq_empty]
        exact hT
      rw [this]; linarith
    · have h1 : v T ≤ v (T \ G owner i) + v (T ∩ G owner i) := by
        have := hsub (T \ G owner i) (T ∩ G owner i)
        rwa [Finset.sdiff_union_inter] at this
      have h2 := hval_le i hi (T ∩ G owner i) Finset.inter_subset_right
        ((totalCost_mono owner hcf Finset.inter_subset_left).trans hTc)
      linarith

  set OPT := optBench owner v B c with hOPT
  obtain ⟨Ostar, hOstar, hOstarv⟩ := exists_fmax (f := vMinusOne owner v)
    (F := univ.filter (fun S => totalCost owner c S ≤ B)) ⟨∅, by simp [hcost0, hB.le]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hOstar
  set O := Ostar \ G owner istar with hOdef
  have hO : O ∩ G owner istar = ∅ := by ext e; simp [O]
  have hOc : totalCost owner c O ≤ B := (totalCost_mono owner hcf Finset.sdiff_subset).trans hOstar
  have hvO : OPT ≤ v O := by
    rw [hOPT]; unfold optBench; rw [← hOstarv]
    unfold vMinusOne
    exact fmin_le (f := fun i => v (Ostar \ G owner i)) (Finset.mem_univ istar)
  have hvm1O : OPT - opt2 ≤ vMinusOne owner v O := by
    have := hvm1 O hO hOc; linarith

  set E : Split k → Prop := fun ω =>
      (vMinusOne owner v O / 4 ≤ v (O ∩ U2 owner ω) ∧ vMinusOne owner v O / 4 ≤ v (O ∩ U1 owner ω)) ∧
      vStar owner v B c (U1 owner ω \ G owner istar) ≤ vStar owner v B c (U2 owner ω \ G owner istar)
      ∧ ω istar = true
  have hcount : 2 ^ k ≤ 8 * (univ.filter E).card :=
    good_count owner hk v hv hsub hmono B c istar O hO
  set X := (OPT - opt2) / (16 * γ) - opt2 with hX
  have hγpos : 0 < γ := by linarith

  have hgood : ∀ ω, E ω → X ≤ v ((if 0 < knap ω c then sel ω c else ∅)) := by
    intro ω hE
    obtain ⟨hΓ, hV12, hωi⟩ := hE
    set V1 := xosGenV1 owner v B c ω with hV1def
    have hU1 : U1 owner ω \ G owner istar = U1 owner ω := by
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_iff_inter_eq_empty]
      exact U1_inter_G_of_true owner ω hωi
    have hV1O : v (O ∩ U1 owner ω) ≤ V1 := by
      rw [hV1def]; unfold xosGenV1 vStar
      apply le_fmax (f := v)
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right,
        (totalCost_mono owner hcf Finset.inter_subset_left).trans hOc⟩
    have hV1lb : (OPT - opt2) / 4 ≤ V1 := by linarith [hΓ.2]
    have hstep : V1 / (4 * γ) - opt2 ≤ v ((if 0 < knap ω c then sel ω c else ∅)) := by
      obtain ⟨hKlo, hKhi⟩ := hknap.1 ω c hcC
      rw [← hV1def] at hKlo hKhi
      set K := knap ω c with hKdef
      split_ifs with hV
      ·
        obtain ⟨T2, hT2mem, hT2v⟩ := exists_fmax (f := v)
          (F := (U2 owner ω \ G owner istar).powerset.filter (fun S => totalCost owner c S ≤ B))
          ⟨∅, by simp [hcost0, hB.le]⟩
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT2mem
        have hT2V : V1 ≤ v T2 := by
          rw [hT2v]
          have := hV12; unfold vStar at this; rw [hU1] at this
          exact this
        have hT2G : T2 ∩ G owner istar = ∅ := by
          ext e; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro he; exact (Finset.mem_sdiff.mp (hT2mem.1 he)).2
        have hvm1T2 := hvm1 T2 hT2G hT2mem.2
        have hθ : fmax T2 (fun e => v {e}) ≤ opt2 := by
          apply fmax_le' hopt2_nn
          intro e he
          have hne : owner e ≠ istar := by
            intro h
            have : e ∈ T2 ∩ G owner istar := by simp [G, he, h]
            rw [hT2G] at this; exact Finset.notMem_empty e this
          apply hval_le (owner e) hne {e}
          · intro x hx; rw [Finset.mem_singleton] at hx; subst hx; simp [G]
          · exact (totalCost_mono owner hcf (Finset.singleton_subset_iff.mpr he)).trans hT2mem.2
        obtain ⟨T, hTsub, hTc, hTlt, hTle⟩ := MultidimBFM.lemma_4_5 hk owner c hcf B v hv.1 hv.2 hsub
          (1 / 2 * K) (by positivity) T2 (Or.inl (by positivity)) hT2mem.2
        have hlow : 1 / 2 * K - opt2 < v T := by
          refine lt_of_le_of_lt (le_min ?_ ?_) hTlt
          · linarith
          · linarith
        have hadm := (hsel ω c hcC hV).2.2 T
          (hTsub.trans (hT2mem.1.trans Finset.sdiff_subset)) hTle
        have hκ : 0 ≤ 1 / 2 * K / B := by positivity
        have hcS := totalCost_nonneg owner hcf (sel ω c)
        have h1 : 1 / 2 * K / B * totalCost owner c T ≤ 1 / 2 * K / B * (B / 2) :=
          mul_le_mul_of_nonneg_left hTc hκ
        have h2 : 1 / 2 * K / B * (B / 2) = K / 4 := by field_simp; ring
        have h3 : 0 ≤ 1 / 2 * K / B * totalCost owner c (sel ω c) := mul_nonneg hκ hcS
        have h4 : V1 / (4 * γ) ≤ K / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have := (div_le_iff₀ hγpos).mp hKlo
          nlinarith
        linarith
      · push Not at hV
        have : V1 / γ ≤ 0 := hKlo.trans hV
        have : V1 / (4 * γ) ≤ 0 := by
          rw [show V1 / (4 * γ) = (V1 / γ) / 4 by field_simp]; linarith
        rw [hv.1]; linarith
    have h5 : (OPT - opt2) / (16 * γ) ≤ V1 / (4 * γ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith

  have hsum_true : (2 ^ k / 8 : ℝ) * X ≤ ∑ ω : Split k, v ((if 0 < knap ω c then sel ω c else ∅)) := by
    have hcountR : (2 ^ k : ℝ) ≤ 8 * ((univ.filter E).card : ℝ) := by exact_mod_cast hcount
    by_cases hX0 : 0 ≤ X
    · calc (2 ^ k / 8 : ℝ) * X ≤ ((univ.filter E).card : ℝ) * X := by
            apply mul_le_mul_of_nonneg_right _ hX0; linarith
        _ = ∑ ω ∈ univ.filter E, X := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ univ.filter E, v ((if 0 < knap ω c then sel ω c else ∅)) := by
            apply Finset.sum_le_sum; intro ω hω
            exact hgood ω (Finset.mem_filter.mp hω).2
        _ ≤ ∑ ω : Split k, v ((if 0 < knap ω c then sel ω c else ∅)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun ω _ _ => hv.2 _)
    · push Not at hX0
      have : (2 ^ k / 8 : ℝ) * X ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos (by positivity) hX0.le
      exact this.trans (Finset.sum_nonneg (fun ω _ => hv.2 _))
  exact hsum_true

end valueboundK

end T511Aux

namespace T511Aux
open MultidimBFM

theorem expValue_splitK {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (knap : Split k → Profile n k → ℝ)
    (sel : Split k → Profile n k → Finset (Fin n)) (apx : Fin k → CostFn n → ℝ)
    (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)) (m2sel : Fin k → ℝ → CostFn n → Fin n)
    (p : ℝ) (pay : Split k × Bool × (Split k × Bool) → Profile n k → Fin k → ℝ)
    (c : Profile n k) :
    (FinMixMech.ofRules (xosGenCDemdProb p) (xosGenApxAlloc owner v B knap sel apx m1sel m2sel)
        pay).expValue v c =
      p / 2 ^ k * ∑ ω : Split k, v (if 0 < knap ω c then sel ω c else ∅) +
      (1 - p) / (2 ^ k * 2) *
        ∑ y : Split k × Bool, v ((cdemdMech owner v B apx m1sel m2sel y).alloc c) := by
  unfold FinMixMech.expValue FinMixMech.ofRules xosGenCDemdProb coinProb halfSplitProb
  simp only [xosGenApxAlloc]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (f := fun x : Bool × (Split k × Bool) => _),
    Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  rw [Finset.sum_add_distrib]
  have hk2 : (0 : ℝ) < 2 ^ k := by positivity
  have e1 : ∀ ω : Split k, ∑ y : Split k × Bool,
      1 / 2 ^ k * p * (1 / 2 ^ k * (1 / 2)) *
        v (if 0 < knap ω c then sel ω c else ∅) =
      p / 2 ^ k * v (if 0 < knap ω c then sel ω c else ∅) := by
    intro ω
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_split, Fintype.card_bool,
      nsmul_eq_mul]
    push_cast
    field_simp
  have e2 : ∑ ω : Split k, ∑ y : Split k × Bool,
      1 / 2 ^ k * (1 - p) * (1 / 2 ^ k * (1 / 2)) *
        v ((cdemdMech owner v B apx m1sel m2sel y).alloc c) =
      (1 - p) / (2 ^ k * 2) *
        ∑ y : Split k × Bool, v ((cdemdMech owner v B apx m1sel m2sel y).alloc c) := by
    rw [Finset.sum_const, Finset.card_univ, card_split, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl (fun ω _ => e1 ω), ← Finset.mul_sum, e2]

noncomputable def payK {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (knap : Split k → Profile n k → ℝ) (sel : Split k → Profile n k → Finset (Fin n))
    (apx : Fin k → CostFn n → ℝ)
    (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)) (m2sel : Fin k → ℝ → CostFn n → Fin n) :
    Split k × Bool × (Split k × Bool) → Profile n k → Fin k → ℝ :=
  fun x c i => if x.2.1 then pay3K owner v B knap sel x.1 c i
    else (cdemdMech owner v B apx m1sel m2sel x.2.2).pay c i

theorem conjK (γ : ℝ) (hγ : 1 ≤ γ) {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k)
    (C : Fin k → Set (CostFn n)) (hC : IsCostClass owner C)
    (hsupC : ∀ i, ∀ ci ∈ C i, IsSuperadditive ci)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v) (hmono : IsMonotone v)
    (B : ℝ) (hB : 0 < B)
    (knap : Split k → Profile n k → ℝ) (hknap : IsKnapApprox owner C v B γ knap)
    (sel : Split k → Profile n k → Finset (Fin n)) (hsel : IsXOSGenApxSel owner C v B (1 / 2) knap sel)
    (apx : Fin k → CostFn n → ℝ) (hapx : IsOptApprox owner C v B γ apx)
    (m1sel : Fin k → ℝ → CostFn n → Finset (Fin n)) (hm1 : IsM1Sel owner C v B m1sel)
    (m2sel : Fin k → ℝ → CostFn n → Fin n) (hm2 : IsM2Sel owner C v m2sel) :
    (FinMixMech.ofRules (xosGenCDemdProb (2 / (3 + 16 * γ)))
        (xosGenApxAlloc owner v B knap sel apx m1sel m2sel)
        (payK owner v B knap sel apx m1sel m2sel)).IsUniversallyBF owner C B ∧
    ∀ c, InClass C c →
      1 / (64 * γ * (3 + 16 * γ)) * optBench owner v B c ≤
        (FinMixMech.ofRules (xosGenCDemdProb (2 / (3 + 16 * γ)))
          (xosGenApxAlloc owner v B knap sel apx m1sel m2sel)
          (payK owner v B knap sel apx m1sel m2sel)).expValue v c := by
  have hden : 0 < 3 + 16 * γ := by linarith
  have hγpos : 0 < γ := by linarith
  set p : ℝ := 2 / (3 + 16 * γ) with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hden]; linarith
  have hsub : IsSubadditive v := xos_subadditive hxos hmono
  have hdist : IsDistribution (xosGenCDemdProb (k := k) p) := by
    constructor
    · intro x
      unfold xosGenCDemdProb coinProb halfSplitProb
      apply mul_nonneg
      · apply mul_nonneg (by positivity)
        split_ifs
        · exact hp0
        · linarith
      · positivity
    · unfold xosGenCDemdProb coinProb halfSplitProb
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type (f := fun x : Bool × (Split k × Bool) => _),
        Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, card_split, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      field_simp
      ring
  refine ⟨⟨hdist, ?_⟩, ?_⟩
  · rintro ⟨ω, b, y⟩ _
    cases b
    · exact cdemd_isBF owner C v B apx m1sel m2sel hC hv hB hm1 hm2 y
    · exact mech3K_isBF owner v B knap sel ω hknap.2 hC hv hxos hmono hB hsel
  · intro c hc
    rw [expValue_splitK]
    have h3 := value_boundK owner hk C hC v hv hsub hmono B hB γ hγ knap hknap sel hsel c hc
    have h4 := cdemd_value_sum owner C v B apx m1sel m2sel hk hC hv hsub hB hm1 hm2 γ hγ hapx
      hsupC c hc
    set S3 := ∑ ω : Split k, v (if 0 < knap ω c then sel ω c else ∅)
    set SC := ∑ y : Split k × Bool, v ((cdemdMech owner v B apx m1sel m2sel y).alloc c)
    set OPT := optBench owner v B c
    set o2 := optSecond owner v B c
    have hk2 : (0 : ℝ) < 2 ^ k := by positivity
    have m1 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ p / 2 ^ k by positivity)
    have m2 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (1 - p) / (2 ^ k * 2) by
      apply div_nonneg (by linarith) (by positivity))
    have e1 : p / 2 ^ k * ((2 ^ k / 8 : ℝ) * ((OPT - o2) / (16 * γ) - o2)) =
        p / 8 * ((OPT - o2) / (16 * γ) - o2) := by field_simp
    have e2 : (1 - p) / (2 ^ k * 2) * ((2 ^ k / 4 : ℝ) * (o2 / (8 * γ))) =
        (1 - p) * o2 / (64 * γ) := by field_simp; ring
    have e3 : p / 8 * ((OPT - o2) / (16 * γ) - o2) + (1 - p) * o2 / (64 * γ) =
        1 / (64 * γ * (3 + 16 * γ)) * OPT := by
      rw [hp]; field_simp; ring
    linarith

end T511Aux



open Finset MultidimBFM

namespace T511K

variable {n k : ℕ} (owner : Fin n → Fin k)

theorem tc_super (c : Profile n k) (hsup : ∀ i, IsSuperadditive (c i)) (S T : Finset (Fin n))
    (hST : Disjoint S T) :
    totalCost owner c S + totalCost owner c T ≤ totalCost owner c (S ∪ T) := by
  unfold totalCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.union_inter_distrib_right]
  exact hsup i _ _ (Finset.disjoint_of_subset_left Finset.inter_subset_left
    (Finset.disjoint_of_subset_right Finset.inter_subset_left hST))

theorem split_of_reject (c : Profile n k) (hsup : ∀ i, IsSuperadditive (c i))
    (v : Finset (Fin n) → ℝ) (hxos : CompDesignBFM.IsXOS v) (hmono : IsMonotone v)
    (B κ Val : ℝ) (A S X : Finset (Fin n)) (e : Fin n)
    (hS : IsCDemandMax owner v c A κ Val S) (hXS : X ⊆ S) (heS : e ∈ S) (heX : e ∉ X)
    (hrej : B < totalCost owner c (insert e X)) (hκ : 0 < κ) :
    κ * B < v X + v {e} := by
  classical
  obtain ⟨hSA, hSv, hSmax⟩ := hS
  set Y := insert e X with hY
  have hYS : Y ⊆ S := Finset.insert_subset heS hXS
  obtain ⟨I, hI⟩ := hxos
  obtain ⟨⟨a, haI, haS⟩, -⟩ := hI S
  have hle : ∀ Z, ∑ i ∈ Z, a i ≤ v Z := fun Z => (hI Z).2 ⟨a, haI, rfl⟩
  have hc1 := hSmax (S \ Y) (Finset.sdiff_subset.trans hSA) ((hmono _ _ Finset.sdiff_subset).trans hSv)
  have hsplit : totalCost owner c Y + totalCost owner c (S \ Y) ≤ totalCost owner c S := by
    have := tc_super owner c hsup Y (S \ Y) Finset.disjoint_sdiff
    rwa [Finset.union_sdiff_of_subset hYS] at this
  have hsum : ∑ i ∈ S, a i = ∑ i ∈ Y, a i + ∑ i ∈ S \ Y, a i := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hYS]
  have hYa : ∑ i ∈ Y, a i = ∑ i ∈ X, a i + a e := by
    rw [hY, Finset.sum_insert heX]; ring
  have hkey : κ * totalCost owner c Y ≤ ∑ i ∈ Y, a i := by
    have := hle (S \ Y); nlinarith
  have hXv := hle X
  have hev : a e ≤ v {e} := by have := hle {e}; simpa using this
  have hκB : κ * B < κ * totalCost owner c Y := mul_lt_mul_of_pos_left hrej hκ
  linarith

end T511K



open Finset MultidimBFM

namespace T511K

variable {n k : ℕ} (owner : Fin n → Fin k)

theorem tc_nonneg' (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i)) (S : Finset (Fin n)) :
    0 ≤ totalCost owner c S := by
  unfold totalCost
  refine Finset.sum_nonneg fun i _ => ?_
  have h := (hc i).2.2 ∅ (S ∩ G owner i) (Finset.empty_subset _)
  rw [(hc i).2.1] at h; exact h

theorem cheap_sweep (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i))
    (v : Finset (Fin n) → ℝ) (B δ w : ℝ) (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (A S Z : Finset (Fin n)) (hZA : Z ⊆ A) (hZc : totalCost owner c Z ≤ B / 2) (hvpos : 0 < v Z)
    (hZw : v Z ≤ w) (hwZ : w ≤ (1 + δ) * v Z)
    (hS : IsCDemandMax owner v c A (2 * δ * w / B) w S) :
    totalCost owner c S ≤ B ∧ (1 - δ * (1 + δ)) * v Z ≤ v S := by
  obtain ⟨hSA, hSv, hSmax⟩ := hS
  have h1 := hSmax Z hZA hZw
  have hκB : 2 * δ * w / B * B = 2 * δ * w := by field_simp
  have hvZ : 0 ≤ v Z := by nlinarith
  have hw0 : 0 ≤ w := le_trans hvZ hZw
  have hκ0 : 0 ≤ 2 * δ * w / B := by positivity
  have hZc' : 2 * δ * w / B * totalCost owner c Z ≤ δ * w := by
    have := mul_le_mul_of_nonneg_left hZc hκ0
    calc 2 * δ * w / B * totalCost owner c Z ≤ 2 * δ * w / B * (B / 2) := this
      _ = δ * w := by field_simp
  have hcS := tc_nonneg' owner c hc S
  have hobj : v Z - δ * w ≤ v S - 2 * δ * w / B * totalCost owner c S := by linarith
  have hkey : (1 - δ) * w ≤ v Z := by nlinarith
  refine ⟨?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have hwp : 0 < w := lt_of_lt_of_le hvpos hZw
    have h := mul_lt_mul_of_pos_left hcon (show 0 < 2 * δ * w / B by positivity)
    rw [hκB] at h; nlinarith
  · have : 0 ≤ 2 * δ * w / B * totalCost owner c S := mul_nonneg hκ0 hcS
    nlinarith

end T511K

namespace T511K

theorem prefix_hit {n : ℕ} (a : Fin n → ℝ) (r t base : ℝ) (T : Finset (Fin n))
    (hsmall : ∀ e ∈ T, 0 ≤ a e ∧ a e < r) (hlo : base < t) (hhi : t ≤ base + ∑ e ∈ T, a e) :
    ∃ T' ⊆ T, t ≤ base + ∑ e ∈ T', a e ∧ base + ∑ e ∈ T', a e < t + r := by
  classical
  induction T using Finset.induction_on with
  | empty => simp at hhi; linarith
  | insert e T heT ih =>
    rw [Finset.sum_insert heT] at hhi
    by_cases h : t ≤ base + ∑ x ∈ T, a x
    · obtain ⟨T', hT', h1, h2⟩ := ih (fun x hx => hsmall x (Finset.mem_insert_of_mem hx)) h
      exact ⟨T', hT'.trans (Finset.subset_insert _ _), h1, h2⟩
    · push Not at h
      refine ⟨insert e T, subset_refl _, ?_, ?_⟩
      · rw [Finset.sum_insert heT]; linarith
      · rw [Finset.sum_insert heT]
        have := (hsmall e (Finset.mem_insert_self e T)).2
        linarith

variable {n k : ℕ} (owner : Fin n → Fin k)

theorem cheap_half_split (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i))
    (hsup : ∀ i, IsSuperadditive (c i))
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (hmono : IsMonotone v) (B : ℝ) (hB : 0 ≤ B) (A : Finset (Fin n)) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ Z ⊆ A, totalCost owner c Z ≤ B ∧ (1 / 2 - ρ) * vStar owner v B c A ≤ v Z ∧
      ((Z.card : ℝ) * ρ ≤ 1 ∨ totalCost owner c Z ≤ B / 2) := by
  classical
  have tc_empty : totalCost owner c ∅ = 0 := by
    unfold totalCost
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.empty_inter]; exact (hc i).2.1
  have hne : (A.powerset.filter (fun T => totalCost owner c T ≤ B)).Nonempty :=
    ⟨∅, by simp [tc_empty, hB]⟩
  have hmax : ∃ O ∈ A.powerset.filter (fun T => totalCost owner c T ≤ B),
      v O = fmax (A.powerset.filter (fun T => totalCost owner c T ≤ B)) v := by
    unfold fmax; rw [dif_pos hne]
    obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup' hne v
    exact ⟨a, ha, h.symm⟩
  obtain ⟨O, hO, hOv⟩ := hmax
  rw [Finset.mem_filter, Finset.mem_powerset] at hO
  have hvs : vStar owner v B c A = v O := by unfold vStar; exact hOv.symm
  rw [hvs]
  set OPT := v O with hOPT
  have hmonoC : ∀ S T, S ⊆ T → totalCost owner c S ≤ totalCost owner c T := fun S T h =>
    T511Aux.totalCost_mono owner hc h
  by_cases hpos : OPT ≤ 0
  · refine ⟨∅, Finset.empty_subset _, by rw [tc_empty]; exact hB, ?_, Or.inl (by simp)⟩
    have : OPT = 0 := le_antisymm hpos (hv.2 O)
    rw [this, hv.1]; simp
  push Not at hpos
  obtain ⟨I, hI⟩ := hxos
  obtain ⟨⟨a, haI, haO⟩, -⟩ := hI O
  have hle : ∀ Z, ∑ i ∈ Z, a i ≤ v Z := fun Z => (hI Z).2 ⟨a, haI, rfl⟩
  simp only at haO
  have hnn : ∀ e ∈ O, 0 ≤ a e := by
    intro e he
    have h1 := hle (O.erase e)
    have h2 := hmono _ _ (Finset.erase_subset e O)
    have h3 : ∑ i ∈ O, a i = a e + ∑ i ∈ O.erase e, a i := (Finset.add_sum_erase O a he).symm
    linarith
  set G := O.filter (fun e => ρ * OPT ≤ a e) with hG
  have hGO : G ⊆ O := Finset.filter_subset _ _
  have hsumG : ∑ e ∈ G, a e ≤ OPT := by
    rw [hOPT, ← haO]
    exact Finset.sum_le_sum_of_subset_of_nonneg hGO (fun e he _ => hnn e he)
  have hcardG : (G.card : ℝ) * ρ ≤ 1 := by
    have : (G.card : ℝ) * (ρ * OPT) ≤ ∑ e ∈ G, a e := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun e he => (Finset.mem_filter.mp he).2)
    have h2 : (G.card : ℝ) * ρ * OPT ≤ 1 * OPT := by nlinarith
    exact le_of_mul_le_mul_right h2 hpos
  by_cases hbig : (1 / 2 - ρ) * OPT ≤ ∑ e ∈ G, a e
  · exact ⟨G, hGO.trans hO.1, (hmonoC _ _ hGO).trans hO.2, hbig.trans (hle G), Or.inl hcardG⟩
  push Not at hbig

  have htot : ∑ e ∈ G, a e + ∑ e ∈ O \ G, a e = OPT := by
    rw [hOPT, ← haO, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hGO]
  obtain ⟨T', hT', h1, h2⟩ := prefix_hit a (ρ * OPT) ((1 / 2 - ρ) * OPT) (∑ e ∈ G, a e) (O \ G)
    (fun e he => by
      obtain ⟨heO, heG⟩ := Finset.mem_sdiff.mp he
      refine ⟨hnn e heO, ?_⟩
      by_contra hh; push Not at hh
      exact heG (Finset.mem_filter.mpr ⟨heO, hh⟩)) hbig (by nlinarith)
  set X := G ∪ T' with hX
  have hdisj : Disjoint G T' := Finset.disjoint_of_subset_right hT' Finset.disjoint_sdiff
  have hXO : X ⊆ O := Finset.union_subset hGO (hT'.trans Finset.sdiff_subset)
  have hXa : ∑ e ∈ X, a e = ∑ e ∈ G, a e + ∑ e ∈ T', a e := Finset.sum_union hdisj
  set Y := O \ X with hY
  have hYa : ∑ e ∈ Y, a e = OPT - ∑ e ∈ X, a e := by
    have := Finset.sum_union (Finset.disjoint_sdiff (s := X) (t := O)) (f := a)
    rw [Finset.union_sdiff_of_subset hXO] at this
    rw [hOPT, ← haO, this]; ring
  have hcXY : totalCost owner c X + totalCost owner c Y ≤ B := by
    have := tc_super owner c hsup X Y Finset.disjoint_sdiff
    rw [hY, Finset.union_sdiff_of_subset hXO] at this
    linarith [hO.2]
  have hcX := tc_nonneg' owner c hc X
  have hcY := tc_nonneg' owner c hc Y
  by_cases hXc : totalCost owner c X ≤ B / 2
  · refine ⟨X, hXO.trans hO.1, (hmonoC _ _ hXO).trans hO.2, ?_, Or.inr hXc⟩
    have := hle X; linarith
  · refine ⟨Y, Finset.sdiff_subset.trans hO.1, (hmonoC _ _ Finset.sdiff_subset).trans hO.2, ?_,
      Or.inr (by linarith)⟩
    have := hle Y
    nlinarith

end T511K


def MBFM511_C1_marker : ℕ := 0


