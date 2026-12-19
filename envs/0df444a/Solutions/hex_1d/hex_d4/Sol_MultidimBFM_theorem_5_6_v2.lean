-- Prove2me | solution 1 for MultidimBFM.theorem_5_6_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:37:19.615103+00:00
-- url     : https://prove2.me/submissions/ba35605d-aee9-4611-a8cc-3c3e4a128868

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_c8.hex_95.Def_MultidimBFM_XOSGen
import Theorems.hex_3c.hex_e7.Thm_MultidimBFM_claim_4_1
import Theorems.hex_55.hex_a7.Thm_MultidimBFM_lemma_4_5
import Theorems.hex_1f.hex_1d.Thm_MultidimBFM_theorem_5_2
import Theorems.hex_ca.hex_1c.Thm_MultidimBFM_corollary_5_3

open Finset

namespace T56Aux
open MultidimBFM

/-! ## Basic facts about `fmax`, costs and valuations -/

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

/-- `c(S) = c(S − G_i) + c_i(S ∩ G_i)`. -/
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

/-- Costs of sets avoiding `G_i` do not depend on player `i`'s report. -/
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

/-- XOS + monotone ⇒ subadditive. -/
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

/-! ## Step 3 of XOS-Gen with VCG payments is budget feasible -/

section step3
variable {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
  (sel : Split k → Profile n k → Finset (Fin n)) (ω : Split k)

/-- The VCG competitor value with player `i` excluded. -/
noncomputable def Wm (c : Profile n k) (i : Fin k) : ℝ :=
  fmax (((U2 owner ω) \ G owner i).powerset.filter
      (fun T => v T ≤ 1 / 2 * xosGenV1 owner v B c ω))
    (fun T => v T - 1 / 2 * xosGenV1 owner v B c ω / B * totalCost owner c T)

/-- VCG payments of step 3. -/
noncomputable def pay3 (c : Profile n k) (i : Fin k) : ℝ :=
  if 0 < xosGenV1 owner v B c ω then
    c i (sel ω c ∩ G owner i) +
      (v (sel ω c) - 1 / 2 * xosGenV1 owner v B c ω / B * totalCost owner c (sel ω c)
        - Wm owner v B ω c i) / (1 / 2 * xosGenV1 owner v B c ω / B)
  else 0

/-- The deterministic mechanism of the `coin = true` branch. -/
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

/-- `V₁` does not depend on the reports of players in `N₂`. -/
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

/-- The `κ`-objective of the chosen set dominates the excluded-player competitor. -/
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

/-- Player-`i` utility in step 3, rewritten through `c(S) = c(S − G_i) + c_i(S ∩ G_i)`. -/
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
  -- NPT
  have hnpt : (mech3 owner v B sel ω).IsNPT owner C := by
    intro d hdC i h
    exact pay3_npt owner v B sel ω hv hmono (hcost d hdC) hsel hdC hB i h
  have hutil0 : ∀ d, InClass C d → ∀ i, (mech3 owner v B sel ω).alloc d ∩ G owner i = ∅ →
      (mech3 owner v B sel ω).utility owner i (d i) d = 0 := by
    intro d hdC i h
    unfold DetMech.utility
    rw [h, (hcost d hdC i).2.1, hnpt d hdC i h]
    simp
  -- IR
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
  · -- truthfulness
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
        -- the deviation outcome is admissible at the true profile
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
  · -- budget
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

/-! ## Counting with involutions and the random-partitioning lemma (monotone case) -/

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

/-- Players with index `< j`, restricted to `S`. -/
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
  -- the prefix argument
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
  -- the involution flipping the players of index `< j`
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

/-- The good-event count: `2^k ≤ 8 · #E`. -/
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
    (sel2 : Profile n k → Fin k × Finset (Fin n)) (hsel2 : IsSecondOptSel owner C v B sel2)
    (c : Profile n k) (hcC : InClass C c) (pay : Split k × Bool → Profile n k → Fin k → ℝ) :
    optBench owner v B c / 145 ≤
      (FinMixMech.ofRules (coinProb (128 / 145)) (xosGenAlloc owner v B sel sel2) pay).expValue v c := by
  classical
  have hcf : ∀ i, IsCostFn owner i (c i) := fun i => hC i _ (hcC i)
  have hcost0 : totalCost owner c ∅ = 0 := by
    unfold totalCost; simp [(hcf _).2.1]
  -- the player with the largest `opt_i`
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
  -- `v_{-1}(T) ≥ v(T) − opt2` for budget-feasible `T` avoiding `G_{i*}`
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
  -- the benchmark set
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
  -- the good event
  set E : Split k → Prop := fun ω =>
      (vMinusOne owner v O / 4 ≤ v (O ∩ U2 owner ω) ∧ vMinusOne owner v O / 4 ≤ v (O ∩ U1 owner ω)) ∧
      vStar owner v B c (U1 owner ω \ G owner istar) ≤ vStar owner v B c (U2 owner ω \ G owner istar)
      ∧ ω istar = true
  have hcount : 2 ^ k ≤ 8 * (univ.filter E).card :=
    good_count owner hk v hv hsub hmono B c istar O hO
  set X := (OPT - opt2) / 16 - opt2 with hX
  -- value on the good event
  have hgood : ∀ ω, E ω → X ≤ v (xosGenAlloc owner v B sel sel2 (ω, true) c) := by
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
    have hstep : V1 / 4 - opt2 ≤ v (xosGenAlloc owner v B sel sel2 (ω, true) c) := by
      unfold xosGenAlloc
      simp only [if_true]
      split_ifs with hV
      · -- the set `T'_2`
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
  -- assemble the expectation
  have hsum_true : (2 ^ k / 8 : ℝ) * X ≤ ∑ ω : Split k, v (xosGenAlloc owner v B sel sel2 (ω, true) c) := by
    have hcountR : (2 ^ k : ℝ) ≤ 8 * ((univ.filter E).card : ℝ) := by exact_mod_cast hcount
    by_cases hX0 : 0 ≤ X
    · calc (2 ^ k / 8 : ℝ) * X ≤ ((univ.filter E).card : ℝ) * X := by
            apply mul_le_mul_of_nonneg_right _ hX0; linarith
        _ = ∑ ω ∈ univ.filter E, X := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ univ.filter E, v (xosGenAlloc owner v B sel sel2 (ω, true) c) := by
            apply Finset.sum_le_sum; intro ω hω
            exact hgood ω (Finset.mem_filter.mp hω).2
        _ ≤ ∑ ω : Split k, v (xosGenAlloc owner v B sel sel2 (ω, true) c) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun ω _ _ => hv.2 _)
    · push Not at hX0
      have : (2 ^ k / 8 : ℝ) * X ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos (by positivity) hX0.le
      exact this.trans (Finset.sum_nonneg (fun ω _ => hv.2 _))
  have h2nd : opt2 ≤ v (sel2 c).2 := by
    exact MultidimBFM.corollary_5_3 hk owner C hC v hv B hB.le sel2
      (fun d hd => ⟨(hsel2 d hd).1, (hsel2 d hd).2.1⟩) c hcC
  unfold FinMixMech.expValue FinMixMech.ofRules coinProb
  simp only
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  have hfalse : ∀ ω : Split k, xosGenAlloc owner v B sel sel2 (ω, false) c = (sel2 c).2 := by
    intro ω; simp [xosGenAlloc]
  simp only [hfalse]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card_split]
  have hk2 : (0 : ℝ) < 2 ^ k := by positivity
  -- reorganize: ∑ (1/2^k * p) * v_true = (p/2^k) * ∑ v_true
  have e1 : ∑ i : Split k, 1 / 2 ^ k * (128 / 145 : ℝ) * v (xosGenAlloc owner v B sel sel2 (i, true) c)
      = (1 / 2 ^ k * (128 / 145 : ℝ)) * ∑ i : Split k, v (xosGenAlloc owner v B sel sel2 (i, true) c) := by
    rw [Finset.mul_sum]
  rw [nsmul_eq_mul]
  push_cast
  have ea : (2 : ℝ) ^ k * (1 / 2 ^ k * (1 - 128 / 145) * v (sel2 c).2) = (17 / 145) * v (sel2 c).2 := by
    field_simp; ring
  have eb : 1 / 2 ^ k * (128 / 145 : ℝ) * ∑ i : Split k, v (xosGenAlloc owner v B sel sel2 (i, true) c)
      ≥ 1 / 2 ^ k * (128 / 145 : ℝ) * ((2 ^ k / 8 : ℝ) * X) := by
    apply mul_le_mul_of_nonneg_left hsum_true; positivity
  have ec : 1 / 2 ^ k * (128 / 145 : ℝ) * ((2 ^ k / 8 : ℝ) * X) = 16 / 145 * X := by
    field_simp; ring
  rw [ea]
  linarith [hX, h2nd]

end valuebound2

end T56Aux
open MultidimBFM T56Aux in
theorem solution {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k)
    (C : Fin k → Set (CostFn n)) (hC : IsCostClass owner C)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (hmono : IsMonotone v) (B : ℝ) (hB : 0 < B)
    (sel : Split k → Profile n k → Finset (Fin n)) (hsel : IsXOSGenSel owner C v B (1 / 2) sel)
    (sel2 : Profile n k → Fin k × Finset (Fin n)) (hsel2 : IsSecondOptSel owner C v B sel2) :
    ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
      (FinMixMech.ofRules (coinProb (128 / 145)) (xosGenAlloc owner v B sel sel2) pay).IsUniversallyBF
          owner C B ∧
      ∀ c, InClass C c →
        optBench owner v B c / 145 ≤
          (FinMixMech.ofRules (coinProb (128 / 145)) (xosGenAlloc owner v B sel sel2) pay).expValue v c := by
  classical
  have hsub : IsSubadditive v := xos_subadditive hxos hmono
  have hdist : IsDistribution (coinProb (k := k) (128 / 145)) := by
    constructor
    · intro x
      unfold coinProb
      split_ifs <;> positivity
    · unfold coinProb
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
      have : ∀ x : Split k, 1 / 2 ^ k * (128 / 145 : ℝ) + 1 / 2 ^ k * (1 - 128 / 145) = 1 / 2 ^ k := by
        intro x; ring
      rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_const, Finset.card_univ, card_split]
      simp
  refine ⟨fun x c i => if x.2 then pay3 owner v B sel x.1 c i else (secondOpt B sel2).pay c i,
    ⟨hdist, ?_⟩, ?_⟩
  · rintro ⟨ω, b⟩ _
    cases b with
    | true => exact mech3_isBF owner v B sel ω hC hv hxos hmono hB hsel
    | false => exact (MultidimBFM.theorem_5_2 hk owner C hC v hv B hB.le sel2 hsel2).1
  · intro c hcC
    exact value_bound owner hk C hC v hv hsub hmono B hB sel hsel sel2 hsel2 c hcC _
