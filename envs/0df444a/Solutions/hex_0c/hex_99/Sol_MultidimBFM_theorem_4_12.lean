-- Prove2me | solution 1 for MultidimBFM.theorem_4_12
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:19:24.038922+00:00
-- url     : https://prove2.me/submissions/f963856f-1b2e-473d-a236-19017529f4b7

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_c4.hex_b5.Def_MultidimBFM_Section4
open MultidimBFM

open Finset

private abbrev own4 : Fin 4 → Fin 4 := id
private abbrev w4 : Split 4 := ![true, true, false, false]
private noncomputable def wt4 : Fin 4 → ℝ := ![2, -1, 2, 2]
private noncomputable def v4 (S : Finset (Fin 4)) := max (0 : ℝ) (∑ i ∈ S, wt4 i)
private noncomputable def unitCost (i : Fin 4) (t : ℝ) : CostFn 4 :=
  fun S => if i ∈ S then t else 0
private noncomputable def c4 (i : Fin 4) : Set (CostFn 4) :=
  {f | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ f = unitCost i t}
private noncomputable def free4 : Profile 4 4 := fun _ _ => 0
private noncomputable def paid4 (i : Fin 4) : Profile 4 4 :=
  Function.update free4 i (unitCost i (3 / 4))

private theorem grp4 (i : Fin 4) : G own4 i = {i} := by
  ext j
  simp [G, own4]

private theorem val4 : IsValuation v4 := ⟨by simp [v4], fun _ => le_max_left _ _⟩

private theorem top4 : IsTopItem v4 0 := by
  intro i
  fin_cases i <;> norm_num [v4, wt4]

private theorem xos4 : CompDesignBFM.IsXOS v4 := by
  classical
  refine ⟨{(fun _ => 0), wt4}, fun S => ?_⟩
  constructor
  · rcases le_total 0 (∑ i ∈ S, wt4 i) with h | h
    · exact ⟨wt4, by simp, by simp [v4, max_eq_right h]⟩
    · exact ⟨fun _ => 0, by simp, by simp [v4, max_eq_left h]⟩
  · rintro _ ⟨f, hf, rfl⟩
    simp only [mem_coe, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl
    · simpa using val4.2 S
    · exact le_max_right _ _

private theorem class4 : IsCostClass own4 c4 := by
  rintro i _ ⟨t, ht, _, rfl⟩
  refine ⟨fun S => ?_, by simp [unitCost], ?_⟩
  · simp [grp4, unitCost]
  · intro S T hst
    by_cases hi : i ∈ S
    · simp [unitCost, hi, hst hi]
    · simp only [unitCost, if_neg hi]; split <;> first | exact ht | exact le_rfl

private theorem no4 : NoOverbidding own4 c4 1 := by
  rintro i _ ⟨t, _, ht, rfl⟩ e _
  unfold unitCost
  split <;> first | exact ht | norm_num

private theorem inFree : InClass c4 free4 := by
  intro i
  exact ⟨0, le_rfl, zero_le_one, by funext S; simp [free4, unitCost]⟩

private theorem inUnit (i : Fin 4) : unitCost i (3 / 4) ∈ c4 i :=
  ⟨3 / 4, by norm_num, by norm_num, rfl⟩

private theorem inPaid (i : Fin 4) : InClass c4 (paid4 i) := by
  intro j
  by_cases hj : j = i
  · subst j; simpa [paid4] using inUnit i
  · simpa [paid4, hj] using inFree j

private theorem charge4 (i : Fin 4) (S) : totalCost own4 (paid4 i) S = unitCost i (3 / 4) S := by
  rw [totalCost, sum_eq_single i]
  · rw [(class4 i _ (inPaid i i)).1 S |>.symm]
    simp [paid4]
  · intro j _ hj
    simp [paid4, hj, free4]
  · simp

private theorem select4 : ∃ sel, IsUniBFSel own4 c4 v4 1 (1 / 2) sel := by
  classical
  let t := fun w c => (1 / 2) * uniBFV1 own4 v4 1 c w
  have ex (w : Split 4) (c : Profile 4 4) : ∃ S, InClass c4 c → 0 < t w c →
      IsCDemandMax own4 v4 c (U2 own4 w) (t w c / 1) (t w c) S := by
    by_cases ht : 0 < t w c
    · let F := (U2 own4 w).powerset.filter (fun S => v4 S ≤ t w c)
      have hn : F.Nonempty := ⟨∅, mem_filter.mpr
        ⟨mem_powerset.mpr (empty_subset _), val4.1.trans_le ht.le⟩⟩
      obtain ⟨S, hS, hs⟩ := exists_max_image F
        (fun R => v4 R - t w c / 1 * totalCost own4 c R) hn
      have h := mem_filter.mp hS
      exact ⟨S, fun _ _ => ⟨mem_powerset.mp h.1, h.2,
        fun R hr hv => hs R (mem_filter.mpr ⟨mem_powerset.mpr hr, hv⟩)⟩⟩
    · exact ⟨∅, fun _ h => False.elim (ht h)⟩
  choose sel hs using ex
  exact ⟨sel, hs⟩

private theorem level4 (c : Profile 4 4) (hc : totalCost own4 c {2, 3} ≤ 1) :
    uniBFV1 own4 v4 1 c w4 = 2 := by
  have hu : U1 own4 w4 = {2, 3} := by decide
  rw [uniBFV1, hu]
  let F := ({2, 3} : Finset (Fin 4)).powerset.filter (fun S => totalCost own4 c S ≤ 1)
  have hm : ({2, 3} : Finset (Fin 4)) ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hc⟩
  rw [fmax, dif_pos (show F.Nonempty from ⟨_, hm⟩)]
  apply le_antisymm
  · apply sup'_le
    intro S hS
    have hs : S \ G own4 2 ⊆ {3} := by
      have h := mem_powerset.mp (mem_filter.mp hS).1
      rw [grp4]
      exact fun e he => (mem_insert.mp (h (mem_sdiff.mp he).1)).resolve_left
        (fun he' => (mem_sdiff.mp he).2 (mem_singleton.mpr he'))
    rw [vMinusOne, fmin, dif_pos univ_nonempty]
    refine (inf'_le _ (mem_univ 2)).trans ?_
    rcases subset_singleton_iff.mp hs with he | he <;> rw [he] <;>
      norm_num [v4, show wt4 3 = 2 by rfl]
  · refine le_trans ?_ (le_sup' (vMinusOne own4 v4) hm)
    rw [vMinusOne, fmin, dif_pos univ_nonempty]
    apply le_inf'
    intro i _
    have h : ∀ j : Fin 4, ({2,3} : Finset (Fin 4)) \ {j} = {2,3} ∨
        ({2,3} : Finset (Fin 4)) \ {j} = {2} ∨ ({2,3} : Finset (Fin 4)) \ {j} = {3} := by decide
    rw [grp4]
    rcases h i with he | he | he <;> rw [he] <;>
      norm_num [v4, show wt4 2 = 2 by rfl, show wt4 3 = 2 by rfl, show (2 : Fin 4) ≠ 3 by decide]

private theorem win4 (sel : Split 4 → Profile 4 4 → Finset (Fin 4))
    (hs : IsUniBFSel own4 c4 v4 1 (1 / 2) sel) (c : Profile 4 4) (hc : InClass c4 c)
    (h1 : totalCost own4 c {2,3} ≤ 1) (h2 : totalCost own4 c {0,1} < 1)
    (h3 : ∀ S, 0 ≤ totalCost own4 c S) :
    uniBFAlloc own4 v4 1 (1 / 2) sel 0 (w4, true) c = {0,1} := by
  have hlevel := level4 c h1
  have hx := hs w4 c hc (by rw [hlevel]; norm_num)
  have hu : U2 own4 w4 = {0,1} := by decide
  have hp : v4 {0,1} = 1 := by norm_num [v4, wt4]
  have hbig : v4 {0} = 2 := by norm_num [v4, wt4]
  have hsmall : v4 {1} = 0 := by norm_num [v4, wt4]
  rw [hlevel, hu] at hx
  obtain ⟨hsub, hb, hopt⟩ := hx
  specialize hopt {0,1} (Subset.refl _) (by rw [hp]; norm_num)
  have hpos : 0 < v4 (sel w4 c) := by linarith [h3 (sel w4 c)]
  have hcases : ∀ S : Finset (Fin 4), S ⊆ {0,1} → S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0,1} := by decide
  simp only [uniBFAlloc, if_true, hlevel, if_pos (show (0 : ℝ) < 1 / 2 * 2 by norm_num)]
  rcases hcases _ hsub with he | he | he | he
  · rw [he, val4.1] at hpos; exact (lt_irrefl _ hpos).elim
  · rw [he, hbig] at hb; norm_num at hb
  · rw [he, hsmall] at hpos; exact (lt_irrefl _ hpos).elim
  · exact he

private theorem impossible4 (p : ℝ) (hp : 0 < p) (sel : Split 4 → Profile 4 4 → Finset (Fin 4))
    (hs : IsUniBFSel own4 c4 v4 1 (1 / 2) sel)
    (pay : Split 4 × Bool → Profile 4 4 → Fin 4 → ℝ)
    (hg : (FinMixMech.ofRules (coinProb p) (uniBFAlloc own4 v4 1 (1 / 2) sel 0) pay).IsUniversallyBF
      own4 c4 1) : False := by
  let M := (FinMixMech.ofRules (coinProb p) (uniBFAlloc own4 v4 1 (1 / 2) sel 0) pay).mech (w4, true)
  have hM : M.IsBF own4 c4 1 := hg.2 (w4, true) (by simp [FinMixMech.ofRules, coinProb, hp])
  have lower (i : Fin 4) (hi : i ∈ ({0,1} : Finset (Fin 4))) : 3 / 4 ≤ M.pay free4 i := by
    have ha : M.alloc (paid4 i) = {0,1} := by
      refine win4 sel hs (paid4 i) (inPaid i) ?_ ?_ ?_
      · rw [charge4, unitCost]; split <;> norm_num
      · rw [charge4, unitCost]; split <;> norm_num
      · intro S; rw [charge4, unitCost]; split <;> norm_num
    have hir := hM.2.1 (paid4 i) (inPaid i) i
    have htr := hM.1 free4 inFree i _ (inUnit i)
    change M.utility own4 i (free4 i) (paid4 i) ≤ M.utility own4 i (free4 i) free4 at htr
    have hh : paid4 i i = unitCost i (3 / 4) := Function.update_self _ _ _
    simp only [DetMech.utility, ha, hh, unitCost, mem_inter, grp4, hi, mem_singleton,
      and_self, if_true, free4, sub_zero] at hir htr
    linarith
  have hnn (i : Fin 4) : 0 ≤ M.pay free4 i := by
    have h := hM.2.1 free4 inFree i
    simpa [DetMech.utility, free4] using h
  have hb := hM.2.2.2 free4 inFree
  rw [show (univ : Finset (Fin 4)) = {0,1,2,3} by decide] at hb
  simp [show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 2 by decide,
    show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide] at hb
  linarith [lower 0 (by simp), lower 1 (by simp), hnn 2, hnn 3]

theorem solution : ¬ (∀ {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k)
    (C : Fin k → Set (CostFn n)) (hC : IsCostClass owner C)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (B : ℝ) (hB : 0 < B) (hNO : NoOverbidding owner C B)
    (estar : Fin n) (hestar : IsTopItem v estar)
    (sel : Split k → Profile n k → Finset (Fin n)) (hsel : IsUniBFSel owner C v B (1 / 2) sel),
    ∃ pay : Split k × Bool → Profile n k → Fin k → ℝ,
      (FinMixMech.ofRules (coinProb (4 / 5)) (uniBFAlloc owner v B (1 / 2) sel estar) pay).IsUniversallyBF
          owner C B ∧
      ∀ c, InClass C c →
        optBenchL owner v 5 B c / 80 ≤
          (FinMixMech.ofRules (coinProb (4 / 5)) (uniBFAlloc owner v B (1 / 2) sel estar) pay).expValue v c) := by
  intro h
  obtain ⟨sel, hs⟩ := select4
  obtain ⟨pay, hg, _⟩ := h (by decide : 0 < 4) own4 c4 class4 v4 val4 xos4 1 one_pos no4 0 top4 sel hs
  exact impossible4 (4 / 5) (by norm_num) sel hs pay hg
