-- Prove2me | solution 1 for SimpleDynMech.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:53:19.242656+00:00
-- url     : https://prove2.me/submissions/7c318b6e-05b4-4565-acdd-9aea8f28abfa

import Theorems.hex_42.hex_dd.Thm_SimpleDynMech_optimal_cut_mechanism
import Theorems.hex_09.hex_bc.Thm_SimpleDynMech_remove_isolated_lottery
import Theorems.hex_aa.hex_db.Thm_SimpleDynMech_strict_lottery_implementation
import Theorems.hex_6f.hex_8a.Thm_SimpleDynMech_lemma_3
import Theorems.hex_ce.hex_0f.Thm_SimpleDynMech_allocation_totals
import Theorems.hex_82.hex_94.Thm_SimpleDynMech_objective_limit
open SimpleDynMech Set Filter
open scoped Topology
private abbrev D := Icc (0:ℝ) 1
private abbrev Arr := ℕ → ℝ → ℝ
private abbrev valid (f : ℝ → ℝ) := MonotoneOn f D ∧ MapsTo f D D
private abbrev good (m : Market) (r : Arr) := ∀ t < m.T, valid (r t)
private theorem smono (a : ℝ) (b : Bool) : Monotone (singleStep a b) := by
  intro x y h
  cases b <;> simp only [singleStep,Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> linarith

private theorem srange (a : ℝ) (b : Bool) (x : ℝ) :
    singleStep a b x ∈ ({0,1} : Set ℝ) := by
  cases b <;> simp [singleStep] <;> grind

private theorem validS (a : ℝ) (b : Bool) : MapsTo (singleStep a b) D D := by
  intro x _
  rcases srange a b x with h|h <;> simp_all [D]

private theorem mixValid {s : ℕ} {f : ℝ → ℝ} (hm : CutMixture s f) : valid f := by
  obtain ⟨a,b,w,ha,hw,hs,he⟩ := hm
  constructor
  · intro x hx y hy hxy
    rw [he x hx,he y hy]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (smono _ _ hxy) (hw i))
  · intro x hx
    rw [he x hx]
    exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) ((validS _ _ hx).1)),
      (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i) ((validS _ _ hx).2))).trans hs.le⟩


theorem solution (m : Market) :
    ∃ M : Mechanism m, IsFeasible M ∧ (∀ M' : Mechanism m, IsFeasible M' → revenue M' ≤ revenue M) ∧
      IsPriceLotteryMech M := by
  obtain ⟨M,hF,hopt,hc⟩ := optimal_cut_mechanism m 1 (by omega)
  have H (n : ℕ) (hn : n ≤ m.T) :
      ∃ r : Arr, (∀ t < m.T, CutMixture 2 (r t)) ∧ (∀ t < n, HasLotteryInterval (r t)) ∧
        allocationSold m r ≤ allocationSold m M.r ∧ allocationRevenue m M.r ≤ allocationRevenue m r := by
    induction n with
    | zero => exact ⟨M.r,hc,fun _ h => by omega,le_rfl,le_rfl⟩
    | succ n ih =>
      obtain ⟨r,hr,hl,hs,hv⟩ := ih (by omega)
      obtain ⟨R,he,hR,hL,hS,hV⟩ := remove_isolated_lottery m r hr n (by omega)
      refine ⟨R,hR,?_,hS.trans hs,hv.trans hV⟩
      intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h|rfl
      · rw [he t h];exact hl t h
      · exact hL
  obtain ⟨r,hr,hl,hs,hv⟩ := H m.T le_rfl
  have hg t (ht : t < m.T) := mixValid (hr t ht)
  obtain ⟨A,ha,hi,hp,hm⟩ := (lemma_3 m).2 r hg
  have h := objective_limit m (fun _ => r) A.r (fun _ => hg)
    (fun t ht v hv => by rw [hm t ht v hv]; exact tendsto_const_nhds)
  have heS : allocationSold m r = allocationSold m A.r := tendsto_nhds_unique tendsto_const_nhds h.1
  have heR : allocationRevenue m r = allocationRevenue m A.r := tendsto_nhds_unique tendsto_const_nhds h.2
  obtain ⟨_,hRM,hSM,_⟩ := allocation_totals m M hF.1 hF.2.1 hF.2.2.1
  obtain ⟨_,hRA,hSA,_⟩ := allocation_totals m A ha hi hp
  have hFA : IsFeasible A := ⟨ha,hi,hp,by rw [hSA,← heS];exact hs.trans (hSM ▸ hF.2.2.2)⟩
  have cuts t (ht : t < m.T) : CutMixture 2 (A.r t) := by
    obtain ⟨a,b,w,h₁,h₂,h₃,h₄⟩ := hr t ht
    exact ⟨a,b,w,h₁,h₂,h₃,fun v hv => (hm t ht v hv).trans (h₄ v hv)⟩
  have interval t (ht : t < m.T) : HasLotteryInterval (A.r t) := by
    intro ⟨y,hy,hp'⟩ ⟨z,hz,hf⟩
    rw [hm t ht y hy] at hp'
    rw [hm t ht z hz] at hf
    obtain ⟨a,ha,b,hb,hab,he₁,he₂⟩ := hl t ht ⟨y,hy,hp'⟩ ⟨z,hz,hf⟩
    exact ⟨a,ha,b,hb,hab,by rwa [hm t ht a ha],by rwa [hm t ht b hb]⟩
  obtain ⟨N,hFN,hrev,hmenu⟩ := strict_lottery_implementation m A hFA cuts interval
  refine ⟨N,hFN,fun B hB => (hopt B hB).trans ?_,hmenu⟩
  rw [hrev,hRM,hRA,← heR]
  exact hv
