-- Prove2me | solution 1 for SimpleDynMech.optimal_cut_mechanism
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:27:09.390231+00:00
-- url     : https://prove2.me/submissions/177f6207-03cb-446f-9114-d5186c95d3ca

import Theorems.hex_93.hex_04.Thm_SimpleDynMech_sparse_allocation_optimum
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


theorem solution (m : Market) (k : ℕ) (hI : k = 0 → (m.T:ℝ) ≤ m.I) :
    ∃ M : Mechanism m, IsFeasible M ∧ (∀ M' : Mechanism m, IsFeasible M' → revenue M' ≤ revenue M) ∧
      ∀ t < m.T, CutMixture (k+1) (M.r t) := by
  obtain ⟨r,hr,hs,hopt⟩ := sparse_allocation_optimum m k
  have hg t (ht : t < m.T) := mixValid (hr t ht)
  obtain ⟨M,ha,hi,hp,hm⟩ := (lemma_3 m).2 r hg
  obtain ⟨_,hrev,hsold,htot⟩ := allocation_totals m M ha hi hp
  have h := objective_limit m (fun _ => r) M.r (fun _ => hg) (fun t ht v hv => by rw [hm t ht v hv]; exact tendsto_const_nhds)
  have heS : allocationSold m r = allocationSold m M.r := tendsto_nhds_unique tendsto_const_nhds h.1
  have heR : allocationRevenue m r = allocationRevenue m M.r := tendsto_nhds_unique tendsto_const_nhds h.2
  refine ⟨M,⟨ha,hi,hp,?_⟩,?_,?_⟩
  · by_cases hk : k = 0
    · exact htot.trans (hI hk)
    · exact hsold.le.trans (heS.symm.le.trans (hs ⟨0,by omega⟩))
  · intro M' hF
    obtain ⟨A,ha',hi',hp',hmono,hle,hstock⟩ := (lemma_3 m).1 M' hF.1 hF.2.1 hF.2.2.1
    obtain ⟨_,hR,hS,_⟩ := allocation_totals m A ha' hi' hp'
    apply hle.trans
    rw [hR,hrev,← heR]
    exact hopt A.r (fun t ht => ⟨hmono t ht,A.r_mem t ht⟩)
      (fun _ => hS.symm.le.trans (hstock.trans hF.2.2.2))
  · intro t ht
    obtain ⟨a,b,w,h₁,h₂,h₃,h₄⟩ := hr t ht
    exact ⟨a,b,w,h₁,h₂,h₃,fun v hv => (hm t ht v hv).trans (h₄ v hv)⟩
