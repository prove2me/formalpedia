-- Prove2me | solution 1 for MMSDelta2.lemma_7_9
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:54:43.876337+00:00
-- url     : https://prove2.me/submissions/035e2433-754f-4beb-911a-8ed858faaeab

import Mathlib
import Definitions.hex_bb.hex_a9.Def_MMSDelta2_buildInstance
import Definitions.hex_94.hex_db.Def_MMSDelta2_HasMMSAllocation

open MMSDelta2 MMSDelta2.FourPartInstance Finset StrategicAlloc

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

private abbrev Cell := Fin 5 × Fin 5
private abbrev Item (I : FourPartInstance) := Fin (4 * I.q) × Fin I.q
private abbrev Good (I : FourPartInstance) := Fin (numCore + 4 * I.q * I.q)
private abbrev Cut (I : FourPartInstance) := Good I → Fin 5

private lemma inj_core : Function.Injective corePos := by
  intro i j h
  exact (corePosSet.orderIsoOfFin rfl).injective
    (Subtype.ext (finProdFinEquiv.symm.injective h))

private lemma cover_core : univ.image corePos = kpwAplus := by
  ext p
  constructor
  · intro hp
    obtain ⟨k, _, rfl⟩ := mem_image.mp hp
    have hm := (corePosSet.orderIsoOfFin rfl k).property
    obtain ⟨a, ha, he⟩ := mem_map.mp hm
    change finProdFinEquiv a = _ at he
    unfold corePos
    rw [← he, Equiv.symm_apply_apply]
    exact ha
  · intro hp
    let a : corePosSet := ⟨finProdFinEquiv p, mem_map.mpr ⟨p, hp, rfl⟩⟩
    refine mem_image.mpr ⟨(corePosSet.orderIsoOfFin rfl).symm a, mem_univ _, ?_⟩
    unfold corePos
    rw [OrderIso.apply_symm_apply]
    exact finProdFinEquiv.symm_apply_apply p

private instance : Nonempty (Fin numCore) := ⟨⟨0, by decide +kernel⟩⟩

private noncomputable def cg (I : FourPartInstance) (p : Cell) : Good I :=
  finSumFinEquiv (.inl (Function.invFun corePos p))

private def ag (I : FourPartInstance) (p : Item I) : Good I :=
  finSumFinEquiv (.inr (finProdFinEquiv p))

private noncomputable def X (I : FourPartInstance) (f : Cut I) (t : Fin 5) :=
  kpwAplus.filter fun p => f (cg I p) = t

private def Y (I : FourPartInstance) (f : Cut I) (t : Fin 5) :=
  univ.filter fun p => f (ag I p) = t

private def extra (I : FourPartInstance) (z : Fin 5) (S : Finset (Item I)) : ℤ :=
  ∑ p ∈ S, I.asgVal z p.1 p.2

private noncomputable def money (I : FourPartInstance) (z : Fin 5) (f : Cut I) (t : Fin 5) : ℤ :=
  ∑ p ∈ X I f t, I.coreVal z p.1 p.2 + extra I z (Y I f t)

private lemma value (I : FourPartInstance) (z : Fin 5) (f : Cut I) (t : Fin 5) :
    RRFair.val (realVal I.buildInstance) z (univ.filter fun g => f g = t) =
      (money I z f t : ℝ) := by
  let e : Fin numCore ⊕ Fin (4 * I.q * I.q) ≃ Good I := finSumFinEquiv
  unfold RRFair.val money extra X Y
  rw [sum_filter, ← Equiv.sum_comp e, Fintype.sum_sum_type,
    sum_filter, sum_filter, ← cover_core, sum_image inj_core.injOn, Int.cast_add]
  congr 1
  · rw [Int.cast_sum]
    apply sum_congr rfl
    intro k _
    simp [e, realVal, buildInstance, goodKind, cg, Function.leftInverse_invFun inj_core k]
  · rw [Int.cast_sum]
    apply Fintype.sum_equiv finProdFinEquiv.symm
    intro k
    unfold ag
    rw [Equiv.apply_symm_apply]
    simp [e, realVal, buildInstance, goodKind]

private def cut (I : FourPartInstance) (u : Cell → Fin 5) (v : Item I → Fin 5) : Cut I :=
  fun g => match I.goodKind g with
  | .inl k => u (corePos k)
  | .inr p => v p

private lemma X_cut (I : FourPartInstance) (u : Cell → Fin 5) (v : Item I → Fin 5) (t : Fin 5) :
    X I (cut I u v) t = kpwAplus.filter (fun p => u p = t) := by
  apply filter_congr
  intro p hp
  rw [← cover_core] at hp
  obtain ⟨k, _, rfl⟩ := mem_image.mp hp
  simp [cut, cg, goodKind, Function.leftInverse_invFun inj_core k]

private lemma Y_cut (I : FourPartInstance) (u : Cell → Fin 5) (v : Item I → Fin 5) (t : Fin 5) :
    Y I (cut I u v) t = univ.filter (fun p => v p = t) := by
  apply filter_congr
  intro p _
  simp [cut, ag, goodKind]

private lemma no_delta (I : FourPartInstance) (z : Fin 5) (p : Cell) (hp : p ∉ kpwAplus) :
    I.delta z p.1 p.2 = 0 := by
  have hb : ∀ i, (i,4) ∈ kpwAplus ∧ (4,i) ∈ kpwAplus := by decide +kernel
  obtain ⟨i,j⟩ := p
  have hi : i ≠ 4 := by rintro rfl; exact hp (hb j).2
  have hj : j ≠ 4 := by rintro rfl; exact hp (hb i).1
  simp [delta, hi, hj]

private lemma row_money (I : FourPartInstance) (z : Fin 5) (f : Cut I) (t i : Fin 5)
    (h : X I f t = rowSet kpwAplus i) :
    money I z f t = I.tau + (∑ j, I.delta z i j) + extra I z (Y I f t) := by
  have hm : ∀ r, ∑ p ∈ rowSet kpwAplus r, kpwA p.1 p.2 = kpwAlpha := by decide +kernel
  have hd : ∑ p ∈ rowSet kpwAplus i, I.delta z p.1 p.2 = ∑ j, I.delta z i j := by
    rw [rowSet, sum_filter, sum_subset (subset_univ _)
      (fun p _ hp => by simp [no_delta I z p hp]), Fintype.sum_prod_type]
    simp [sum_ite_irrel]
  simp only [money, h, coreVal, sum_add_distrib, hd, ← mul_sum, ← Nat.cast_sum, hm, tau]

private lemma col_money (I : FourPartInstance) (z : Fin 5) (f : Cut I) (t i : Fin 5)
    (h : X I f t = colSet kpwAplus i) :
    money I z f t = I.tau + (∑ j, I.delta z j i) + extra I z (Y I f t) := by
  have hm : ∀ r, ∑ p ∈ colSet kpwAplus r, kpwA p.1 p.2 = kpwAlpha := by decide +kernel
  have hd : ∑ p ∈ colSet kpwAplus i, I.delta z p.1 p.2 = ∑ j, I.delta z j i := by
    rw [colSet, sum_filter, sum_subset (subset_univ _)
      (fun p _ hp => by simp [no_delta I z p hp]), Fintype.sum_prod_type]
    simp
  simp only [money, h, coreVal, sum_add_distrib, hd, ← mul_sum, ← Nat.cast_sum, hm, tau]

private lemma muLower (I : FourPartInstance) (z : Fin 5) (a : ℤ) (f : Cut I)
    (h : ∀ t, a ≤ money I z f t) : (a : ℝ) ≤ CutChoose.mu (realVal I.buildInstance) z := by
  unfold CutChoose.mu LittleCharity.MMS.mms
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove f)
  apply le_ciInf
  intro t
  rw [value]
  exact_mod_cast h t

private lemma muBalanced (I : FourPartInstance) (z : Fin 5) (f : Cut I)
    (h : ∀ t, money I z f t = I.tau) :
    CutChoose.mu (realVal I.buildInstance) z = (I.tau : ℝ) := by
  refine le_antisymm ?_ (muLower I z _ f (fun t => (h t).ge))
  let w := realVal I.buildInstance z
  have total : ∑ g, w g = ∑ _ : Fin 5, (I.tau : ℝ) := by
    rw [← sum_fiberwise univ f]
    apply sum_congr rfl
    intro t _
    exact (value I z f t).trans (by rw [h])
  unfold CutChoose.mu LittleCharity.MMS.mms
  apply ciSup_le
  intro g
  by_contra! hb
  have hl (t : Fin 5) : (I.tau : ℝ) < ∑ a ∈ univ.filter (fun a => g a = t), w a :=
    hb.trans_le (ciInf_le (Set.finite_range _).bddBelow t)
  have hlt := sum_lt_sum_of_nonempty univ_nonempty (fun t _ => hl t)
  rw [sum_fiberwise, total] at hlt
  exact lt_irrefl _ hlt

private lemma penalty (I : FourPartInstance) : (I.penSum univ : ℤ) = (I.q : ℤ) - 1 := by
  have hq := I.hq
  let l : Fin (4 * I.q) := ⟨4 * I.q - 1, by omega⟩
  let r : Fin I.q := ⟨I.q - 1, by omega⟩
  have per (i : Fin (4 * I.q)) (j : Fin I.q) :
      I.pen i j = if i = l then (if j ≠ r then 1 else 0) else 0 := by
    simp [pen, Fin.ext_iff, l, r, ite_and]
  unfold penSum
  rw [Fintype.sum_prod_type]
  simp only [per, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true,
    sum_boole, filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    Nat.cast_id, Nat.cast_sub hq, Nat.cast_one]

private lemma p_extra (I : FourPartInstance) (S : Finset (Item I)) :
    extra I 0 S = (I.cSum S : ℤ) - (I.penSum S : ℤ) := by
  simp [extra, asgVal, cSum, penSum, sum_sub_distrib]

private lemma p_total (I : FourPartInstance) : extra I 0 univ = I.VP := by
  rw [p_extra, penalty]
  simp [VP, cSum, Ctot, Fintype.sum_prod_type]

theorem solution (I : FourPartInstance) :
    StrategicAlloc.CutChoose.mu (realVal I.buildInstance) 0 = (I.tau : ℝ) ∧
    StrategicAlloc.CutChoose.mu (realVal I.buildInstance) 2 = (I.tau : ℝ) ∧
    StrategicAlloc.CutChoose.mu (realVal I.buildInstance) 3 = (I.tau : ℝ) ∧
    StrategicAlloc.CutChoose.mu (realVal I.buildInstance) 4 = (I.tau : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply muBalanced I 0 (cut I Prod.snd (fun _ => 4))
    intro t
    rw [col_money I 0 _ t t (X_cut I _ _ _), Y_cut]
    fin_cases t <;> simp [Fin.sum_univ_succ, delta, p_total, show extra I 0 ∅ = 0 by simp [extra]]
    ring
  · apply muBalanced I 2 (cut I Prod.fst (fun _ => 4))
    intro t
    rw [row_money I 2 _ t t (X_cut I _ _ _)]
    fin_cases t <;> simp [Fin.sum_univ_succ, delta, extra, asgVal]
  · apply muBalanced I 3 (cut I Prod.fst (fun _ => 4))
    intro t
    rw [row_money I 3 _ t t (X_cut I _ _ _)]
    fin_cases t <;> simp [Fin.sum_univ_succ, delta, extra, asgVal]
  · apply muBalanced I 4 (cut I Prod.snd (fun _ => 4))
    intro t
    rw [col_money I 4 _ t t (X_cut I _ _ _)]
    fin_cases t <;> simp [Fin.sum_univ_succ, delta, extra, asgVal]

