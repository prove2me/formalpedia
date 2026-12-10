-- Prove2me | solution 1 for GenSort.claim_3_6
-- status  : ACCEPTED   (prove)
-- author  : @sakusakushiitake
-- created : 2026-12-10T12:11:33.407266+00:00
-- url     : https://prove2.me/submissions/0781cd58-b333-48a1-8685-75c8b1df5ca0

import Mathlib
import Definitions.hex_d5.hex_54.Def_GenSort_badEdges
import Definitions.hex_b2.hex_3a.Def_GenSort_sPar
import Definitions.hex_fc.hex_69.Def_GenSort_mPar
import Definitions.hex_86.hex_10.Def_GenSort_passSamples
import Definitions.hex_a8.hex_9f.Def_PunctSketch_coinProb

/- Khanna, Putterman and Song, §3.5, Claim 3.6.
   A finite counting version of the waiting-time argument. Insert a marked
   success into a failed word. There are at most T possible marks per image. -/

open GenSort Finset

private lemma insert_bound {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p]
    (k T : ℕ) :
    (univ.filter fun x : Fin k → A => ¬ T ≤ (univ.filter fun i => p (x i)).card).card *
      (univ.filter p).card * (k+1) ≤ (Fintype.card A) ^ (k+1) * T := by
  classical
  let hits {m : ℕ} (x : Fin m → A) := univ.filter fun i => p (x i)
  let fail := univ.filter fun x : Fin k → A => ¬ T ≤ (hits x).card
  let marked := univ.filter p
  let ins (x : fail) (a : marked) (i : Fin (k+1)) :=
    Fin.insertNth (α := fun _ => A) i a.val x.val
  let marks (y : Fin (k+1) → A) := if (hits y).card ≤ T then hits y else ∅
  have valid (x : fail) (a : marked) (i : Fin (k+1)) : i ∈ marks (ins x a i) := by
    have sub : hits (ins x a i) ⊆ insert i ((hits x.val).image i.succAbove) := by
      intro j hj
      by_cases eq : j = i
      · exact mem_insert.mpr (.inl eq)
      obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq eq
      refine mem_insert.mpr (.inr (mem_image.mpr ⟨b,?_,rfl⟩))
      exact mem_filter.mpr ⟨mem_univ _, by
        simpa only [ins, Fin.insertNth_apply_succAbove] using (mem_filter.mp hj).2⟩
    have small : (hits (ins x a i)).card ≤ T := by
      have h := (card_le_card sub).trans (card_insert_le _ _)
      have h' : (hits x.val).card < T := Nat.lt_of_not_ge (mem_filter.mp x.property).2
      exact h.trans ((Nat.succ_le_succ card_image_le).trans h')
    unfold marks
    rw [if_pos small]
    apply mem_filter.mpr
    exact ⟨mem_univ _, by simpa only [ins, Fin.insertNth_apply_same] using (mem_filter.mp a.property).2⟩
  let f : (↥fail × ↥marked) × Fin (k+1) → Σ y, ↥(marks y) :=
    fun ⟨⟨x,a⟩,i⟩ => ⟨ins x a i,i,valid x a i⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨x,a⟩,i⟩ ⟨⟨z,b⟩,j⟩ h
    have ij : i = j := congrArg (fun w : Σ y, ↥(marks y) => w.2.val) h
    subst j
    have eq : ins x a i = ins z b i := congrArg Sigma.fst h
    have ab : a = b := by
      apply Subtype.ext
      simpa only [ins, Fin.insertNth_apply_same] using congrFun eq i
    have xz : x = z := by
      apply Subtype.ext
      funext m
      simpa only [ins, Fin.insertNth_apply_succAbove] using congrFun eq (i.succAbove m)
    rw [ab,xz]
  have cnt := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at cnt
  refine cnt.trans ?_
  calc
    _ ≤ ∑ _y : Fin (k+1) → A, T := by
      apply sum_le_sum
      intro y _
      unfold marks
      split
      · assumption
      · simp
    _ = _ := by simp [Fintype.card_fun]

private lemma enough_hits {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p]
    (d T : ℕ) (hd : Fintype.card A ≤ d * (univ.filter p).card)
    (empty : Fintype.card A = 0 → T = 0) :
    (15 / 16 : ℝ) ≤ PunctSketch.coinProb (Ω := Fin (16*d*T) → A) fun y =>
      T ≤ (univ.filter fun i => p (y i)).card := by
  classical
  let k := 16*d*T
  let good := fun y : Fin k → A => T ≤ (univ.filter fun i => p (y i)).card
  let b := (univ.filter p).card
  let N := Fintype.card A
  let bad := (univ.filter fun y => ¬ good y).card
  have nz : 0 < N ^ k := by
    by_cases h : N = 0
    · have := empty h
      simp [k,this]
    · exact pow_pos (Nat.pos_of_ne_zero h) _
  have bound : 16 * bad ≤ N ^ k := by
    by_cases ht : T = 0
    · simp [bad, good, ht]
    have hp : 0 < N := Nat.pos_of_ne_zero (fun h => ht (empty h))
    have h := insert_bound p k T
    change bad * b * (k+1) ≤ N ^ (k+1) * T at h
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp (Nat.pos_of_ne_zero ht))
    calc
      16 * bad * (N * T) ≤ 16 * bad * (d*b*T) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right T hd)
      _ = bad * b * k := by unfold k; ring
      _ ≤ bad * b * (k+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ ≤ N ^ (k+1) * T := h
      _ = N ^ k * (N * T) := by rw [pow_succ, mul_assoc]
  have size : Fintype.card (Fin k → A) = N ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin]
  let ok := @Finset.filter (Fin k → A) good (fun _ => Classical.propDecidable _) univ
  have partition : ok.card + bad = N ^ k := by
    have same : ok = univ.filter good := by ext; simp [ok]
    rw [same]
    exact (card_filter_add_card_filter_not (s := univ) good).trans (card_univ.trans size)
  change (15/16:ℝ) ≤ (ok.card : ℝ) / Fintype.card (Fin k → A)
  rw [size, le_div_iff₀ (by exact_mod_cast nz : (0:ℝ) < ↑(N^k))]
  have : (15:ℝ) * ↑(N^k) ≤ 16 * ok.card := by exact_mod_cast (show 15 * N^k ≤ 16 * ok.card by omega)
  linarith
theorem solution {n d : ℕ} {L R : Type*} [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (ℓ : L → Fin n) (r : R → Fin n) (π : Equiv.Perm (Fin n))
    (hE : E.card ≤ n * d) (hw : n ≤ (badEdges E ℓ r π).card) :
    (15 / 16 : ℝ) ≤ PunctSketch.coinProb (Ω := Fin (passSamples n d) → E) fun y =>
      sPar n d + mPar n d ≤ (Finset.univ.filter fun i =>
        π.symm (r (y i : L × R).2) < π.symm (ℓ (y i : L × R).1)).card := by
  classical
  let p := fun e : ↥E => π.symm (r e.val.2) < π.symm (ℓ e.val.1)
  have hit : (badEdges E ℓ r π).card ≤ (univ.filter p).card := by
    let embed : ↥(badEdges E ℓ r π) → ↥(univ.filter p) :=
      fun e => ⟨⟨e.val,(mem_filter.mp e.property).1⟩,
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e.property).2⟩⟩
    have inj : Function.Injective embed := by
      intro a b h
      exact Subtype.ext (congrArg (fun e : ↥(univ.filter p) => e.val.val) h)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective embed inj
  apply enough_hits p d (sPar n d + mPar n d)
  · rw [Fintype.card_coe, mul_comm d]
    exact hE.trans (Nat.mul_le_mul_right d (hw.trans hit))
  · rw [Fintype.card_coe]
    intro h
    have hn : n = 0 := Nat.eq_zero_of_le_zero (hw.trans ((card_filter_le _ _).trans h.le))
    simp [hn,mPar,sPar]
