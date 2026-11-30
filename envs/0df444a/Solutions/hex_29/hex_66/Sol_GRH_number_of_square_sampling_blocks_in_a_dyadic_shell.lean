-- Prove2me | solution 1 for GRH.number_of_square_sampling_blocks_in_a_dyadic_shell
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T14:27:51.947827+00:00
-- url     : https://prove2.me/submissions/b399c446-d43e-49d0-bc98-8b78b7b4da59

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem solution (q A : ℕ) (hq : 0 < q) (hA : 0 < A) (σ : ℝ) (hhalf : (1/2:ℝ) ≤ σ) :
    let D : ℕ := min A (q * ⌊(A:ℝ)^(2*σ-1)⌋₊)
    let blocks := (Finset.range A).filter fun b => A+b*D < 2*A
    blocks.card = (A-1)/D+1 ∧
    (A:ℝ)^(2-2*σ)/q ≤ (blocks.card:ℝ) ∧
    (blocks.card:ℝ) ≤ 1+2*(A:ℝ)^(2-2*σ)/q := by
  let f := (A:ℝ)^(2*σ-1)
  let g := (A:ℝ)^(2-2*σ)
  let d := ⌊f⌋₊
  let D := min A (q*d)
  let S := (Finset.range A).filter fun b => A+b*D < 2*A
  change S.card = (A-1)/D+1 ∧ g/q ≤ (S.card:ℝ) ∧ (S.card:ℝ) ≤ 1+2*g/q
  have ha : 0 < (A:ℝ) := by exact_mod_cast hA
  have ha1 : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hf : 1 ≤ f := Real.one_le_rpow ha1 (by linarith only [hhalf])
  have hfp : 0 < f := by linarith only [hf]
  have hg : 0 < g := Real.rpow_pos_of_pos ha _
  have hfg : f*g=(A:ℝ) := by
    dsimp only [f,g]
    rw [← Real.rpow_add ha,show 2*σ-1+(2-2*σ)=1 by ring,Real.rpow_one]
  have hd : 0 < d := Nat.floor_pos.mpr hf
  have hD : 0 < D := lt_min hA (Nat.mul_pos hq hd)
  have hc : S.card = (A-1)/D+1 := by
    have hset : S=Finset.range ((A-1)/D+1) := by
      ext b
      simp only [S,Finset.mem_filter,Finset.mem_range]
      constructor
      · intro h
        exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hD).2 (by omega))
      · intro h
        have hm := (Nat.le_div_iff_mul_le hD).1 (Nat.le_of_lt_succ h)
        have hbd := Nat.le_mul_of_pos_right b hD
        omega
    rw [hset,Finset.card_range]
  have hcover : A ≤ S.card*D := by
    rw [hc,Nat.add_mul,Nat.one_mul]
    have hm := Nat.mod_add_div (A-1) D
    rw [Nat.mul_comm D _] at hm
    have hr := Nat.mod_lt (A-1) hD
    omega
  have hcover' : (A:ℝ) ≤ (S.card:ℝ)*(D:ℝ) := by exact_mod_cast hcover
  have hDcap : (D:ℝ) ≤ (q:ℝ)*f := by
    have hc' : (D:ℝ) ≤ (q:ℝ)*(d:ℝ) := by exact_mod_cast min_le_right A (q*d)
    exact hc'.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hfp.le) hq'.le)
  refine ⟨hc,?_,?_⟩
  · apply (div_le_iff₀ hq').2
    by_contra! hbad
    have hlt := mul_lt_mul_of_pos_left hbad hfp
    have hle := mul_le_mul_of_nonneg_left hDcap (Nat.cast_nonneg (α:=ℝ) S.card)
    nlinarith only [hlt,hle,hfg,hcover']
  · by_cases hbig : A ≤ q*d
    · have hDA : D=A := min_eq_left hbig
      have hc1 : S.card=1 := by
        rw [hc,hDA,Nat.div_eq_of_lt (by omega : A-1<A)]
      rw [hc1,Nat.cast_one]
      exact le_add_of_nonneg_right (by positivity)
    · have hDq : D=q*d := min_eq_right (by omega)
      have hfloor : f ≤ 2*(d:ℝ) := by
        have hfloor' := Nat.lt_floor_add_one f
        have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
        change f < (d:ℝ)+1 at hfloor'
        linarith
      have hprev : (S.card-1)*D ≤ A := by
        rw [hc,Nat.add_sub_cancel]
        exact (Nat.div_mul_le_self (A-1) D).trans (Nat.sub_le _ _)
      have hcount : 1 ≤ S.card := by rw [hc];exact Nat.succ_le_succ (Nat.zero_le _)
      have hp : ((S.card:ℝ)-1)*((q:ℝ)*d) ≤ (A:ℝ) := by
        rw [hDq] at hprev
        have hr : (↑(S.card-1):ℝ)*((q:ℝ)*d) ≤ A := by exact_mod_cast hprev
        simpa only [Nat.cast_sub hcount,Nat.cast_one] using hr
      have hc0 : 0 ≤ (S.card:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hcount)
      have hmult := mul_le_mul_of_nonneg_left hfloor (mul_nonneg hc0 hq'.le)
      have hbound : ((S.card:ℝ)-1)*(q:ℝ) ≤ 2*g := by
        by_contra! hbad
        have hlt := mul_lt_mul_of_pos_left hbad hfp
        nlinarith only [hmult,hp,hlt,hfg]
      have half := (le_div_iff₀ hq').2 hbound
      linarith only [half]
