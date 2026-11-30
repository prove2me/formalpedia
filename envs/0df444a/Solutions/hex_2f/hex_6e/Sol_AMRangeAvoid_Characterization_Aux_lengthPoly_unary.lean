-- Prove2me | solution 1 for AMRangeAvoid.Characterization.Aux.lengthPoly_unary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:48:30.106173+00:00
-- url     : https://prove2.me/submissions/09c43ad9-e3b8-4602-bd1c-255578c47709

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Mathlib.Computability.TuringMachine.Computable
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_2b.hex_08.Thm_Turing_TM2ComputableInPolyTime_tee
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div




/-! Owner: fork TOOLS. Clib-level polynomial time of the mission's framing primitives,
and the bridge from Clib to the mission's `PolyTime` (Mathlib TM2). STATEMENTS ARE FIXED. -/

namespace AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem polyTime_of_tidy {f : Bits → Bits} (h : ComputableTidilyInPolyTime f encBits encBits) :
    PolyTime f :=
  Turing.MultiTapeTM.computableInPolyTime_to_tm2
    (computableInPolyTime_iff_computableTidilyInPolyTime.mpr h)

theorem polyTime_comp {f g : Bits → Bits} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => g (f x)) :=
  Turing.TM2ComputableInPolyTime.comp_of_polytime hf.some hg.some

theorem polyTime_tee {f : Bits → Bits} (hf : PolyTime f) : PolyTime (fun x => x ++ f x) := by
  obtain ⟨h⟩ := Turing.TM2ComputableInPolyTime.tee hf.some
  exact ⟨{ h with outputsFun := fun a => h.outputsFun a }⟩

def TOOLS_readUnaryImpl (b : Bits) : Option (ℕ × Bits) :=
  if decide (b.idxOf false < b.length) then some (b.idxOf false, b.drop (b.idxOf false + 1)) else none

theorem TOOLS_readUnary_eq (b : Bits) : readUnary b = TOOLS_readUnaryImpl b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    cases a
    · simp [readUnary, TOOLS_readUnaryImpl]
    · simp only [readUnary, ih, TOOLS_readUnaryImpl]
      by_cases h : b.idxOf false < b.length
      · simp [h]
      · simp [h]

theorem readUnary_ptime :
    ComputableTidilyInPolyTime readUnary encBits (encOption (encPair encUnary encBits)) := by
  have : readUnary = TOOLS_readUnaryImpl := funext TOOLS_readUnary_eq
  rw [this]
  unfold TOOLS_readUnaryImpl
  have hl : ComputableTidilyInPolyTime (fun b : Bits => b) encBits (encList encBool) := bitsToList
  have hi : ComputableTidilyInPolyTime (fun b : Bits => b.idxOf false) encBits encUnary :=
    idxOfWithInput hl (const false)
  refine ite' (unary_lt' hi length_bits) ?_ (const none)
  refine (optionSome _).comp (hi.prod ?_)
  refine bitsDropWithInput id' ?_
  exact ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp hi


theorem frame_ptime : ComputableTidilyInPolyTime frame encBits encBits := by
  unfold frame
  refine bitsAppend (bitsAppend ((bitsReplicate true).comp length_bits) (const [false])) id'

def TOOLS_readFrameImpl (b : Bits) : Option (Bits × Bits) :=
  (readUnary b).elim none (fun p => if decide (p.1 ≤ p.2.length) then some (p.2.take p.1, p.2.drop p.1) else none)

theorem TOOLS_readFrame_eq (b : Bits) : readFrame b = TOOLS_readFrameImpl b := by
  unfold readFrame TOOLS_readFrameImpl
  rcases readUnary b with _ | ⟨n, rest⟩
  · rfl
  · simp only [Option.elim_some]
    by_cases h : n ≤ rest.length <;> simp [h]

theorem readFrame_ptime :
    ComputableTidilyInPolyTime readFrame encBits (encOption (encPair encBits encBits)) := by
  have : readFrame = TOOLS_readFrameImpl := funext TOOLS_readFrame_eq
  rw [this]
  unfold TOOLS_readFrameImpl
  refine optionElimWithInput readUnary_ptime (const none) ?_
  have hn : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => p.2.1)
      (encPair encBits (encPair encUnary encBits)) encUnary := (snd _ _).fst'
  have hr : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => p.2.2)
      (encPair encBits (encPair encUnary encBits)) encBits := (snd _ _).snd'
  refine ite' (unary_le' hn (length_bits.comp hr)) ?_ (const none)
  exact (optionSome _).comp ((bitsTakeWithInput hr hn).prod (bitsDropWithInput hr hn))

def TOOLS_readFramesStep (k : ℕ) (p : Bits × (Bits × Bits)) : Option (List Bits × Bits) :=
  (readFrames k p.2.2).elim none (fun q => some (p.2.1 :: q.1, q.2))

theorem TOOLS_readFrames_succ_eq (k : ℕ) (b : Bits) :
    readFrames (k + 1) b = (readFrame b).elim none (fun p => TOOLS_readFramesStep k (b, p)) := by
  simp only [readFrames, TOOLS_readFramesStep]
  rcases readFrame b with _ | ⟨a, rest⟩
  · rfl
  · simp only [Option.elim_some]
    cases h : readFrames k rest <;> simp [h]

theorem readFrames_ptime (k : ℕ) :
    ComputableTidilyInPolyTime (readFrames k) encBits
      (encOption (encPair (encList encBits) encBits)) := by
  induction k with
  | zero =>
    have : readFrames 0 = fun b => some ([], b) := funext fun _ => rfl
    rw [this]
    exact (optionSome _).comp ((const []).prod id')
  | succ k ih =>
    have : readFrames (k + 1) = fun b => (readFrame b).elim none (fun p => TOOLS_readFramesStep k (b, p)) :=
      funext (TOOLS_readFrames_succ_eq k)
    rw [this]
    refine optionElimWithInput readFrame_ptime (const none) ?_
    unfold TOOLS_readFramesStep
    have hr : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.2)
        (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).snd'
    refine optionElimWithInput (ih.comp hr) (const none) ?_
    have ha : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.1.2.1)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        encBits := (fst _ _).snd'.fst'
    have has : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.2.1)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        (encList encBits) := (snd _ _).fst'
    have ht : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.2.2)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        encBits := (snd _ _).snd'
    exact (optionSome _).comp ((cons' ha has).prod ht)

theorem tupleCode_ptime : ComputableTidilyInPolyTime tupleCode (encList encBits) encBits := by
  unfold tupleCode
  exact bitsFlatten (map frame_ptime)

theorem natCode_ptime : ComputableTidilyInPolyTime natCode encNat encBits := by
  unfold natCode
  exact frame_ptime.comp natBits

theorem TOOLS_bitsNat_eq_ofBits (b : Bits) : bitsNat b = ofBits b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    simp only [bitsNat, ofBits, List.foldr_cons] at *
    rw [ih]; cases a <;> simp [Nat.bit] <;> omega

theorem bitsNat_ptime : ComputableTidilyInPolyTime bitsNat encBits encNat := by
  have : bitsNat = ofBits := funext TOOLS_bitsNat_eq_ofBits
  rw [this]; exact bitsToNat

def TOOLS_readNatImpl (b : Bits) : Option (ℕ × Bits) :=
  (readFrame b).elim none (fun p => if decide ((bitsNat p.1).bits = p.1) then some (bitsNat p.1, p.2) else none)

theorem TOOLS_readNat_eq (b : Bits) : readNat b = TOOLS_readNatImpl b := by
  unfold readNat TOOLS_readNatImpl
  rcases readFrame b with _ | ⟨pl, rest⟩
  · rfl
  · simp only [Option.elim_some]
    by_cases h : (bitsNat pl).bits = pl <;> simp [h]

theorem readNat_ptime :
    ComputableTidilyInPolyTime readNat encBits (encOption (encPair encNat encBits)) := by
  have : readNat = TOOLS_readNatImpl := funext TOOLS_readNat_eq
  rw [this]
  unfold TOOLS_readNatImpl
  refine optionElimWithInput readFrame_ptime (const none) ?_
  have hp : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.1)
      (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).fst'
  have hr : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.2)
      (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).snd'
  have hn := bitsNat_ptime.comp hp
  refine ite' (decide_eq' (natBits.comp hn) hp) ?_ (const none)
  exact (optionSome _).comp (hn.prod hr)

end AMRangeAvoid.Characterization.Clib



namespace AMRangeAvoid.Characterization.Aux.TOOLS
open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

noncomputable def lpM (p : LengthPolynomial) : ℕ := p.polynomial.natDegree + 1
noncomputable def lpD (p : LengthPolynomial) : ℕ :=
  ∏ i ∈ Finset.range (lpM p), (p.polynomial.coeff i).den
noncomputable def lpZ (p : LengthPolynomial) (i : ℕ) : ℤ :=
  ((lpD p / (p.polynomial.coeff i).den : ℕ) : ℤ) * (p.polynomial.coeff i).num
noncomputable def lpP (p : LengthPolynomial) : Polynomial ℕ :=
  ∑ i ∈ Finset.range (lpM p), Polynomial.monomial i (lpZ p i).toNat
noncomputable def lpN (p : LengthPolynomial) : Polynomial ℕ :=
  ∑ i ∈ Finset.range (lpM p), Polynomial.monomial i (-lpZ p i).toNat

theorem lpD_pos (p : LengthPolynomial) : 0 < lpD p :=
  Finset.prod_pos (fun i _ => Rat.den_pos _)

theorem lpZ_eq (p : LengthPolynomial) (i : ℕ) (hi : i < lpM p) :
    (lpZ p i : ℚ) = (lpD p : ℚ) * p.polynomial.coeff i := by
  have hdvd : (p.polynomial.coeff i).den ∣ lpD p :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hi)
  have hden : ((p.polynomial.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos _).ne'
  unfold lpZ
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden]
  conv_rhs => rw [← Rat.num_div_den (p.polynomial.coeff i)]
  field_simp

theorem lp_key (p : LengthPolynomial) (n : ℕ) :
    (((lpP p).eval n : ℕ) : ℤ) - (((lpN p).eval n : ℕ) : ℤ) = (lpD p : ℤ) * p.value n := by
  have hq : (((((lpP p).eval n : ℕ) : ℤ) - (((lpN p).eval n : ℕ) : ℤ) : ℤ) : ℚ) =
      (((lpD p : ℤ) * p.value n : ℤ) : ℚ) := by
    push_cast
    rw [p.spec n]
    unfold lpP lpN
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_monomial]
    push_cast
    rw [← Finset.sum_sub_distrib]
    rw [Polynomial.eval_eq_sum_range' (n := lpM p) (by unfold lpM; omega)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [← sub_mul]
    have h1 : ((lpZ p i).toNat : ℚ) - ((-lpZ p i).toNat : ℚ) = (lpZ p i : ℚ) := by
      have := Int.toNat_sub_toNat_neg (lpZ p i)
      exact_mod_cast this
    rw [h1, lpZ_eq p i (Finset.mem_range.1 hi)]
    ring
  exact_mod_cast hq

theorem lp_value (p : LengthPolynomial) (n : ℕ) :
    ((lpP p).eval n - (lpN p).eval n) / lpD p = p.value n := by
  have h := lp_key p n
  have hle : (lpN p).eval n ≤ (lpP p).eval n := by
    have : (0 : ℤ) ≤ (((lpP p).eval n : ℕ) : ℤ) - (((lpN p).eval n : ℕ) : ℤ) := by
      rw [h]; positivity
    omega
  have h2 : (lpP p).eval n - (lpN p).eval n = lpD p * p.value n := by
    zify [hle]; exact h
  rw [h2, Nat.mul_div_cancel_left _ (lpD_pos p)]

end AMRangeAvoid.Characterization.Aux.TOOLS

namespace AMRangeAvoid.Characterization.Aux
open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib Aux.TOOLS
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem TOOLS_lengthPoly_unary (p : LengthPolynomial) :
    PolyTime (fun b => List.replicate (p.value b.length) true) := by
  have hf : ComputableTidilyInPolyTime
      (fun b : Bits => List.replicate
        (((lpP p).eval b.length - (lpN p).eval b.length) / lpD p) true) encBits encBits :=
    (bitsReplicate true).comp ((unary_div_const (lpD p)).comp
      (unary_sub.comp (((unary_eval (lpP p)).comp length_bits).prod
        ((unary_eval (lpN p)).comp length_bits))))
  have := polyTime_of_tidy hf
  simpa only [lp_value] using this

end AMRangeAvoid.Characterization.Aux


open AMRangeAvoid.Characterization in
theorem solution (p : LengthPolynomial) :
    PolyTime (fun b => List.replicate (p.value b.length) true) :=
  AMRangeAvoid.Characterization.Aux.TOOLS_lengthPoly_unary p
