-- Prove2me | Definitions.hex_88.hex_d7.Def_OptCorrEqEFG_T5K_HPA
-- name    : OptCorrEqEFG_T5K_HPA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:23:40.411932+00:00
-- url     : https://prove2.me/theorems/88d709b8-c21f-5fd3-8cfa-aaec2dda9877
-- title:
--   Theorem 5 proof library: hardness codec
-- statement:
--   Proof library for Theorem 5 of the mission (FIXP-completeness of computing a behavioral Nash equilibrium of an extensive-form game). This unit is one link of a chain of definition units that together hold the formal proof; it contains the bit-level codec used by the polynomial-time writer of the hardness reduction.
-- source:
--   Cheval, Horn, Paul, Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 6.2 and Appendix H (Theorem 5, p. 54); hardness after Etessami-Yannakakis 2010, Theorem 18

import Definitions.hex_b4.hex_6a.Def_OptCorrEqEFG_GameTables
import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
section PK_Sol5_HPOLY_Codec
set_option autoImplicit false
open OptCorrEqEFG Turing.MultiTapeTM
namespace OptCorrEqEFG.T5H.HPC
abbrev Bits := List Bool
def units (w : Bits) : ℕ :=
  ((List.range (w.length+1)).map (fun j => w.getD (4*j) false)).idxOf false
def boundary (w : Bits) : ℕ := 4*units w+2
def skip (w : Bits) := w.drop (boundary w)
def first (w : Bits) := w.take (boundary w)
def field (w : Bits) (j : ℕ) := first (skip^[j] w)
def column (w : Bits) (k : ℕ) := (List.range (units w)).map (fun j => w.getD (4*j+k) false)
def natural (w : Bits) := ofBits (column w 3)
def limited (bound : ℕ) (w : Bits) := min bound (natural w)
def ratNum (w : Bits) : ℤ :=
  let bits := column w 3
  let pos := (column w 2).idxOf true
  let n := ofBits ((bits.take pos).drop 1)
  if bits.getD 0 false then -(n : ℤ) else (n : ℤ)
def ratDen (w : Bits) := ofBits ((column w 3).drop ((column w 2).idxOf true + 1))
def rational (w : Bits) : ℚ := Rat.divInt (ratNum w) (ratDen w)
open ComputableTidilyInPolyTime
variable {γ : Type} {input : γ ↪ Bits}
theorem idxBit {s : γ → Bits} (b : Bool) (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun k => (s k).idxOf b) input encUnary :=
  idxOfWithInput (bitsToList.comp h) (const b)
@[local fun_prop] theorem pUnits {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => units (s x)) input encUnary := by
  unfold units;apply idxBit
  apply mapToBitsWithInput (enc := encUnary)
  · fun_prop
  · exact bitsGetDWithInput (h.comp (fst _ _)) (by fun_prop) false
@[local fun_prop] theorem pBoundary {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => boundary (s x)) input encUnary := by unfold boundary;fun_prop
theorem pSkip : ComputableTidilyInPolyTime skip encBits encBits :=
  bitsDropWithInput id' (pBoundary id')
theorem pFirst : ComputableTidilyInPolyTime first encBits encBits :=
  bitsTakeWithInput id' (pBoundary id')
@[local fun_prop] theorem pField {s : γ → Bits} {j : γ → ℕ}
    (h : ComputableTidilyInPolyTime s input encBits) (hj : ComputableTidilyInPolyTime j input encUnary) :
    ComputableTidilyInPolyTime (fun x => field (s x) (j x)) input encBits := by
  apply pFirst.comp
  apply iterate_of_bounded_growth hj h pSkip (growth:=0)
  intro w;simp [encBits,skip]
@[local fun_prop] theorem pColumn {s : γ → Bits} {k : γ → ℕ}
    (h : ComputableTidilyInPolyTime s input encBits) (hk : ComputableTidilyInPolyTime k input encUnary) :
    ComputableTidilyInPolyTime (fun x => column (s x) (k x)) input encBits := by
  unfold column
  apply mapToBitsWithInput (enc := encUnary)
  · fun_prop
  · apply bitsGetDWithInput (h.comp (fst _ _)) _ false
    fun_prop
@[local fun_prop] theorem pNatural {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => natural (s x)) input encNat :=
  bitsToNat.comp (pColumn h (const 3))
@[local fun_prop] theorem pLimited {s : γ → Bits} {b : γ → ℕ}
    (hb : ComputableTidilyInPolyTime b input encUnary) (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => limited (b x) (s x)) input encUnary :=
  ComputableInPolyTime.binary_min_unary.tidy.comp (hb.prod (pNatural h))
end OptCorrEqEFG.T5H.HPC
namespace OptCorrEqEFG.T5H.HPC
open ComputableTidilyInPolyTime
variable {γ : Type} {input : γ ↪ Bits}
@[local fun_prop] theorem pDen {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => ratDen (s x)) input encNat := by
  apply bitsToNat.comp
  apply bitsDropWithInput (pColumn h (const 3))
  exact ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp (idxBit true (pColumn h (const 2)))
theorem pNum {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => ratNum (s x)) input encIntBin := by
  have hi := idxBit true (pColumn h (const 2))
  have hn := bitsToNat.comp (bitsDropWithInput (bitsTakeWithInput (pColumn h (const 3)) hi) (const 1))
  have hs := bitsGetDWithInput (pColumn h (const 3)) (const 0) false
  have hu := ComputableTidilyInPolyTime.intBin_natCast.comp hn
  exact (ComputableInPolyTime.ite (ComputableInPolyTime.of_tidy hs) (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.intBin_neg.comp hu)) (ComputableInPolyTime.of_tidy hu)).tidy
theorem buildRat : ComputableInPolyTime (fun p : ℤ × ℕ => Rat.divInt p.1 p.2)
    (encPair encIntBin encNat) Encoding.encRat := by
  let red := fun p : ℤ × ℕ => (p.1 / ((p.1.natAbs.gcd p.2 : ℕ) : ℤ), p.2 / p.1.natAbs.gcd p.2)
  have hred : ComputableInPolyTime red (encPair encIntBin encNat) (encPair encIntBin encNat) :=
    ComputableInPolyTime.reduce_polytime
  apply ComputableInPolyTime.rat_of_numDen (g:=fun p => if p.2=0 then (0,1) else red p)
  · fun_prop
  · rintro ⟨z,d⟩;dsimp only
    by_cases hd : d=0
    · simp [hd]
    · rw [if_neg hd,Rat.divInt_ofNat];simp [mkRat,hd,red,ComputableInPolyTime.rat_normalize_numDen]
theorem pRational {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => rational (s x)) input Encoding.encRat :=
  buildRat.tidy.comp (g := fun x => (ratNum (s x),ratDen (s x))) ((pNum (s:=s) h).prod (pDen (s:=s) h))
end OptCorrEqEFG.T5H.HPC
namespace OptCorrEqEFG.T5H.HPC
abbrev Letter := Bool × Bool
def frameBits (l : List Letter) : Bits :=
  l.flatMap (fun p => [true,true,p.1,p.2]) ++ [false,false]
theorem frame_len (l : List Letter) : (frameBits l).length = 4*l.length+2 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (frameBits l).length+1+1+1+1 = 4*(l.length+1)+2
    omega
theorem marker (l : List Letter) (s : Bits) (j : ℕ) (hj : j ≤ l.length) :
    (frameBits l ++ s).getD (4*j) false = decide (j < l.length) := by
  induction l generalizing j with
  | nil => have : j=0 := by simpa using hj
           subst j;rfl
  | cons p l ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change (frameBits l ++ s).getD (4*j) false = _ 
      simpa using ih j (by simpa using hj)
theorem idx_prefix {l : List Bool} {k : ℕ} (hk : k<l.length)
    (hbit : ∀ j ≤ k, l.getD j false = decide (j<k)) : l.idxOf false=k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons b t ih =>
    cases k with
    | zero => have h := hbit 0 le_rfl;simp at h;simp [h,List.idxOf_cons]
    | succ k =>
      have hb := hbit 0 (Nat.zero_le _)
      have ht : t.idxOf false = k := ih (by simpa using hk) (fun j hj => by
        have h := hbit (j+1) (Nat.succ_le_succ hj)
        simpa using h)
      simp at hb;simp [hb,List.idxOf_cons,ht]
theorem units_frame (l : List Letter) (s : Bits) : units (frameBits l ++ s) = l.length := by
  unfold units
  have hb : l.length < (frameBits l ++ s).length+1 := by simp [frame_len];omega
  apply idx_prefix (by simpa using hb)
  intro j hj
  have hj' : j < (frameBits l ++ s).length+1 := lt_of_le_of_lt hj hb
  rw [List.getD_eq_getElem _ _ (by simpa using hj')]
  simpa using marker l s j hj
theorem skip_frame (l : List Letter) (s : Bits) : skip (frameBits l ++ s) = s := by
  simp [skip,boundary,units_frame,← frame_len]
theorem first_frame (l : List Letter) (s : Bits) : first (frameBits l ++ s) = frameBits l := by
  simp [first,boundary,units_frame,← frame_len]
theorem field_correct (ls : List (List Letter)) {j : ℕ} (hj : j < ls.length) :
    field (ls.flatMap frameBits) j = frameBits ls[j] := by
  induction ls generalizing j with
  | nil => simp at hj
  | cons l ls ih =>
    cases j with
    | zero => unfold field;simp [first_frame]
    | succ j =>
      unfold field;rw [Function.iterate_succ_apply,List.flatMap_cons,skip_frame]
      exact ih (by simpa using hj)
theorem dataAt (l : List Letter) (j : ℕ) (hj : j < l.length) :
    (frameBits l).getD (4*j+2) false = l[j].1 ∧ (frameBits l).getD (4*j+3) false = l[j].2 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons p l ih =>
    cases j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j =>
      have h2 : 4*(j+1)+2 = (4*j+2)+4 := by omega
      have h3 : 4*(j+1)+3 = (4*j+3)+4 := by omega
      rw [h2,h3]
      exact ih j (by simpa using hj)
theorem column_frame (l : List Letter) :
    column (frameBits l) 2 = l.map Prod.fst ∧ column (frameBits l) 3 = l.map Prod.snd := by
  have hu := units_frame l [];simp only [List.append_nil] at hu
  unfold column;rw [hu]
  constructor
  · apply List.ext_getElem; · simp
    intro j h _;simp only [List.length_map,List.length_range] at h
    simpa using (dataAt l j h).1
  · apply List.ext_getElem; · simp
    intro j h _;simp only [List.length_map,List.length_range] at h
    simpa using (dataAt l j h).2
theorem bitsValue (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => simpa [Nat.bits_append_bit n b h,ofBits] using congrArg (Nat.bit b) ih
def natLetters (n : ℕ) : List Letter := n.bits.map fun b => (false,b)
def ratLetters (q : ℚ) : List Letter :=
  (false,decide (q.num < 0)) :: natLetters q.num.natAbs ++ [(true,false)] ++ natLetters q.den
theorem nat_correct (n : ℕ) : natural (frameBits (natLetters n)) = n := by
  simp [natural,(column_frame _).2,natLetters,bitsValue]
end OptCorrEqEFG.T5H.HPC
namespace OptCorrEqEFG.T5H.HPC
theorem idxRep (n : ℕ) (tail : Bits) :
    (List.replicate n false ++ true :: tail).idxOf true = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,List.idxOf_cons,ih]
theorem absSign (z : ℤ) : (if decide (z < 0) then -(z.natAbs : ℤ) else (z.natAbs : ℤ)) = z := by
  by_cases h : z < 0
  · simp [h,Int.natCast_natAbs,abs_of_nonpos h.le]
  · simp [h,Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt h)]
theorem ratReads (q : ℚ) :
    ratNum (frameBits (ratLetters q)) = q.num ∧ ratDen (frameBits (ratLetters q)) = q.den := by
  have hi : (column (frameBits (ratLetters q)) 2).idxOf true = 1+q.num.natAbs.bits.length := by
    rw [(column_frame _).1]
    simp [ratLetters,natLetters,List.idxOf_cons,List.map_const',idxRep,Nat.add_comm]
  have lo : column (frameBits (ratLetters q)) 3 =
      decide (q.num<0) :: q.num.natAbs.bits ++ false :: q.den.bits := by
    rw [(column_frame _).2];simp [ratLetters,natLetters]
  unfold ratNum ratDen
  rw [hi,lo]
  have takeNum (a : Bool) (b d : Bits) : ((a :: b ++ false :: d).take (1+b.length)).drop 1 = b := by
    rw [Nat.add_comm];simp
  have dropDen (a : Bool) (b d : Bits) : (a :: b ++ false :: d).drop (1+b.length+1) = d := by
    simp [List.drop_succ_cons,List.drop_append]
  simp only [takeNum,dropDen,bitsValue];exact ⟨absSign _,trivial⟩
theorem rat_correct (q : ℚ) : rational (frameBits (ratLetters q)) = q := by
  unfold rational;rw [(ratReads q).1,(ratReads q).2,Rat.divInt_eq_div]
  exact_mod_cast (Rat.num_div_den q)
end OptCorrEqEFG.T5H.HPC
namespace OptCorrEqEFG.T5H.HPC
def nm (n : ℕ) := frameBits (natLetters n)
def rat (q : ℚ) := frameBits (ratLetters q)
def seq {α : Type} (f : α → Bits) (l : List α) := nm l.length ++ l.flatMap f
open ComputableTidilyInPolyTime
variable {γ : Type} {input : γ ↪ Bits}
theorem concat_bits {α : Type} {ea : α ↪ Bits} {l : γ → List α} {f : γ → α → Bits}
    (hl : ComputableTidilyInPolyTime l input (encList ea))
    (hf : ComputableTidilyInPolyTime (fun p : γ × α => f p.1 p.2) (encPair input ea) encBits) :
    ComputableTidilyInPolyTime (fun k => (l k).flatMap (f k)) input encBits :=
  listToBits.comp (flatMapWithInput hl (bitsToList.comp hf))
def digits (n : ℕ) : Bits := n.bits.flatMap fun b => [true,true,false,b]
theorem pdigits : ComputableTidilyInPolyTime digits encNat encBits :=
  concat_bits (bitsToList.comp natBits)
    (show ComputableTidilyInPolyTime (fun p : ℕ × Bool => [true,true,false,p.2]) (encPair encNat encBool) encBits by fun_prop)
@[local fun_prop] theorem pnm {f : γ → ℕ} (hf : ComputableTidilyInPolyTime f input encUnary) :
    ComputableTidilyInPolyTime (fun x => nm (f x)) input encBits := by
  have he (n : ℕ) : nm n = digits n ++ [false,false] := by simp [nm,frameBits,natLetters,digits,List.flatMap_map,Function.comp_def]
  simp only [he]
  exact bitsAppend (pdigits.comp (unary_to_binary.comp hf)) (const _)
@[local fun_prop] theorem prat {f : γ → ℚ} (hf : ComputableTidilyInPolyTime f input Encoding.encRat) :
    ComputableTidilyInPolyTime (fun x => rat (f x)) input encBits := by
  have he (q : ℚ) : rat q =
    [true,true,false,decide (q.num<0)] ++ digits q.num.natAbs ++
      [true,true,true,false] ++ digits q.den ++ [false,false] := by
    simp [rat,ratLetters,frameBits,natLetters,digits,List.flatMap_map,Function.comp_def,List.flatMap_append,List.append_assoc]
  simp only [he]
  have hn := ComputableInPolyTime.rat_num.tidy.comp hf
  have hb := intBin_isNeg.comp hn
  have ha := intBin_natAbs.comp hn
  have hd := ComputableInPolyTime.rat_den.tidy.comp hf
  exact bitsAppend (bitsAppend (bitsAppend (bitsAppend (by fun_prop) (pdigits.comp ha)) (const _)) (pdigits.comp hd)) (const _)
@[local fun_prop] theorem pseq {α : Type} {ea : α ↪ Bits} {l : γ → List α} {f : γ → α → Bits}
    (hl : ComputableTidilyInPolyTime l input (encList ea))
    (hf : ComputableTidilyInPolyTime (fun p : γ × α => f p.1 p.2) (encPair input ea) encBits) :
    ComputableTidilyInPolyTime (fun k => seq (f k) (l k)) input encBits :=
  bitsAppend (pnm ((length_list ea).comp hl)) (concat_bits hl hf)
end OptCorrEqEFG.T5H.HPC
namespace OptCorrEqEFG.T5H.HPC
def wn (n : ℕ) : Bits := digits n ++ [false,false]
def wr (neg : Bool) (num den : ℕ) : Bits :=
  [true,true,false,neg] ++ digits num ++ [true,true,true,false] ++ digits den ++ [false,false]
def wl {α : Type} (f : α → Bits) (l : List α) : Bits := wn l.length ++ l.flatMap f
theorem bits_nat (n : ℕ) : Computability.encodeNat n = n.bits := by
  have hp (p : PosNum) : Computability.encodePosNum p = (p : ℕ).bits := by
    induction p with
    | one => rfl
    | bit1 p ih => simp [Computability.encodePosNum,PosNum.cast_bit1,← two_mul,ih]
    | bit0 p ih => simp [Computability.encodePosNum,PosNum.cast_bit0,← two_mul,ih,(PosNum.to_nat_pos p).ne']
  have h (q : Num) : Computability.encodeNum q = (q : ℕ).bits := by cases q with
    | zero => rfl
    | pos p => exact hp p
  simpa [Computability.encodeNat] using h (n : Num)
def word (s : List OnlineCRS.Combine.Sym) := s.flatMap EFGData.symBits
theorem word_app (s t) : word (s++t) = word s ++ word t := List.flatMap_append ..
theorem digit_eq (l : Bits) : ((l.map OnlineCRS.Combine.bit).flatMap (fun s =>
    [3,s])).flatMap EFGData.symBits = l.flatMap (fun b => [true,true,false,b]) := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih,List.flatMap_append,OnlineCRS.Combine.bit,EFGData.symBits]
theorem word_nat (n : ℕ) : word (FixpReciprocal.fNat n) = wn n := by
  unfold word FixpReciprocal.fNat FixpReciprocal.frame OnlineCRS.Combine.encNat wn digits
  rw [List.flatMap_append,digit_eq,bits_nat];rfl
theorem word_rat (q : ℚ) :
    word (FixpReciprocal.fRat q) = wr (decide (q.num < 0)) q.num.natAbs q.den := by
  unfold word FixpReciprocal.fRat FixpReciprocal.frame OnlineCRS.Combine.encRat OnlineCRS.Combine.encInt OnlineCRS.Combine.encNat wr digits
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,digit_eq,bits_nat]
  cases h : decide (q.num < 0) <;> simp [OnlineCRS.Combine.bit,EFGData.symBits,List.append_assoc]
theorem word_list {α : Type} (f : α → List OnlineCRS.Combine.Sym) (l : List α) :
    word (FixpReciprocal.fList f l) = wl (fun a => word (f a)) l := by
  rw [FixpReciprocal.fList,word_app,word_nat,wl];simp [word,List.flatMap_assoc]
theorem wn_eq (n : ℕ) : wn n = nm n := by
  simp [wn,nm,digits,frameBits,natLetters,List.flatMap_map,Function.comp_def]
theorem wr_eq (q : ℚ) : wr (decide (q.num<0)) q.num.natAbs q.den = rat q := by
  simp [wr,rat,digits,frameBits,ratLetters,natLetters,List.flatMap_map,List.flatMap_append,Function.comp_def,List.append_assoc]
theorem word_nm (n : ℕ) : word (FixpReciprocal.fNat n) = nm n := (word_nat _).trans (wn_eq _)
theorem word_rq (q : ℚ) : word (FixpReciprocal.fRat q) = rat q := (word_rat _).trans (wr_eq _)
theorem word_seq {α : Type} (f : α → List OnlineCRS.Combine.Sym) (l : List α) :
    word (FixpReciprocal.fList f l) = seq (fun a => word (f a)) l := by
  rw [word_list];unfold wl seq;rw [wn_eq]
end OptCorrEqEFG.T5H.HPC
namespace OptCorrEqEFG.T5H.HPC
open ComputableTidilyInPolyTime
def headN (s : Bits) := natural (first s)
attribute [local fun_prop] pFirst pNatural
theorem pheadN : ComputableTidilyInPolyTime headN encBits encNat := pNatural pFirst
theorem headN_nm (n : ℕ) (s : Bits) : headN (nm n ++ s) = n := by
  unfold headN nm; rw [first_frame, nat_correct]
theorem word_eq (s : List OnlineCRS.Combine.Sym) : word s = s.flatMap EFGData.symBits := rfl
end OptCorrEqEFG.T5H.HPC

end PK_Sol5_HPOLY_Codec


