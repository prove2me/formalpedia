-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.LS.cpu_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:57:42.012806+00:00
-- url     : https://prove2.me/submissions/3a67ccde-041a-496e-992f-a46936a9c38e

import Theorems.hex_e5.hex_80.Thm_FacilityIncompatibilities_UniformMatroid_LS_initFromInput_poly
import Definitions.hex_8c.hex_83.Def_FacilityIncompatibilities_UniformMatroid_LSCpu
import Definitions.hex_3b.hex_f6.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Combinators_TidyNormalForm
import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_e3.hex_c1.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Bounds
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_7b.hex_e3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Int_Binary
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Theorems.hex_dd.hex_46.Thm_FacilityIncompatibilities_UniformMatroid_LS_macroStep_poly
import Definitions.hex_8c.hex_83.Def_FacilityIncompatibilities_UniformMatroid_LSCpu
import Definitions.hex_3b.hex_f6.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Combinators_TidyNormalForm
import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_e3.hex_c1.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Bounds
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_7b.hex_e3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Int_Binary
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_ec.hex_77.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimeBinaryDivision
set_option autoImplicit false
namespace FacilityIncompatibilities.UniformMatroid.LS.PPCc
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open FacilityIncompatibilities.UniformMatroid.LS
lemma natCode_eq_bits : ∀ k : ℕ, QuantumHMMR.natCode k = (k.bits.flatMap fun b => [true, b]) ++ [false]
  | 0 => by simp [QuantumHMMR.natCode]
  | k + 1 => by
    rw [QuantumHMMR.natCode, natCode_eq_bits ((k + 1) / 2)]
    have h := Nat.bits_append_bit ((k + 1) / 2) ((k + 1) % 2 == 1) (by
      intro h0; have : k + 1 < 2 := by omega
      have : k = 0 := by omega
      subst this; rfl)
    have hb : Nat.bit ((k + 1) % 2 == 1) ((k + 1) / 2) = k + 1 := by
      rw [Nat.bit_val]
      rcases Nat.mod_two_eq_zero_or_one (k + 1) with h1 | h1 <;> simp [h1] <;> omega
    rw [hb] at h
    rw [h]; simp
theorem natCode_pt : ComputableTidilyInPolyTime QuantumHMMR.natCode encNat encBits := by
  have h : ComputableTidilyInPolyTime (fun k : ℕ => (k.bits.flatMap fun b => [true, b]) ++ [false])
      encNat encBits := by
    have hl : ComputableTidilyInPolyTime (fun k : ℕ => k.bits) encNat (encList encBool) :=
      bitsToList.comp natBits
    have hf : ComputableTidilyInPolyTime (fun p : ℕ × Bool => [true, p.2]) (encPair encNat encBool)
        (encList encBool) := cons' (const true) (cons' (snd _ _) (const []))
    have hfm := flatMapWithInput (encA := encBool) (encB := encBool)
      (f := fun (_ : ℕ) (b : Bool) => [true, b]) hl hf
    exact bitsAppend (listToBits.comp hfm) (const [false])
  convert h using 1; funext k; exact natCode_eq_bits k
abbrev Q := ℕ × ℕ × ℕ × List Bool × List ℕ
abbrev QE : Q ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encNat (encPair (encList encBool) (encList encNat))))
lemma sat_eq (m : ℕ) (sig : List ℕ) (j : ℕ) :
    sat m sig j = if j < sig.length then sig.getD j 0 else m + 1 := by
  unfold sat
  split_ifs with h
  · simp [List.getElem?_eq_getElem h]
  · simp [List.getElem?_eq_none (show sig.length ≤ j by omega)]
theorem satQ_pt {γ : Type} {encIn : γ ↪ List Bool} {q : γ → Q} {j : γ → ℕ}
    (hq : ComputableTidilyInPolyTime q encIn QE) (hj : ComputableTidilyInPolyTime j encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => sat (q x).2.1 (q x).2.2.2.2 (j x)) encIn encNat := by
  have hsig : ComputableTidilyInPolyTime (fun x => (q x).2.2.2.2) encIn (encList encNat) :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hq)))
  have hm : ComputableTidilyInPolyTime (fun x => (q x).2.1) encIn encUnary :=
    (fst _ _).comp ((snd _ _).comp hq)
  have h : ComputableTidilyInPolyTime
      (fun x => if j x < (q x).2.2.2.2.length then (q x).2.2.2.2.getD (j x) 0 else (q x).2.1 + 1)
      encIn encNat := by
    apply ite_decide
    · exact unary_lt' hj ((length encNat).comp hsig)
    · exact (listGetD (encA := encNat) (encL := encList encNat) 0).comp (hsig.prod hj)
    · exact unary_to_binary.comp (unary_add.comp (hm.prod (const 1)))
  convert h using 1; funext x; exact sat_eq _ _ _
theorem fvecQ_pt {γ : Type} {encIn : γ ↪ List Bool} {q : γ → Q} {i b a : γ → ℕ}
    (hq : ComputableTidilyInPolyTime q encIn QE) (hi : ComputableTidilyInPolyTime i encIn encNat)
    (hb : ComputableTidilyInPolyTime b encIn encUnary) (ha : ComputableTidilyInPolyTime a encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => fvec (q x).1 (q x).2.1 (q x).2.2.1 (q x).2.2.2.2 (i x) (b x) (a x))
      encIn (encList encBool) := by
  unfold fvec
  have hn : ComputableTidilyInPolyTime (fun x => (q x).1) encIn encUnary := (fst _ _).comp hq
  apply mapWithInput (encA := encUnary) (range.comp hn)
  let E := encPair encIn encUnary
  have hq' : ComputableTidilyInPolyTime (fun p : γ × ℕ => q p.1) E QE := hq.comp (fst _ _)
  have hj : ComputableTidilyInPolyTime (fun p : γ × ℕ => p.2) E encUnary := snd _ _
  have hu : ComputableTidilyInPolyTime (fun p : γ × ℕ => (q p.1).2.2.1) E encNat :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hq'))
  have h1 : ComputableTidilyInPolyTime (fun p : γ × ℕ => decide (p.2 < (q p.1).2.2.1)) E encBool :=
    (binary_lt).comp ((unary_to_binary.comp hj).prod hu)
  have h2 : ComputableTidilyInPolyTime
      (fun p : γ × ℕ => decide (sat (q p.1).2.1 (q p.1).2.2.2.2 p.2 = i p.1)) E encBool :=
    decide_eq' (satQ_pt hq' hj) (hi.comp (fst _ _))
  have h3 : ComputableTidilyInPolyTime (fun p : γ × ℕ => decide (p.2 ≠ b p.1)) E encBool :=
    decide_ne hj (hb.comp (fst _ _))
  have h4 : ComputableTidilyInPolyTime (fun p : γ × ℕ => decide (p.2 = a p.1)) E encBool :=
    decide_eq' hj (ha.comp (fst _ _))
  exact bool_or.comp ((bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)).prod h4)
theorem augQ_pt : ComputableTidilyInPolyTime (fun q : Q => augQueries q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    QE (encList encBits) := by
  unfold augQueries
  have hn : ComputableTidilyInPolyTime (fun q : Q => q.1) QE encUnary := fst _ _
  have hp1 : ComputableTidilyInPolyTime (fun q : Q => (List.range q.1).flatMap fun a =>
      (List.range q.1).map fun b => if b < q.2.2.1 ∧ sat q.2.1 q.2.2.2.2 b < q.2.1 then
        fvec q.1 q.2.1 q.2.2.1 q.2.2.2.2 (sat q.2.1 q.2.2.2.2 b) b a else []) QE (encList encBits) := by
    apply flatMapWithInput (encA := encUnary) (range.comp hn)
    apply mapWithInput (encA := encUnary) (range.comp (hn.comp (fst _ _)))
    let E := encPair (encPair QE encUnary) encUnary
    have hq : ComputableTidilyInPolyTime (fun p : (Q × ℕ) × ℕ => p.1.1) E QE := (fst _ _).comp (fst _ _)
    have hb : ComputableTidilyInPolyTime (fun p : (Q × ℕ) × ℕ => p.2) E encUnary := snd _ _
    have ha : ComputableTidilyInPolyTime (fun p : (Q × ℕ) × ℕ => p.1.2) E encUnary := (snd _ _).comp (fst _ _)
    have hsat := satQ_pt hq hb
    have hu : ComputableTidilyInPolyTime (fun p : (Q × ℕ) × ℕ => p.1.1.2.2.1) E encNat :=
      (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hq))
    have hm : ComputableTidilyInPolyTime (fun p : (Q × ℕ) × ℕ => p.1.1.2.1) E encNat :=
      unary_to_binary.comp ((fst _ _).comp ((snd _ _).comp hq))
    apply ite_decide
    · exact decide_and ((binary_lt).comp ((unary_to_binary.comp hb).prod hu)) ((binary_lt).comp (hsat.prod hm))
    · exact listToBits.comp (fvecQ_pt hq hsat hb ha)
    · exact const []
  have hp2 : ComputableTidilyInPolyTime (fun q : Q => (List.range q.1).flatMap fun a =>
      (List.range q.2.1).map fun i => if q.2.2.2.1.getD i false = true then
        fvec q.1 q.2.1 q.2.2.1 q.2.2.2.2 i q.1 a else []) QE (encList encBits) := by
    apply flatMapWithInput (encA := encUnary) (range.comp hn)
    apply mapWithInput (encA := encUnary) (range.comp (((fst _ _).comp (snd _ _)).comp (fst _ _)))
    let E := encPair (encPair QE encUnary) encUnary
    have hq : ComputableTidilyInPolyTime (fun p : (Q × ℕ) × ℕ => p.1.1) E QE := (fst _ _).comp (fst _ _)
    have hi : ComputableTidilyInPolyTime (fun p : (Q × ℕ) × ℕ => p.2) E encUnary := snd _ _
    have ha : ComputableTidilyInPolyTime (fun p : (Q × ℕ) × ℕ => p.1.2) E encUnary := (snd _ _).comp (fst _ _)
    have hX : ComputableTidilyInPolyTime (fun p : (Q × ℕ) × ℕ => p.1.1.2.2.2.1) E (encList encBool) :=
      (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hq)))
    apply ComputableTidilyInPolyTime.cond
    · exact (listGetD (encA := encBool) (encL := encList encBool) false).comp (hX.prod hi)
    · exact listToBits.comp (fvecQ_pt hq (unary_to_binary.comp hi) (hn.comp hq) ha)
    · exact const []
  exact listAppend' (listAppend' hp1 hp2) (const [[]])
attribute [local irreducible] augQueries
theorem toQ_pt : ComputableTidilyInPolyTime
    (fun st : MS => ((st.1.1, st.1.2.1, st.2.1.2.2.1, st.2.2.2.1, st.2.2.2.2.1) : Q)) msEnc QE := by
  unfold msEnc parEnc ctlEnc curEnc candEnc
  fun_prop
theorem done_pt : ComputableTidilyInPolyTime (fun st : MS => st.2.1.2.2.2.2) msEnc encBool := by
  unfold msEnc parEnc ctlEnc curEnc candEnc
  fun_prop
theorem isDone_pt : ComputableTidilyInPolyTime isDone msEnc encBool := done_pt
theorem queries_pt : ComputableTidilyInPolyTime queries msEnc (encList encBits) := by
  have h : ComputableTidilyInPolyTime (fun st : MS => if st.2.1.2.2.2.2 = true then [[]] else
      augQueries st.1.1 st.1.2.1 st.2.1.2.2.1 st.2.2.2.1 st.2.2.2.2.1) msEnc (encList encBits) :=
    ComputableTidilyInPolyTime.cond done_pt (const [[]]) (augQ_pt.comp toQ_pt)
  unfold queries Par.n Par.m
  exact h
theorem outWord_pt : ComputableTidilyInPolyTime outWord msEnc encBits := by
  have hm : ComputableTidilyInPolyTime (fun st : MS => st.1.2.1) msEnc encUnary := by
    unfold msEnc parEnc ctlEnc curEnc candEnc; fun_prop
  have hn : ComputableTidilyInPolyTime (fun st : MS => st.1.1) msEnc encUnary := by
    unfold msEnc parEnc ctlEnc curEnc candEnc; fun_prop
  have hS : ComputableTidilyInPolyTime (fun st : MS => st.2.2.1.1) msEnc (encList encBool) := by
    unfold msEnc parEnc ctlEnc curEnc candEnc; fun_prop
  have hsig : ComputableTidilyInPolyTime (fun st : MS => st.2.2.1.2.2) msEnc (encList encNat) := by
    unfold msEnc parEnc ctlEnc curEnc candEnc; fun_prop
  have h1 : ComputableTidilyInPolyTime (fun st : MS => (List.range st.1.2.1).map fun i => st.2.2.1.1.getD i false)
      msEnc (encList encBool) := by
    apply mapWithInput (encA := encUnary) (range.comp hm)
    exact (listGetD (encA := encBool) (encL := encList encBool) false).comp ((hS.comp (fst _ _)).prod (snd _ _))
  have h2 : ComputableTidilyInPolyTime (fun st : MS => (List.range st.1.1).flatMap fun j =>
      QuantumHMMR.natCode (st.2.2.1.2.2.getD j 0)) msEnc (encList encBool) := by
    apply flatMapWithInput (encA := encUnary) (range.comp hn)
    exact bitsToList.comp (natCode_pt.comp
      ((listGetD (encA := encNat) (encL := encList encNat) 0).comp ((hsig.comp (fst _ _)).prod (snd _ _))))
  have h := listToBits.comp (listAppend' h1 h2)
  convert h using 1
  funext st; rfl
open QAdvFew.PoQOracle.OTM.FiniteControl
theorem frame_pt : ComputableTidilyInPolyTime frame encBits encBits :=
  ComputableTidilyInPolyTime.of_linear (ComputableTidilyInLinearTimeAndSpace.of_frame (fun _ => rfl))
theorem record_pt :
    ComputableTidilyInPolyTime (fun p : Bool × Bool × List Bool × List Bool =>
      OracleDriver.record p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encBool (encPair encBool (encPair encBits encBits))) encBits := by
  have hf := frame_pt
  unfold OracleDriver.record
  fun_prop
theorem respond_pt : ComputableTidilyInPolyTime (fun s : Micro => respond s.1 s.2) microEnc encBits := by
  have hst : ComputableTidilyInPolyTime (fun s : Micro => s.1) microEnc msEnc := fst _ _
  have hans : ComputableTidilyInPolyTime (fun s : Micro => s.2) microEnc (encList encBool) := snd _ _
  have hd := isDone_pt.comp hst
  have ho := outWord_pt.comp hst
  have hq : ComputableTidilyInPolyTime (fun s : Micro => (queries s.1).getD s.2.length []) microEnc encBits :=
    (listGetD (encA := encBits) (encL := encList encBits) []).comp
      ((queries_pt.comp hst).prod ((length encBool).comp hans))
  have he := ComputableTidilyInPolyTime.encode microEnc
  unfold respond
  apply ComputableTidilyInPolyTime.cond hd
  · exact record_pt.comp ((const true).prod ((const false).prod ((const []).prod ho)))
  · exact record_pt.comp ((const false).prod ((const false).prod (hq.prod he)))
theorem advance_pt (a b : ℕ) : ComputableTidilyInPolyTime (fun p : Bool × Micro => advance a b p.1 p.2.1 p.2.2)
    (encPair encBool microEnc) microEnc := by
  let E := encPair encBool microEnc
  have hα : ComputableTidilyInPolyTime (fun p : Bool × Micro => p.1) E encBool := fst _ _
  have hst : ComputableTidilyInPolyTime (fun p : Bool × Micro => p.2.1) E msEnc := (fst _ _).comp (snd _ _)
  have hans : ComputableTidilyInPolyTime (fun p : Bool × Micro => p.2.2) E (encList encBool) :=
    (snd _ _).comp (snd _ _)
  have hans' : ComputableTidilyInPolyTime (fun p : Bool × Micro => p.2.2 ++ [p.1]) E (encList encBool) :=
    listAppend' hans (cons' hα (const []))
  have hmac := (FacilityIncompatibilities.UniformMatroid.LS.macroStep_poly a b).comp (hans'.prod hst)
  unfold advance
  apply ite_decide
  · exact unary_lt' ((length encBool).comp hans') ((length encBits).comp (queries_pt.comp hst))
  · exact hst.prod hans'
  · exact hmac.prod (const [])
def parseStateWord (w : List Bool) : List Bool := (frames (w.drop 3)).tail.headD []
theorem parseStateWord_pt : ComputableTidilyInPolyTime parseStateWord encBits encBits := by
  have hf := computableInDegree_frames.computableInPolyTime.tidy
  unfold parseStateWord
  apply (ComputableTidilyInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp
  apply (ComputableTidilyInPolyTime.tail (encA := encBits) (encL := encList encBits)).comp
  apply hf.comp
  fun_prop
theorem cpu_pt (a b Kc : ℕ) : ComputableTidilyInPolyTime (cpu a b Kc) encBits encBits := by
  have hd := microDec.computableInPolyTime.tidy.comp parseStateWord_pt
  have hr := respond_pt
  have hi := FacilityIncompatibilities.UniformMatroid.LS.initFromInput_poly a b Kc
  have ha := advance_pt a b
  unfold cpu
  apply (ComputableTidilyInPolyTime.headD false).cond
  · apply hr.comp (g := fun w : List Bool => advance a b (w.getD 2 false)
      (microDec.decode (parseStateWord w)).1 (microDec.decode (parseStateWord w)).2)
    apply ha.comp (g := fun w : List Bool => (w.getD 2 false, microDec.decode (parseStateWord w)))
    apply ComputableTidilyInPolyTime.prod
    · fun_prop
    · exact hd
  · apply ComputableTidilyInPolyTime.cond
    · fun_prop
    · exact parseStateWord_pt
    · apply hr.comp (g := fun w : List Bool => (initFromInput a b Kc (w.drop 2), ([] : List Bool)))
      exact (hi.comp (by fun_prop)).prod (const [])
end FacilityIncompatibilities.UniformMatroid.LS.PPCc
namespace FacilityIncompatibilities.UniformMatroid.LS
open Turing.MultiTapeTM
theorem cpu_poly (a b Kc : ℕ) : ComputableInPolyTime (cpu a b Kc) encBits encBits :=
  ComputableInPolyTime.of_tidy (PPCc.cpu_pt a b Kc)
end FacilityIncompatibilities.UniformMatroid.LS
open Turing.MultiTapeTM
open FacilityIncompatibilities.UniformMatroid FacilityIncompatibilities.UniformMatroid.LS
theorem solution (a b Kc : ℕ) : ComputableInPolyTime (cpu a b Kc) encBits encBits := by
  apply FacilityIncompatibilities.UniformMatroid.LS.cpu_poly <;> assumption
