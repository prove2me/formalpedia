-- Prove2me | solution 1 for ContiguousCake597.Approximate.HD.dec_impl
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:56:21.88533+00:00
-- url     : https://prove2.me/submissions/b51d160e-140f-4b83-bbe3-c415af2d22fd

import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Definitions.hex_72.hex_c8.Def_QAlgorithms_ClassicalRationalEncoding
import Definitions.hex_31.hex_f2.Def_ConstrSOSP_encCircuit
import Definitions.hex_3f.hex_3c.Def_ConstrSOSP_Circuit_eval
import Theorems.hex_81.hex_8d.Thm_NadlerCLS_decoder_of_clib
import Definitions.hex_78.hex_ac.Def_ContiguousCake597_Approximate_HDGlue
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Theorems.hex_cf.hex_b9.Thm_CookPvsNP_polyTimeComputable_pairFst
import Theorems.hex_80.hex_c3.Thm_CookPvsNP_polyTimeComputable_tagged_pair

set_option autoImplicit false

namespace ContiguousCake597.TRGBin
open Turing.MultiTapeTM

def evensL (w : List Bool) : List Bool := (List.range (w.length / 2)).map (fun i => w.getD (i + i) false)
def binK (w : List Bool) : ℕ := (evensL w).idxOf false
def binBits (w : List Bool) : List Bool := (List.range (binK w)).map (fun i => w.getD (i + i + 1) false)
def binVal (w : List Bool) : ℕ := ofBits (binBits w)
def binRest (w : List Bool) : List Bool := w.drop (binK w + binK w + 2)

theorem evensL_poly : ComputableTidilyInPolyTime evensL encBits (encList encBool) := by
  unfold evensL
  fun_prop

theorem binK_poly : ComputableTidilyInPolyTime binK encBits encUnary := by
  unfold binK
  have := evensL_poly
  fun_prop

theorem binBits_poly : ComputableTidilyInPolyTime binBits encBits (encList encBool) := by
  unfold binBits
  have := binK_poly
  fun_prop

theorem binRest_poly : ComputableTidilyInPolyTime binRest encBits encBits := by
  unfold binRest
  have := binK_poly
  fun_prop

theorem binVal_poly : ComputableTidilyInPolyTime binVal encBits encNat := by
  unfold binVal
  exact ComputableTidilyInPolyTime.bitsToNat.comp (ComputableTidilyInPolyTime.listToBits.comp binBits_poly)

theorem binRest_le (w : List Bool) : (binRest w).length ≤ w.length := by
  unfold binRest; simp

def pBin (m : ℕ) : List Bool := (m.bits).flatMap (fun b => [true, b]) ++ [false, false]

theorem pBin_poly : ComputableTidilyInPolyTime pBin encNat encBits := by
  unfold pBin
  have hb : ComputableTidilyInPolyTime (fun m : ℕ => m.bits) encNat (encList encBool) :=
    (bits_encList_polyTime encBool).1.tidy.comp ComputableTidilyInPolyTime.natBits
  refine ComputableTidilyInPolyTime.bitsAppend ?_ (ComputableTidilyInPolyTime.const _)
  exact ComputableTidilyInPolyTime.flatMapToBitsWithInput hb (by fun_prop)

theorem pairs_len (bs : List Bool) : (bs.flatMap (fun b => [true, b])).length = bs.length + bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih => simp [List.flatMap_cons, ih]; omega

theorem pairs_get (bs r : List Bool) (i : ℕ) (hi : i < bs.length) :
    (bs.flatMap (fun b => [true, b]) ++ r).getD (i + i) false = true ∧
    (bs.flatMap (fun b => [true, b]) ++ r).getD (i + i + 1) false = bs[i] := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have := ih i (by simpa using hi)
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at this ⊢
      have e1 : i + 1 + (i + 1) = (i + i) + 2 := by omega
      rw [e1, show i + i + 2 + 1 = (i + i + 1) + 2 by omega]
      simpa [List.getD_cons_succ] using this

theorem pairs_after (bs r : List Bool) (j : ℕ) :
    (bs.flatMap (fun b => [true, b]) ++ r).getD (bs.length + bs.length + j) false = r.getD j false := by
  rw [List.getD_append_right]
  · rw [pairs_len]; simp
  · rw [pairs_len]; omega

theorem enc_split (m : ℕ) (r : List Bool) :
    QAlgorithms.LocalHamiltonian.encBin m ++ r = (m.bits).flatMap (fun b => [true, b]) ++ (false :: false :: r) := by
  simp [QAlgorithms.LocalHamiltonian.encBin]

theorem binK_spec (m : ℕ) (r : List Bool) : binK (QAlgorithms.LocalHamiltonian.encBin m ++ r) = m.bits.length := by
  rw [enc_split]
  set bs := m.bits
  set w := bs.flatMap (fun b => [true, b]) ++ (false :: false :: r) with hw
  have hlen : w.length = bs.length + bs.length + 2 + r.length := by
    simp [hw, pairs_len]; omega
  unfold binK List.idxOf
  have hk : bs.length < (evensL w).length := by simp [evensL, hlen]; omega
  rw [List.findIdx_eq hk]
  constructor
  · simp only [evensL, List.getElem_map, List.getElem_range]
    have := pairs_after bs (false :: false :: r) 0
    simp only [add_zero] at this
    rw [this]; simp
  · intro j hj
    simp only [evensL, List.getElem_map, List.getElem_range]
    rw [(pairs_get bs _ j hj).1]; rfl

theorem binBits_spec (m : ℕ) (r : List Bool) : binBits (QAlgorithms.LocalHamiltonian.encBin m ++ r) = m.bits := by
  unfold binBits
  rw [binK_spec]
  apply List.ext_getElem
  · simp
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [enc_split]
  exact (pairs_get _ _ i h2).2

theorem binVal_spec (m : ℕ) (r : List Bool) : binVal (QAlgorithms.LocalHamiltonian.encBin m ++ r) = m := by
  unfold binVal; rw [binBits_spec]; exact LinearChoresCLS.Codec.ofBits_bits m

theorem binRest_spec (m : ℕ) (r : List Bool) : binRest (QAlgorithms.LocalHamiltonian.encBin m ++ r) = r := by
  unfold binRest; rw [binK_spec, enc_split]
  have : (m.bits).flatMap (fun b => [true, b]) ++ (false :: false :: r) =
      ((m.bits).flatMap (fun b => [true, b]) ++ [false, false]) ++ r := by simp
  rw [this, List.drop_left']
  simp [pairs_len]; omega

end ContiguousCake597.TRGBin

set_option autoImplicit false

namespace ContiguousCake597.Approximate.EV
open Turing.MultiTapeTM

abbrev GD := Bool × Bool × ℕ × ℕ

abbrev CD := ℕ × List GD × List ℕ

abbrev eG : GD ↪ List Bool := encPair encBool (encPair encBool (encPair encNat encNat))
abbrev eC : CD ↪ List Bool := encPair encNat (encPair (encList eG) (encList encNat))

def repG : ConstrSOSP.Gate → GD
  | ConstrSOSP.Gate.andG i j => (false, false, i, j)
  | ConstrSOSP.Gate.orG i j => (false, true, i, j)
  | ConstrSOSP.Gate.notG i => (true, false, i, 0)

def repC (C : ConstrSOSP.Circuit) : CD := (C.n, C.gates.map repG, C.outs)

def gateVal (w : List Bool) : GD :=
  (w.getD 0 false, w.getD 1 false, TRGBin.binVal (w.drop 2),
    if w.getD 0 false then 0 else TRGBin.binVal (TRGBin.binRest (w.drop 2)))

def gateRest (w : List Bool) : List Bool :=
  if w.getD 0 false then TRGBin.binRest (w.drop 2) else TRGBin.binRest (TRGBin.binRest (w.drop 2))

def gatesOf (w : List Bool) : List GD × List Bool :=
  LinearChoresCLS.Codec.parseN gateVal gateRest (min (TRGBin.binRest w).length (TRGBin.binVal w))
    (TRGBin.binRest w)

def outsOf (w : List Bool) : List ℕ × List Bool :=
  LinearChoresCLS.Codec.parseN TRGBin.binVal TRGBin.binRest
    (min (TRGBin.binRest w).length (TRGBin.binVal w)) (TRGBin.binRest w)

def parseCirc (w : List Bool) : CD × List Bool :=
  ((TRGBin.binVal w, (gatesOf (TRGBin.binRest w)).1, (outsOf (gatesOf (TRGBin.binRest w)).2).1),
    (outsOf (gatesOf (TRGBin.binRest w)).2).2)

def getB (ws : List Bool) (i : ℕ) : Bool := ws.getD i false

def gateV (ws : List Bool) (g : GD) : Bool :=
  if g.1 then !(getB ws g.2.2.1)
  else if g.2.1 then (getB ws g.2.2.1 || getB ws g.2.2.2) else (getB ws g.2.2.1 && getB ws g.2.2.2)

def stepE (ws : List Bool) (g : GD) : List Bool := ws ++ [gateV ws g]

def wiresL (gs : List GD) (x : List Bool) : List Bool := gs.foldl stepE x

def evalL (c : CD) (x : List Bool) : List Bool :=
  c.2.2.map (fun o => getB (wiresL c.2.1 x) o)

def evalPair (p : List Bool × List Bool) : List Bool :=
  if p.2.headD false then evalL (parseCirc (parseCirc p.1).2).1 p.2.tail
  else evalL (parseCirc p.1).1 p.2.tail

end ContiguousCake597.Approximate.EV

set_option autoImplicit false

namespace ContiguousCake597.Approximate.EV
open QAlgorithms.LocalHamiltonian

theorem gateVal_spec (g : ConstrSOSP.Gate) (r : List Bool) :
    gateVal (ConstrSOSP.encGate g ++ r) = repG g := by
  cases g <;> simp [gateVal, ConstrSOSP.encGate, repG, List.append_assoc, TRGBin.binVal_spec,
    TRGBin.binRest_spec]

theorem gateRest_spec (g : ConstrSOSP.Gate) (r : List Bool) :
    gateRest (ConstrSOSP.encGate g ++ r) = r := by
  cases g <;> simp [gateRest, ConstrSOSP.encGate, List.append_assoc, TRGBin.binRest_spec]

theorem encBin_len (m : ℕ) : 2 ≤ (encBin m).length := by
  simp [encBin]

theorem encGate_len (g : ConstrSOSP.Gate) : 1 ≤ (ConstrSOSP.encGate g).length := by
  cases g <;> simp [ConstrSOSP.encGate]

theorem flatMap_len_ge {β : Type} (enc : β → List Bool) (h : ∀ b, 1 ≤ (enc b).length)
    (xs : List β) : xs.length ≤ (xs.flatMap enc).length := by
  induction xs with
  | nil => simp
  | cons b xs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := h b; omega

theorem iter_spec {α β : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : α → List Bool) (f : α → β) (hval : ∀ b r, val (enc b ++ r) = f b)
    (hrest : ∀ b r, rest (enc b ++ r) = r) (xs : List α) (acc : List β) (r : List Bool) :
    (LinearChoresCLS.Codec.pstep val rest)^[xs.length] (acc, xs.flatMap enc ++ r) =
      (acc ++ xs.map f, r) := by
  induction xs generalizing acc with
  | nil => simp
  | cons b xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [List.flatMap_cons, List.append_assoc, LinearChoresCLS.Codec.pstep, hval, hrest]
    rw [ih]; simp

theorem parseN_full {α β : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : α → List Bool) (f : α → β) (hval : ∀ b r, val (enc b ++ r) = f b)
    (hrest : ∀ b r, rest (enc b ++ r) = r)
    (hlen : ∀ b, 1 ≤ (enc b).length) (xs : List α) (r : List Bool) :
    LinearChoresCLS.Codec.parseN val rest
      (min (TRGBin.binRest (encBin xs.length ++ (xs.flatMap enc ++ r))).length
        (TRGBin.binVal (encBin xs.length ++ (xs.flatMap enc ++ r))))
      (TRGBin.binRest (encBin xs.length ++ (xs.flatMap enc ++ r))) = (xs.map f, r) := by
  rw [TRGBin.binRest_spec, TRGBin.binVal_spec]
  have hm : min (xs.flatMap enc ++ r).length xs.length = xs.length := by
    have := flatMap_len_ge enc hlen xs
    simp only [List.length_append]; omega
  rw [hm]
  unfold LinearChoresCLS.Codec.parseN
  rw [iter_spec val rest enc f hval hrest xs [] r]
  simp

theorem gatesOf_spec (gs : List ConstrSOSP.Gate) (r : List Bool) :
    gatesOf (encBin gs.length ++ (gs.flatMap ConstrSOSP.encGate ++ r)) = (gs.map repG, r) :=
  parseN_full gateVal gateRest ConstrSOSP.encGate repG gateVal_spec gateRest_spec encGate_len gs r

theorem outsOf_spec (os : List ℕ) (r : List Bool) :
    outsOf (encBin os.length ++ (os.flatMap encBin ++ r)) = (os, r) := by
  have := parseN_full TRGBin.binVal TRGBin.binRest encBin id TRGBin.binVal_spec TRGBin.binRest_spec
    (fun m => le_trans (by norm_num) (encBin_len m)) os r
  rw [List.map_id] at this
  exact this

theorem parseCirc_spec (C : ConstrSOSP.Circuit) (r : List Bool) :
    parseCirc (ConstrSOSP.encCircuit C ++ r) = (repC C, r) := by
  have e : ConstrSOSP.encCircuit C ++ r = encBin C.n ++ (encBin C.gates.length ++
      (C.gates.flatMap ConstrSOSP.encGate ++ (encBin C.outs.length ++ (C.outs.flatMap encBin ++ r)))) := by
    simp [ConstrSOSP.encCircuit, List.append_assoc]
  unfold parseCirc
  rw [e, TRGBin.binVal_spec, TRGBin.binRest_spec, gatesOf_spec, outsOf_spec]
  rfl

theorem stepE_repG (ws : List Bool) (g : ConstrSOSP.Gate) :
    stepE ws (repG g) = ws ++ [match g with
      | ConstrSOSP.Gate.andG i j => ws.getD i false && ws.getD j false
      | ConstrSOSP.Gate.orG i j => ws.getD i false || ws.getD j false
      | ConstrSOSP.Gate.notG i => !(ws.getD i false)] := by
  cases g <;> rfl

theorem evalL_spec (C : ConstrSOSP.Circuit) (x : List Bool) : evalL (repC C) x = C.eval x := by
  unfold evalL repC wiresL ConstrSOSP.Circuit.eval
  simp only [List.foldl_map, stepE_repG]
  rfl

theorem evalPair_spec (S P : ConstrSOSP.Circuit) (x : List Bool) :
    evalPair (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P, false :: x) = S.eval x ∧
    evalPair (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P, true :: x) = P.eval x := by
  have h1 := parseCirc_spec S (ConstrSOSP.encCircuit P)
  have h2 := parseCirc_spec P []
  rw [List.append_nil] at h2
  constructor
  · simp only [evalPair, List.headD_cons, Bool.false_eq_true, if_false, List.tail_cons, h1, evalL_spec]
  · simp only [evalPair, List.headD_cons, if_true, List.tail_cons, h1, h2, evalL_spec]

end ContiguousCake597.Approximate.EV

set_option autoImplicit false

namespace ContiguousCake597.Approximate.EV
open Turing.MultiTapeTM

theorem gateVal_poly : ComputableTidilyInPolyTime gateVal encBits eG := by
  unfold gateVal
  have := TRGBin.binVal_poly
  have := TRGBin.binRest_poly
  fun_prop

theorem gateRest_poly : ComputableTidilyInPolyTime gateRest encBits encBits := by
  unfold gateRest
  have := TRGBin.binRest_poly
  fun_prop

theorem gateRest_le (w : List Bool) : (gateRest w).length ≤ w.length := by
  unfold gateRest
  cases w.getD 0 false
  · simp only [Bool.false_eq_true, if_false]
    exact (TRGBin.binRest_le _).trans ((TRGBin.binRest_le _).trans (by simp))
  · simp only [if_true]
    exact (TRGBin.binRest_le _).trans (by simp)

theorem cnt_poly : ComputableTidilyInPolyTime (fun t : List Bool => min (TRGBin.binRest t).length (TRGBin.binVal t))
    encBits encUnary :=
  (ComputableInPolyTime.binary_min_unary'
    (.of_tidy (ComputableTidilyInPolyTime.length_bits.comp TRGBin.binRest_poly))
    (.of_tidy TRGBin.binVal_poly)).tidy

theorem gatesOf_poly : ComputableTidilyInPolyTime gatesOf encBits (encPair (encList eG) encBits) := by
  unfold gatesOf
  exact LinearChoresCLS.Codec.parseN_poly gateVal gateRest gateVal_poly gateRest_poly
    gateRest_le cnt_poly TRGBin.binRest_poly

theorem outsOf_poly : ComputableTidilyInPolyTime outsOf encBits (encPair (encList encNat) encBits) := by
  unfold outsOf
  exact LinearChoresCLS.Codec.parseN_poly TRGBin.binVal TRGBin.binRest TRGBin.binVal_poly TRGBin.binRest_poly
    TRGBin.binRest_le cnt_poly TRGBin.binRest_poly

theorem parseCirc_poly : ComputableTidilyInPolyTime parseCirc encBits (encPair eC encBits) := by
  unfold parseCirc
  have h1 := gatesOf_poly.comp TRGBin.binRest_poly
  have h2 := outsOf_poly.comp (ComputableTidilyInPolyTime.snd _ _ |>.comp h1)
  exact ((TRGBin.binVal_poly.prod ((ComputableTidilyInPolyTime.fst _ _ |>.comp h1).prod
    (ComputableTidilyInPolyTime.fst _ _ |>.comp h2)))).prod (ComputableTidilyInPolyTime.snd _ _ |>.comp h2)

@[fun_prop] theorem getB_poly {γ : Type} {e : γ ↪ List Bool} {l : γ → List Bool} {i : γ → ℕ}
    (hl : ComputableTidilyInPolyTime l e encBits) (hi : ComputableTidilyInPolyTime i e encNat) :
    ComputableTidilyInPolyTime (fun x => getB (l x) (i x)) e encBool := by
  unfold getB
  exact ComputableTidilyInPolyTime.listGetD_binary (encA := encBool) false hl hi

theorem gateV_poly : ComputableTidilyInPolyTime (fun p : List Bool × GD => gateV p.1 p.2)
    (encPair encBits eG) encBool := by
  unfold gateV
  fun_prop

theorem stepE_poly : ComputableTidilyInPolyTime (fun p : List Bool × GD => stepE p.1 p.2)
    (encPair encBits eG) encBits := by
  unfold stepE
  have := gateV_poly
  fun_prop

theorem wiresL_poly : ComputableTidilyInPolyTime (fun p : List GD × List Bool => wiresL p.1 p.2)
    (encPair (encList eG) encBits) encBits := by
  unfold wiresL
  exact ComputableTidilyInPolyTime.foldl_of_bounded_growth (ComputableTidilyInPolyTime.fst _ _)
    (ComputableTidilyInPolyTime.snd _ _) stepE_poly (growth := 1) (fun ws g => by simp [stepE, encBits])

theorem evalL_poly : ComputableTidilyInPolyTime (fun p : CD × List Bool => evalL p.1 p.2)
    (encPair eC encBits) encBits := by
  unfold evalL
  have hw : ComputableTidilyInPolyTime (fun p : CD × List Bool => wiresL p.1.2.1 p.2)
      (encPair eC encBits) encBits :=
    wiresL_poly.comp (f := fun p : List GD × List Bool => wiresL p.1 p.2)
      (g := fun p : CD × List Bool => (p.1.2.1, p.2)) (by fun_prop)
  refine ComputableTidilyInPolyTime.mapToBitsWithInput (enc := encNat)
    (f := fun (p : CD × List Bool) (o : ℕ) => getB (wiresL p.1.2.1 p.2) o) (by fun_prop) ?_
  exact getB_poly (hw.comp (ComputableTidilyInPolyTime.fst _ _)) (ComputableTidilyInPolyTime.snd _ _)

theorem select_poly_gen {X : Type} {eX : X ↪ List Bool} (A : List Bool → X × List Bool)
    (F : X × List Bool → List Bool)
    (hA : ComputableTidilyInPolyTime A encBits (encPair eX encBits))
    (hF : ComputableTidilyInPolyTime F (encPair eX encBits) encBits) :
    ComputableTidilyInPolyTime (fun p : List Bool × List Bool => if p.2.headD false then
      F ((A (A p.1).2).1, p.2.tail) else F ((A p.1).1, p.2.tail)) (encPair encBits encBits) encBits := by
  have h1 := hA.comp (ComputableTidilyInPolyTime.fst encBits encBits)
  have hc1 := (ComputableTidilyInPolyTime.fst eX encBits).comp h1
  have hr := (ComputableTidilyInPolyTime.snd eX encBits).comp h1
  have hc2 := (ComputableTidilyInPolyTime.fst eX encBits).comp (hA.comp hr)
  have ht := ComputableTidilyInPolyTime.bitsTail.comp (ComputableTidilyInPolyTime.snd encBits encBits)
  have hS := hF.comp (hc1.prod ht)
  have hP := hF.comp (hc2.prod ht)
  have hc := (ComputableTidilyInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
    (ComputableTidilyInPolyTime.snd encBits encBits)
  exact ComputableTidilyInPolyTime.cond hc hP hS

theorem evalPair_poly : ComputableTidilyInPolyTime evalPair (encPair encBits encBits) encBits :=
  select_poly_gen parseCirc (fun q : CD × List Bool => evalL q.1 q.2) parseCirc_poly evalL_poly

end ContiguousCake597.Approximate.EV

set_option autoImplicit false

namespace ContiguousCake597.Approximate.EV
open Turing.MultiTapeTM

def pairEnc (s t : List Bool) : List (Option (Bool ⊕ Bool)) :=
  s.map (some ∘ Sum.inl) ++ none :: t.map (some ∘ Sum.inr)

def evalEnc (p : List Bool × List Bool) : List Bool := evalL (parseCirc p.1).1 p.2

theorem evalEnc_spec (C : ConstrSOSP.Circuit) (r x : List Bool) :
    evalEnc (ConstrSOSP.encCircuit C ++ r, x) = C.eval x := by
  simp only [evalEnc, parseCirc_spec, evalL_spec]

theorem evalEnc_poly : ComputableTidilyInPolyTime evalEnc (encPair encBits encBits) encBits := by
  have h := evalL_poly.comp
    (((ComputableTidilyInPolyTime.fst eC encBits).comp
      (parseCirc_poly.comp (ComputableTidilyInPolyTime.fst encBits encBits))).prod
      (ComputableTidilyInPolyTime.snd encBits encBits))
  exact h

def skipCirc (w : List Bool) : List Bool := (parseCirc w).2

theorem skipCirc_spec (C : ConstrSOSP.Circuit) (r : List Bool) :
    skipCirc (ConstrSOSP.encCircuit C ++ r) = r := by
  simp only [skipCirc, parseCirc_spec]

theorem skipCirc_poly : ComputableTidilyInPolyTime skipCirc encBits encBits :=
  (ComputableTidilyInPolyTime.snd eC encBits).comp parseCirc_poly

theorem skipCirc_le (w : List Bool) : (skipCirc w).length ≤ w.length := by
  unfold skipCirc parseCirc outsOf gatesOf
  exact (LinearChoresCLS.Codec.parseN_rest_le _ _ TRGBin.binRest_le _ _).trans
    ((TRGBin.binRest_le _).trans ((LinearChoresCLS.Codec.parseN_rest_le _ _ gateRest_le _ _).trans
      ((TRGBin.binRest_le _).trans (TRGBin.binRest_le _))))

theorem eol_eval_poly : ∃ E : List (Option (Bool ⊕ Bool)) → List Bool,
    CookPvsNP.PolyTimeComputable E ∧
    ∀ (S P : ConstrSOSP.Circuit) (x : List Bool),
      E (pairEnc (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P) (false :: x)) = S.eval x ∧
      E (pairEnc (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P) (true :: x)) = P.eval x := by
  obtain ⟨E, hE, hEe⟩ := NadlerCLS.decoder_of_clib evalPair (.of_tidy evalPair_poly)
  refine ⟨E, hE, fun S P x => ?_⟩
  unfold pairEnc
  rw [hEe, hEe]
  exact evalPair_spec S P x

end ContiguousCake597.Approximate.EV

set_option autoImplicit false

namespace ContiguousCake597.TRGBin
open Turing.MultiTapeTM

def qVal (w : List Bool) : ℚ :=
  if w.headD false then -((binVal w.tail : ℚ) / (binVal (binRest w.tail) : ℚ))
  else (binVal w.tail : ℚ) / (binVal (binRest w.tail) : ℚ)

def qRest (w : List Bool) : List Bool := binRest (binRest w.tail)

theorem encRat_split (q : ℚ) (r : List Bool) :
    QAlgorithms.LocalHamiltonian.encRat q ++ r =
      decide (q.num < 0) :: (QAlgorithms.LocalHamiltonian.encBin q.num.natAbs ++
        (QAlgorithms.LocalHamiltonian.encBin q.den ++ r)) := by
  unfold QAlgorithms.LocalHamiltonian.encRat QAlgorithms.LocalHamiltonian.encInt
  by_cases h : q.num < 0 <;> simp [h]

theorem qVal_spec (q : ℚ) (r : List Bool) :
    qVal (QAlgorithms.LocalHamiltonian.encRat q ++ r) = q := by
  rw [encRat_split]
  unfold qVal
  simp only [List.headD_cons, List.tail_cons, binVal_spec, binRest_spec]
  by_cases h : q.num < 0
  · simp only [h, decide_true, if_true]
    have : ((q.num.natAbs : ℕ) : ℚ) = -(q.num : ℚ) := by
      have h2 : ((q.num.natAbs : ℕ) : ℤ) = -q.num := by omega
      rw [show ((q.num.natAbs : ℕ) : ℚ) = (((q.num.natAbs : ℕ) : ℤ) : ℚ) by rw [Int.cast_natCast], h2]
      push_cast; ring
    rw [this, neg_div, neg_neg, Rat.num_div_den]
  · simp only [h, decide_false]
    have : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      have h2 : ((q.num.natAbs : ℕ) : ℤ) = q.num := by omega
      rw [show ((q.num.natAbs : ℕ) : ℚ) = (((q.num.natAbs : ℕ) : ℤ) : ℚ) by rw [Int.cast_natCast], h2]
    simp only [Bool.false_eq_true, if_false]
    rw [this, Rat.num_div_den]

theorem qRest_spec (q : ℚ) (r : List Bool) :
    qRest (QAlgorithms.LocalHamiltonian.encRat q ++ r) = r := by
  rw [encRat_split]; unfold qRest; simp [binRest_spec]

theorem qRest_le (w : List Bool) : (qRest w).length ≤ w.length := by
  unfold qRest
  exact (binRest_le _).trans ((binRest_le _).trans (by simp))

theorem qRest_poly : ComputableTidilyInPolyTime qRest encBits encBits := by
  unfold qRest
  exact binRest_poly.comp (binRest_poly.comp ComputableTidilyInPolyTime.bitsTail)

open Encoding (encRat) in
theorem qVal_poly : ComputableInPolyTime qVal encBits encRat := by
  unfold qVal
  have ha : ComputableInPolyTime (fun w : List Bool => binVal w.tail) encBits encNat :=
    .of_tidy (binVal_poly.comp ComputableTidilyInPolyTime.bitsTail)
  have hd : ComputableInPolyTime (fun w : List Bool => binVal (binRest w.tail)) encBits encNat :=
    .of_tidy (binVal_poly.comp (binRest_poly.comp ComputableTidilyInPolyTime.bitsTail))
  have hs : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
    .of_tidy (ComputableTidilyInPolyTime.headD (encA := encBool) false)
  have hq := ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_natCast' ha)
    (ComputableInPolyTime.rat_natCast' hd)
  exact .of_tidy (ComputableTidilyInPolyTime.cond hs.tidy
    (ComputableInPolyTime.rat_neg' hq).tidy hq.tidy)

def pRat (q : ℚ) : List Bool := decide (q.num < 0) :: (pBin q.num.natAbs ++ pBin q.den)

theorem pRat_eq (q : ℚ) : pRat q = QAlgorithms.LocalHamiltonian.encRat q := by
  have := encRat_split q []
  simp only [List.append_nil] at this
  rw [this]; rfl

open Encoding (encRat) in
theorem pRat_poly : ComputableTidilyInPolyTime pRat encRat encBits := by
  unfold pRat
  have hnum := (ComputableInPolyTime.rat_num' (ComputableInPolyTime.id' (encIn := encRat))).tidy
  have hden := (ComputableInPolyTime.rat_den' (ComputableInPolyTime.id' (encIn := encRat))).tidy
  exact ComputableTidilyInPolyTime.bitsCons (ComputableTidilyInPolyTime.intBin_isNeg.comp hnum)
    (ComputableTidilyInPolyTime.bitsAppend (pBin_poly.comp (ComputableTidilyInPolyTime.intBin_natAbs.comp hnum))
      (pBin_poly.comp hden))

end ContiguousCake597.TRGBin

set_option autoImplicit false

namespace ContiguousCake597.TRGBin
open Turing.MultiTapeTM
open Encoding (encRat)

def nN (n : ℕ) : ℕ := 32 * ((n + 1) * (n + 1))
def nB (n : ℕ) : ℕ := 40 * nN n

def decZ (n : ℕ) (c : ℚ) (v : ℕ) : ℚ :=
  min 1 (max 0 (((nN n * nB n : ℕ) : ℚ) * c - (((v + 1) * (32 * (n + 1)) : ℕ) : ℚ) * ((nB n : ℕ) : ℚ) + 13/2))

def outZ (x : ℕ × List ℚ) (v : ℕ) : ℚ := decZ x.1 (x.2.getD ((v + 1) * (32 * (x.1 + 1))) 0) v

theorem nN_poly {α : Type} {e : α ↪ List Bool} {f : α → ℕ} (hf : ComputableTidilyInPolyTime f e encNat) :
    ComputableTidilyInPolyTime (fun x => nN (f x)) e encNat := by
  unfold nN
  have h1 : ComputableTidilyInPolyTime (fun x => f x + 1) e encNat :=
    ComputableTidilyInPolyTime.binary_add' hf (ComputableTidilyInPolyTime.const 1)
  exact ComputableTidilyInPolyTime.binary_mul' (ComputableTidilyInPolyTime.const 32)
    (ComputableTidilyInPolyTime.binary_mul' h1 h1)

theorem nB_poly {α : Type} {e : α ↪ List Bool} {f : α → ℕ} (hf : ComputableTidilyInPolyTime f e encNat) :
    ComputableTidilyInPolyTime (fun x => nB (f x)) e encNat := by
  unfold nB
  exact ComputableTidilyInPolyTime.binary_mul' (ComputableTidilyInPolyTime.const 40) (nN_poly hf)

theorem outZ_poly : ComputableTidilyInPolyTime (fun p : (ℕ × List ℚ) × ℕ => outZ p.1 p.2)
    (encPair (encPair encNat (encList encRat)) encUnary) encRat := by
  unfold outZ decZ
  have hn : ComputableTidilyInPolyTime (fun p : (ℕ × List ℚ) × ℕ => p.1.1)
      (encPair (encPair encNat (encList encRat)) encUnary) encNat := by fun_prop
  have hl : ComputableTidilyInPolyTime (fun p : (ℕ × List ℚ) × ℕ => p.1.2)
      (encPair (encPair encNat (encList encRat)) encUnary) (encList encRat) := by fun_prop
  have hv : ComputableTidilyInPolyTime (fun p : (ℕ × List ℚ) × ℕ => p.2 + 1)
      (encPair (encPair encNat (encList encRat)) encUnary) encNat :=
    ComputableTidilyInPolyTime.binary_add'
      (ComputableTidilyInPolyTime.unary_to_binary.comp (ComputableTidilyInPolyTime.snd _ _))
      (ComputableTidilyInPolyTime.const 1)
  have hR : ComputableTidilyInPolyTime (fun p : (ℕ × List ℚ) × ℕ => 32 * (p.1.1 + 1))
      (encPair (encPair encNat (encList encRat)) encUnary) encNat :=
    ComputableTidilyInPolyTime.binary_mul' (ComputableTidilyInPolyTime.const 32)
      (ComputableTidilyInPolyTime.binary_add' hn (ComputableTidilyInPolyTime.const 1))
  have ha := ComputableTidilyInPolyTime.binary_mul' hv hR
  have hc := ComputableTidilyInPolyTime.listGetD_binary (encA := encRat) (0 : ℚ) hl ha
  have hL := ComputableTidilyInPolyTime.binary_mul' (nN_poly hn) (nB_poly hn)
  have hb := nB_poly hn
  have hq : ComputableInPolyTime (fun p : (ℕ × List ℚ) × ℕ =>
      ((nN p.1.1 * nB p.1.1 : ℕ) : ℚ) * p.1.2.getD ((p.2 + 1) * (32 * (p.1.1 + 1))) 0 -
        (((p.2 + 1) * (32 * (p.1.1 + 1)) : ℕ) : ℚ) * ((nB p.1.1 : ℕ) : ℚ) + 13/2)
      (encPair (encPair encNat (encList encRat)) encUnary) encRat :=
    ComputableInPolyTime.rat_add'
      (ComputableInPolyTime.rat_sub'
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_natCast' (.of_tidy hL)) (.of_tidy hc))
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_natCast' (.of_tidy ha))
          (ComputableInPolyTime.rat_natCast' (.of_tidy hb))))
      (ComputableInPolyTime.const _)
  exact (ComputableInPolyTime.rat_min' (ComputableInPolyTime.const _)
    (ComputableInPolyTime.rat_max' (ComputableInPolyTime.const _) hq)).tidy

def csOf (t : List Bool) : List ℚ :=
  (LinearChoresCLS.Codec.parseN qVal qRest (min (binRest t).length (binVal t)) (binRest t)).1

theorem csOf_poly : ComputableTidilyInPolyTime csOf encBits (encList encRat) := by
  unfold csOf
  have hcnt : ComputableTidilyInPolyTime (fun t : List Bool => min (binRest t).length (binVal t))
      encBits encUnary :=
    (ComputableInPolyTime.binary_min_unary' (.of_tidy (ComputableTidilyInPolyTime.length_bits.comp binRest_poly))
      (.of_tidy binVal_poly)).tidy
  exact (LinearChoresCLS.Codec.parseN_poly qVal qRest qVal_poly.tidy qRest_poly qRest_le hcnt binRest_poly).fst'

def xOf (p : List Bool × List Bool) : ℕ × List ℚ := (binVal p.1, csOf p.2)

theorem xOf_poly : ComputableTidilyInPolyTime xOf (encPair encBits encBits) (encPair encNat (encList encRat)) :=
  (binVal_poly.comp (ComputableTidilyInPolyTime.fst _ _)).prod (csOf_poly.comp (ComputableTidilyInPolyTime.snd _ _))

def zsOf (p : List Bool × List Bool) : List ℚ :=
  (List.range (min p.1.length (binVal p.1))).map (fun v => outZ (xOf p) v)

theorem zsOf_poly : ComputableTidilyInPolyTime zsOf (encPair encBits encBits) (encList encRat) := by
  unfold zsOf
  have hnU : ComputableTidilyInPolyTime (fun p : List Bool × List Bool => min p.1.length (binVal p.1))
      (encPair encBits encBits) encUnary :=
    (ComputableInPolyTime.binary_min_unary' (.of_tidy (ComputableTidilyInPolyTime.length_bits.comp
      (ComputableTidilyInPolyTime.fst _ _))) (.of_tidy (binVal_poly.comp (ComputableTidilyInPolyTime.fst _ _)))).tidy
  have hlist := ComputableTidilyInPolyTime.range.comp hnU
  have hf : ComputableTidilyInPolyTime (fun q : (List Bool × List Bool) × ℕ => outZ (xOf q.1) q.2)
      (encPair (encPair encBits encBits) encUnary) encRat :=
    ComputableTidilyInPolyTime.comp (f := fun p : (ℕ × List ℚ) × ℕ => outZ p.1 p.2)
      (g := fun q : (List Bool × List Bool) × ℕ => (xOf q.1, q.2)) outZ_poly
      (ComputableTidilyInPolyTime.prod (f := fun q : (List Bool × List Bool) × ℕ => xOf q.1)
        (g := fun q : (List Bool × List Bool) × ℕ => q.2)
        (ComputableTidilyInPolyTime.comp (f := xOf) (g := fun q : (List Bool × List Bool) × ℕ => q.1) xOf_poly
          (ComputableTidilyInPolyTime.fst _ _)) (ComputableTidilyInPolyTime.snd _ _))
  exact ComputableTidilyInPolyTime.mapWithInput (f := fun p v => outZ (xOf p) v) hlist hf

def hdec (p : List Bool × List Bool) : List Bool := pBin (binVal p.1) ++ (zsOf p).flatMap pRat

theorem hdec_poly : ComputableInPolyTime hdec (encPair encBits encBits) encBits := by
  unfold hdec
  have hp : ComputableTidilyInPolyTime (fun q : (List Bool × List Bool) × ℚ => pRat q.2)
      (encPair (encPair encBits encBits) encRat) encBits :=
    pRat_poly.comp (ComputableTidilyInPolyTime.snd _ _)
  have hflat := ComputableTidilyInPolyTime.flatMapToBitsWithInput (f := fun _ q => pRat q) zsOf_poly hp
  exact .of_tidy (ComputableTidilyInPolyTime.bitsAppend
    (pBin_poly.comp (binVal_poly.comp (ComputableTidilyInPolyTime.fst _ _))) hflat)

end ContiguousCake597.TRGBin

set_option autoImplicit false

namespace ContiguousCake597.Approximate.HD.HTD
open Turing.MultiTapeTM

def W0 (n : ℕ) : ℕ := 64 * (24 * 2 ^ n + 5) + 1

def aOf (n : ℕ) : ℕ := (List.range (n + 12)).countP (fun k => decide (8 < fstep^[k] (W0 n)))

def bitAt (bs : List Bool) (i : ℕ) : Bool := bs.getD (min i (bs.length - 1)) false

def ptv (bs : List Bool) (N c i : ℕ) : ℕ :=
  max 1 (((List.range 8).map (fun j => bitAt bs (pcLeaf N 8 c i j))).count true)

def stepW (y : ℕ) (p : ℕ × ℕ) : ℕ := min (fcell ((p.1 + 1) / 3) y p.2) p.1

def wPairs (bs : List Bool) (N n c : ℕ) : List (ℕ × ℕ) :=
  (List.range (aOf n)).reverse.map (fun k => (fstep^[k] (W0 n), min (ptv bs N c (3 + k)) 8))

def walkP (bs : List Bool) (N n c : ℕ) : ℕ :=
  (wPairs bs N n c).foldl stepW (min (ptv bs N c 0) (fstep^[aOf n] (W0 n)))

def candN (bs : List Bool) (N n c : ℕ) : ℕ :=
  ((min ((walkP bs N n c - 1) / 64) (24 * 2 ^ n + 5 - 1) + 1) / 4 - 1) / 6

def candB (bs : List Bool) (N n c : ℕ) : List Bool :=
  (List.range n).map (fun i => (candN bs N n c).testBit i)

def okB (cS cP : EV.CD) (n : ℕ) (x : List Bool) : Bool :=
  decide (EV.evalL cP (EV.evalL cS x) ≠ x) ||
    (decide (EV.evalL cS (EV.evalL cP x) ≠ x) && decide (x ≠ List.replicate n false))

abbrev X := List Bool × List Bool

def cS (p : X) : EV.CD := (EV.parseCirc p.2).1
def cP (p : X) : EV.CD := (EV.parseCirc (EV.parseCirc p.2).2).1
def tOf (p : X) : List Bool := (EV.parseCirc (EV.parseCirc p.2).2).2
def nU (p : X) : ℕ := min (tOf p).length (cS p).1
def NB (p : X) : ℕ := (EV.parseCirc p.1).1.1 / 8
def KU (p : X) : ℕ := min (tOf p).length (3 * NB p * 64)
def bsOf (p : X) : List Bool := (TRGBin.csOf (tOf p)).map (fun r => decide ((11 / 12 : ℚ) ≤ r))

def core (p : X) : List Bool :=
  (((List.range (KU p)).map (fun c => candB (bsOf p) (NB p) (nU p) c)).find?
    (fun x => okB (cS p) (cP p) (nU p) x)).getD (List.replicate (nU p) false)

end ContiguousCake597.Approximate.HD.HTD

set_option autoImplicit false

namespace ContiguousCake597.Approximate.HD.HTD

theorem hf_xAt {n : ℕ} (x : Fin n → ℕ) (i : ℕ) (h : i < n) : xAt x i = x ⟨i, h⟩ := dif_pos h

theorem hf_wAt (I : SSInst) (i : ℕ) (h : i < I.N) : wAt I i = I.w ⟨i, h⟩ := dif_pos h

theorem hf_af_w_lt (I : SSInst) (i : ℕ) (r : Fin (I.N + 1)) (h : r.val < I.N) :
    (applyFold I i).w r = if r.val = i then fstep (I.w ⟨r.val, h⟩) else I.w ⟨r.val, h⟩ := dif_pos h

theorem hf_af_w_last (I : SSInst) (i : ℕ) : (applyFold I i).w (Fin.last I.N) = 8 :=
  dif_neg (by simp)

theorem hf_foldList_append (l1 l2 : List ℕ) : ∀ I : SSInst,
    foldList I (l1 ++ l2) = foldList (foldList I l1) l2 := by
  induction l1 with
  | nil => intro I; rfl
  | cons i is ih => intro I; exact ih (applyFold I i)

theorem hf_foldList_N (l : List ℕ) : ∀ I : SSInst, (foldList I l).N = I.N + l.length := by
  induction l with
  | nil => intro I; rfl
  | cons i is ih =>
    intro I
    show (foldList (applyFold I i) is).N = _
    rw [ih]; show I.N + 1 + is.length = I.N + (is.length + 1); omega

theorem hf_wAt_af (I : SSInst) (i q : ℕ) :
    wAt (applyFold I i) q =
      if q < I.N then (if q = i then fstep (wAt I q) else wAt I q) else if q = I.N then 8 else 0 := by
  by_cases h : q < I.N
  · rw [hf_wAt (applyFold I i) q (show q < I.N + 1 by omega), if_pos h, hf_wAt I q h]
    exact hf_af_w_lt I i ⟨q, _⟩ h
  · rw [if_neg h]
    by_cases h' : q = I.N
    · subst h'
      rw [if_pos rfl, hf_wAt (applyFold I i) I.N (show I.N < I.N + 1 by omega)]
      exact hf_af_w_last I i
    · rw [if_neg h']
      unfold wAt
      rw [dif_neg]
      show ¬ q < I.N + 1
      omega

theorem hf_wAt_rep (i n : ℕ) : ∀ I : SSInst, i < I.N → ∀ q,
    wAt (foldList I (List.replicate n i)) q =
      if q < I.N then (if q = i then fstep^[n] (wAt I q) else wAt I q)
        else if q < I.N + n then 8 else 0 := by
  induction n with
  | zero =>
    intro I _ q
    show wAt I q = _
    by_cases h : q < I.N
    · rw [if_pos h]; split_ifs <;> rfl
    · rw [if_neg h, if_neg (by omega)]; unfold wAt; rw [dif_neg h]
  | succ n ih =>
    intro I hi q
    show wAt (foldList (applyFold I i) (List.replicate n i)) q = _
    rw [ih (applyFold I i) (by show i < I.N + 1; omega) q]
    show (if q < I.N + 1 then (if q = i then fstep^[n] (wAt (applyFold I i) q)
      else wAt (applyFold I i) q) else if q < I.N + 1 + n then 8 else 0) = _
    rw [hf_wAt_af, Function.iterate_succ_apply]
    split_ifs <;> first | rfl | omega

theorem hf_ofFn_getD (I : SSInst) (k : ℕ) : (List.ofFn I.w).getD k 0 = wAt I k := by
  unfold wAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : k < I.N
  · rw [dif_pos h]; simp [h]
  · rw [dif_neg h]; simp [h]

theorem unfold_untouched (l : List ℕ) : ∀ (I : SSInst) (x : Fin (foldList I l).N → ℕ) (q : ℕ)
    (hq : q < I.N), (∀ i ∈ l, i ≠ q) → unfoldList I l x ⟨q, hq⟩ = xAt x q := by
  induction l with
  | nil =>
    intro I x q hq _
    exact (hf_xAt x q hq).symm
  | cons i is ih =>
    intro I x q hq hl
    show backFold I i (unfoldList (applyFold I i) is x) ⟨q, hq⟩ = _
    unfold backFold
    dsimp only
    rw [if_neg (fun h => hl i (by simp) h.symm)]
    exact ih (applyFold I i) x q (show q < I.N + 1 by omega) (fun j hj => hl j (by simp [hj]))

def walkC : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ
  | _, _, 0, x => x 0
  | W, N0, a + 1, x => min (fcell ((W + 1) / 3) (walkC (fstep W) (N0 + 1) a x) (x N0)) W

theorem unfold_rep0 (a : ℕ) : ∀ (I : SSInst) (h0 : 0 < I.N) (r : List ℕ)
    (hr : ∀ i ∈ r, i ≠ 0 ∧ i < I.N) (x : Fin (foldList I (List.replicate a 0 ++ r)).N → ℕ),
    unfoldList I (List.replicate a 0 ++ r) x ⟨0, h0⟩ = walkC (wAt I 0) I.N a (xAt x) := by
  induction a with
  | zero =>
    intro I h0 r hr x
    exact unfold_untouched r I x 0 h0 (fun i hi => (hr i hi).1)
  | succ a ih =>
    intro I h0 r hr
    show ∀ x : Fin (foldList (applyFold I 0) (List.replicate a (0:ℕ) ++ r)).N → ℕ,
      backFold I 0 (unfoldList (applyFold I 0) (List.replicate a (0:ℕ) ++ r) x) ⟨0, h0⟩ =
        walkC (wAt I 0) I.N (a + 1) (xAt x)
    intro x
    unfold backFold
    dsimp only
    rw [if_pos rfl, walkC]
    have h1 : xAt (unfoldList (applyFold I 0) (List.replicate a (0:ℕ) ++ r) x) 0 =
        walkC (fstep (wAt I 0)) (I.N + 1) a (xAt x) := by
      refine (dif_pos (show 0 < I.N + 1 by omega)).trans ?_
      have := ih (applyFold I 0) (show 0 < I.N + 1 by omega) r
        (fun i hi => ⟨(hr i hi).1, by have := (hr i hi).2; show i < I.N + 1; omega⟩) x
      refine this.trans ?_
      have e : wAt (applyFold I 0) 0 = fstep (wAt I 0) := by
        rw [hf_wAt_af, if_pos h0, if_pos rfl]
      rw [e]
      rfl
    have h2 : unfoldList (applyFold I 0) (List.replicate a (0:ℕ) ++ r) x (Fin.last I.N) = xAt x I.N := by
      have := unfold_untouched (List.replicate a (0:ℕ) ++ r) (applyFold I 0) x I.N
        (show I.N < I.N + 1 by omega) (fun i hi => by
          rcases List.mem_append.1 hi with h | h
          · rw [(List.mem_replicate.1 h).2]; omega
          · have := (hr i h).2; omega)
      exact this
    exact congrArg (fun t => min t (wAt I 0)) (congrArg₂ (fcell ((wAt I 0 + 1) / 3)) h1 h2)

theorem unfold_rep0' (a : ℕ) (I : SSInst) (h0 : 0 < I.N) (r : List ℕ)
    (hr : ∀ i ∈ r, i ≠ 0 ∧ i < I.N) (l : List ℕ) (hl : l = List.replicate a 0 ++ r)
    (x : Fin (foldList I l).N → ℕ) :
    unfoldList I l x ⟨0, h0⟩ = walkC (wAt I 0) I.N a (xAt x) := by
  subst hl
  exact unfold_rep0 a I h0 r hr x

theorem walkC_list (a : ℕ) : ∀ (W N0 : ℕ) (x : ℕ → ℕ),
    walkC W N0 a x = ((List.range a).reverse.map (fun k => (fstep^[k] W, x (N0 + k)))).foldl
      stepW (x 0) := by
  induction a with
  | zero => intro W N0 x; rfl
  | succ a ih =>
    intro W N0 x
    rw [walkC, ih, List.range_succ_eq_map, List.reverse_cons, List.map_append, List.foldl_append,
      List.map_reverse, List.map_reverse, List.map_map]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Function.comp_def,
      Function.iterate_succ_apply, Function.iterate_zero, id_eq, Nat.add_zero, stepW]
    have e : (fun k => (fstep^[k] (fstep W), x (N0 + 1 + k))) =
        (fun k : ℕ => (fstep^[k] (fstep W), x (N0 + k.succ))) := by
      funext k; congr 2; omega
    rw [e]

end ContiguousCake597.Approximate.HD.HTD

set_option autoImplicit false

namespace ContiguousCake597.Approximate.HD.HTD

theorem nfold_le_pow (m : ℕ) : ∀ W, W < 2 ^ m → nfold W ≤ m := by
  induction m with
  | zero =>
    intro W hW
    have : W = 0 := by simpa using hW
    subst this; rw [nfold]; simp
  | succ m ih =>
    intro W hW
    rw [nfold]
    by_cases h8 : W ≤ 8
    · rw [dif_pos h8]; omega
    · rw [dif_neg h8]
      by_cases h20 : 20 ≤ W
      · have : fstep W < 2 ^ m := by
          unfold fstep; rw [pow_succ] at hW; omega
        have := ih _ this; omega
      · have hm : 4 ≤ m + 1 := by
          by_contra hc
          have : 2 ^ (m + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : nfold (fstep W) ≤ 1 := by
          have hf : fstep W ≤ 9 := by unfold fstep; omega
          rw [nfold]
          by_cases h' : fstep W ≤ 8
          · rw [dif_pos h']; omega
          · rw [dif_neg h']
            have : fstep W = 9 := by omega
            rw [this, nfold]; simp [fstep, nfold]
        omega

theorem nfold_ge (k : ℕ) : ∀ W, 3 ^ (k + 2) ≤ W → k ≤ nfold W := by
  induction k with
  | zero => intro W _; omega
  | succ k ih =>
    intro W hW
    have h9 : 9 ≤ 3 ^ (k + 1 + 2) := by
      have : 3 ^ 2 ≤ 3 ^ (k + 1 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    rw [nfold, dif_neg (by omega)]
    have : 3 ^ (k + 2) ≤ fstep W := by
      unfold fstep
      have e : 3 ^ (k + 1 + 2) = 3 ^ (k + 2) * 3 := by rw [← pow_succ]
      have : 3 ^ (k + 2) ≤ (W + 1) / 3 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
      omega
    have := ih _ this; omega

theorem fstep_le8 (W : ℕ) (h : W ≤ 8) : fstep W ≤ 8 := by unfold fstep; omega

theorem iter_le8 (k W : ℕ) (h : W ≤ 8) : fstep^[k] W ≤ 8 := by
  induction k generalizing W with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih _ (fstep_le8 W h)

theorem hf_nfold_le (W : ℕ) : fstep^[nfold W] W ≤ 8 := by
  induction W using Nat.strong_induction_on with
  | _ W ih =>
    rw [nfold]
    by_cases h : W ≤ 8
    · rw [dif_pos h]; exact h
    · rw [dif_neg h, Function.iterate_succ_apply]
      exact ih _ (by unfold fstep; omega)

theorem iter_gt8 (W : ℕ) : ∀ k, k < nfold W → 8 < fstep^[k] W := by
  induction W using Nat.strong_induction_on with
  | _ W ih =>
    intro k hk
    rw [nfold] at hk
    by_cases h : W ≤ 8
    · rw [dif_pos h] at hk; omega
    · rw [dif_neg h] at hk
      cases k with
      | zero => simp; omega
      | succ k =>
        rw [Function.iterate_succ_apply]
        exact ih _ (by unfold fstep; omega) k (by omega)

theorem iter_gt8_iff (W k : ℕ) : 8 < fstep^[k] W ↔ k < nfold W := by
  constructor
  · intro h
    by_contra hc
    have e : fstep^[k] W = fstep^[k - nfold W] (fstep^[nfold W] W) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    have := iter_le8 (k - nfold W) _ (hf_nfold_le W)
    omega
  · exact iter_gt8 W k

theorem countP_range_lt (a B : ℕ) : (List.range B).countP (fun k => decide (k < a)) = min B a := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil]
    by_cases h : B < a
    · simp [h]; omega
    · simp [h]; omega

theorem W0_lt (n : ℕ) : W0 n < 2 ^ (n + 11) := by
  unfold W0
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [pow_add]; norm_num; omega

theorem nfold_W0_le (n : ℕ) : nfold (W0 n) ≤ n + 11 := nfold_le_pow _ _ (W0_lt n)

theorem aOf_eq (n : ℕ) : aOf n = nfold (W0 n) := by
  unfold aOf
  have : (fun k => decide (8 < fstep^[k] (W0 n))) = (fun k => decide (k < nfold (W0 n))) := by
    funext k; simp only [iter_gt8_iff]
  rw [this, countP_range_lt]
  have := nfold_W0_le n
  omega

theorem n_le_nfold (n : ℕ) : n ≤ 2 * nfold (W0 n) + 5 := by
  have hk := nfold_ge ((n - 4) / 2) (W0 n) (by
    have h1 : 3 ^ ((n - 4) / 2 + 2) ≤ 4 ^ ((n - 4) / 2 + 2) :=
      Nat.pow_le_pow_left (by norm_num) _
    have h2 : 4 ^ ((n - 4) / 2 + 2) = 2 ^ (2 * ((n - 4) / 2 + 2)) := by
      rw [pow_mul]; norm_num
    have h3 : 2 ^ (2 * ((n - 4) / 2 + 2)) ≤ 2 ^ (n + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ (n + 4) ≤ W0 n := by
      unfold W0; rw [pow_add]; norm_num; omega
    omega)
  omega

def bsZ (gs : List KG) (z : Fin (kcompile gs).n → ℚ) : List Bool :=
  ((List.finRange (kcompile gs).n).map z).map (fun r => decide ((11 / 12 : ℚ) ≤ r))

theorem decQ_getD (r : ℚ) : (decQ (1 / 12) r).getD false = decide ((11 / 12 : ℚ) ≤ r) := by
  unfold decQ
  by_cases h1 : r ≤ 1 / 12
  · rw [if_pos h1]
    have : ¬ (11 / 12 : ℚ) ≤ r := by intro h; linarith
    simp [this]
  · rw [if_neg h1]
    by_cases h2 : (1 : ℚ) - 1 / 12 ≤ r
    · rw [if_pos h2]
      have : (11 / 12 : ℚ) ≤ r := by linarith
      simp [this]
    · rw [if_neg h2]
      have : ¬ (11 / 12 : ℚ) ≤ r := by intro h; apply h2; linarith
      simp [this]

theorem bsZ_length (gs : List KG) (z : Fin (kcompile gs).n → ℚ) :
    (bsZ gs z).length = 11 * gs.length + 1 := by
  simp only [bsZ, List.length_map, List.length_finRange]; rfl

theorem bit_eq (gs : List KG) (z : Fin (kcompile gs).n → ℚ) (j : ℕ) :
    (decQ (1 / 12) (z (kidx gs j))).getD false = bitAt (bsZ gs z) j := by
  rw [decQ_getD]
  unfold bitAt bsZ
  simp only [List.length_map, List.length_finRange]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_getElem (by simp only [List.length_finRange, kcompile]; omega)]
  simp only [kidx, kcompile]
  simp only [Option.map_some, Option.getD_some, List.getElem_finRange, Fin.cast_mk]
  congr 3

theorem plan_eq (C : ColInst) : foldPlan (List.ofFn (plSS C).w) =
    List.replicate (nfold (wAt (plSS C) 0)) 0 ++
      (List.replicate (nfold (wAt (plSS C) 1)) 1 ++ List.replicate (nfold (wAt (plSS C) 2)) 2) := by
  unfold foldPlan
  rw [List.length_ofFn]
  show (List.range 3).flatMap _ = _
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, hf_ofFn_getD, List.append_nil]

theorem wAt_three (I : SSInst) (hN : I.N = 3) (a b c q : ℕ) (hq : q = 0 ∨ (3 ≤ q ∧ q < 3 + a)) :
    wAt (foldList (foldList (foldList I (List.replicate a 0)) (List.replicate b 1))
      (List.replicate c 2)) q = if q = 0 then fstep^[a] (wAt I 0) else 8 := by
  have h1 : (foldList I (List.replicate a 0)).N = 3 + a := by
    rw [hf_foldList_N, hN]; simp
  have h2 : (foldList (foldList I (List.replicate a 0)) (List.replicate b 1)).N = 3 + a + b := by
    rw [hf_foldList_N, h1]; simp
  rw [hf_wAt_rep 2 _ _ (by rw [h2]; omega), h2, hf_wAt_rep 1 _ _ (by rw [h1]; omega), h1,
    hf_wAt_rep 0 _ _ (by rw [hN]; omega), hN]
  rcases hq with rfl | ⟨h3, h4⟩
  · simp
  · split_ifs <;> omega

theorem xAt_min {n : ℕ} (pt w : Fin n → ℕ) (q : ℕ) :
    xAt (fun i => min (pt i) (w i)) q = min (xAt pt q) (xAt w q) := by
  unfold xAt; split_ifs <;> simp

theorem foldAll_N (C : ColInst) : (foldAll (plSS C)).N =
    3 + (nfold (wAt (plSS C) 0) + (nfold (wAt (plSS C) 1) + nfold (wAt (plSS C) 2))) := by
  show (foldList (plSS C) (foldPlan (List.ofFn (plSS C).w))).N = _
  rw [hf_foldList_N, plan_eq]; simp; rfl

theorem unfold0 (C : ColInst) (pt : Fin (foldAll (plSS C)).N → ℕ) :
    unfoldAll (plSS C) pt ⟨0, by show 0 < 3; omega⟩ =
      ((List.range (nfold (wAt (plSS C) 0))).reverse.map
        (fun k => (fstep^[k] (wAt (plSS C) 0), min (xAt pt (3 + k)) 8))).foldl stepW
        (min (xAt pt 0) (fstep^[nfold (wAt (plSS C) 0)] (wAt (plSS C) 0))) := by
  have hrr : ∀ i ∈ List.replicate (nfold (wAt (plSS C) 1)) 1 ++
      List.replicate (nfold (wAt (plSS C) 2)) 2, i ≠ 0 ∧ i < (plSS C).N := by
    intro i hi
    rcases List.mem_append.1 hi with h | h <;> rw [(List.mem_replicate.1 h).2] <;>
      exact ⟨by omega, by show _ < 3; omega⟩
  have hu := unfold_rep0' (nfold (wAt (plSS C) 0)) (plSS C) (by show 0 < 3; omega) _ hrr _
    (plan_eq C) (fun q => min (pt q) ((foldList (plSS C) (foldPlan (List.ofFn (plSS C).w))).w q))
  refine hu.trans ?_
  rw [walkC_list]
  have hw : ∀ q, q = 0 ∨ (3 ≤ q ∧ q < 3 + nfold (wAt (plSS C) 0)) →
      wAt (foldList (plSS C) (foldPlan (List.ofFn (plSS C).w))) q =
        if q = 0 then fstep^[nfold (wAt (plSS C) 0)] (wAt (plSS C) 0) else 8 := by
    intro q hq
    rw [plan_eq, hf_foldList_append, hf_foldList_append]
    exact wAt_three _ rfl _ _ _ q hq
  have hx : ∀ q, xAt (fun i => min (pt i)
      ((foldList (plSS C) (foldPlan (List.ofFn (plSS C).w))).w i)) q =
        min (xAt pt q) (wAt (foldList (plSS C) (foldPlan (List.ofFn (plSS C).w))) q) := by
    intro q
    by_cases h : q < (foldList (plSS C) (foldPlan (List.ofFn (plSS C).w))).N
    · have h' : q < (foldAll (plSS C)).N := h
      simp only [xAt, wAt, dif_pos h, dif_pos h']
      rfl
    · have h' : ¬ q < (foldAll (plSS C)).N := h
      simp only [xAt, wAt, dif_neg h, dif_neg h', min_self]
  congr 1
  · exact (hx 0).trans (by rw [hw 0 (Or.inl rfl), if_pos rfl])
  · apply List.map_congr_left
    intro k hk
    rw [List.mem_reverse, List.mem_range] at hk
    exact Prod.ext rfl ((hx (3 + k)).trans
      (by rw [hw (3 + k) (Or.inr ⟨by omega, by omega⟩), if_neg (by omega)]))

theorem wAt_plSS0 (S P : ConstrSOSP.Circuit) :
    wAt (plSS (baseCol (eolGraph S P))) 0 = W0 S.n := by
  rw [hf_wAt _ 0 (show 0 < 3 by omega)]
  show 64 * (if (0 : Fin 3) = 2 then 21 else 24 * 2 ^ S.n + 5) + 1 = _
  rw [if_neg (by decide)]; rfl

theorem L0_eq (S P : ConstrSOSP.Circuit) : (baseCol (eolGraph S P)).L 0 = 24 * 2 ^ S.n + 5 := by
  show (if (0 : Fin 3) = 2 then 21 else 24 * 2 ^ S.n + 5) = _
  rw [if_neg (by decide)]

theorem pt_eq (gs : List KG) (z : Fin (kcompile gs).n → ℚ) (N c q : ℕ) (hq : q < N) :
    xAt (pcPoint N 8 (fun j => decQ (1 / 12) (z (kidx gs j))) c) q = ptv (bsZ gs z) N c q := by
  rw [hf_xAt _ q hq]
  show max 1 _ = max 1 _
  congr 2
  apply List.map_congr_left
  intro j _
  exact bit_eq gs z _

theorem walk_eq (S P : ConstrSOSP.Circuit) (gs : List KG) (z : Fin (kcompile gs).n → ℚ) (c : ℕ) :
    unfoldAll (plSS (baseCol (eolGraph S P)))
      (pcPoint (IF S P).N 8 (fun j => decQ (1 / 12) (z (kidx gs j))) c) ⟨0, by show 0 < 3; omega⟩ =
      walkP (bsZ gs z) (IF S P).N S.n c := by
  refine (unfold0 _ _).trans ?_
  have hN := foldAll_N (baseCol (eolGraph S P))
  unfold walkP wPairs
  rw [aOf_eq, ← wAt_plSS0 S P]
  have hb : ∀ q, q < (foldAll (plSS (baseCol (eolGraph S P)))).N → q < (IF S P).N := fun q h => h
  congr 1
  · exact congrArg (fun t => min t _) (pt_eq gs z _ c 0 (hb 0 (by omega)))
  · apply List.map_congr_left
    intro k hk
    rw [List.mem_reverse, List.mem_range] at hk
    exact Prod.ext rfl (congrArg (fun t => min t 8) (pt_eq gs z _ c (3 + k) (hb _ (by omega))))

theorem candW_eq (S P : ConstrSOSP.Circuit) (gs : List KG) (z : Fin (kcompile gs).n → ℚ) (c : ℕ) :
    candW S P gs z c = candN (bsZ gs z) (IF S P).N S.n c := by
  unfold candW candN
  simp only
  unfold plCoarse
  rw [L0_eq]
  exact congrArg (fun u => ((min ((u - 1) / 64) (24 * 2 ^ S.n + 5 - 1) + 1) / 4 - 1) / 6)
    (walk_eq S P gs z c)

end ContiguousCake597.Approximate.HD.HTD

set_option autoImplicit false

namespace ContiguousCake597.Approximate.HD.HTD

theorem len_le_flat {α : Type} (enc : α → List Bool) (hne : ∀ b, enc b ≠ []) (xs : List α)
    (r : List Bool) : xs.length ≤ (xs.flatMap enc ++ r).length := by
  have : ∀ l : List α, l.length ≤ (l.flatMap enc).length := by
    intro l; induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      have := List.length_pos_of_ne_nil (hne b); omega
  have := this xs; simp only [List.length_append]; omega

theorem encRat_ne (q : ℚ) : QAlgorithms.LocalHamiltonian.encRat q ≠ [] := by
  have := TRGBin.encRat_split q []
  simp only [List.append_nil] at this
  rw [this]; simp

theorem csOf_spec (m : ℕ) (c : Fin m → ℚ) (r : List Bool) :
    TRGBin.csOf (CardinalMatching.encRatVec m c ++ r) = (List.finRange m).map c := by
  unfold TRGBin.csOf CardinalMatching.encRatVec
  rw [List.append_assoc, TRGBin.binVal_spec, TRGBin.binRest_spec, ← List.flatMap_map]
  have hlen : ((List.finRange m).map c).length = m := by simp
  have hle := len_le_flat QAlgorithms.LocalHamiltonian.encRat encRat_ne ((List.finRange m).map c) r
  rw [hlen] at hle
  rw [min_eq_right hle]
  unfold LinearChoresCLS.Codec.parseN
  have key := LinearChoresCLS.Codec.parseN_spec TRGBin.qVal TRGBin.qRest
    QAlgorithms.LocalHamiltonian.encRat TRGBin.qVal_spec TRGBin.qRest_spec ((List.finRange m).map c) [] r
  rw [hlen] at key
  rw [key]; simp

theorem encRatVec_len (m : ℕ) (c : Fin m → ℚ) : m ≤ (CardinalMatching.encRatVec m c).length := by
  unfold CardinalMatching.encRatVec
  have := len_le_flat QAlgorithms.LocalHamiltonian.encRat encRat_ne ((List.finRange m).map c) []
  rw [List.flatMap_map] at this
  simp only [List.length_map, List.length_finRange, List.append_nil] at this
  simp only [List.length_append]; omega

open Classical in
theorem okB_spec (S P : ConstrSOSP.Circuit) (x : List Bool) (hx : x.length = S.n) :
    okB (EV.repC S) (EV.repC P) S.n x = decide (QuasiStrictNE.EOLSolution S P x) := by
  unfold okB QuasiStrictNE.EOLSolution
  simp only [EV.evalL_spec]
  by_cases h1 : P.eval (S.eval x) ≠ x <;> by_cases h2 : S.eval (P.eval x) ≠ x <;>
    by_cases h3 : x ≠ List.replicate S.n false <;> simp_all

theorem candB_eq (bs : List Bool) (N n c : ℕ) : candB bs N n c = bitsN n (candN bs N n c) := by
  unfold candB bitsN
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

theorem IF_N (S P : ConstrSOSP.Circuit) :
    (IF S P).N = 3 + (nfold (W0 S.n) + (nfold (wAt (plSS (baseCol (eolGraph S P))) 1) +
      nfold (wAt (plSS (baseCol (eolGraph S P))) 2))) := by
  have := foldAll_N (baseCol (eolGraph S P))
  rw [wAt_plSS0] at this
  exact this

theorem pcNet_len (C : ConstrSOSP.Circuit) (N : ℕ) :
    pcK N 8 * (N * pcK N 8 * 2) ≤ (pcNet C N 8).length := by
  unfold pcNet
  rw [List.length_map, List.length_range]
  unfold pcLen pcT0
  have : pcK N 8 * (N * pcK N 8 * 2) = N * pcK N 8 * pcK N 8 * 2 := by ring
  omega

open Classical in
theorem core_spec (S P C1 C2 : ConstrSOSP.Circuit)
    (hC1 : C1.n = (IF S P).N * 8)
    (z : Fin (kcompile (pcNet C1 (C1.n / 8) 8)).n → ℚ) :
    core (ConstrSOSP.encCircuit C1 ++ ConstrSOSP.encCircuit C2,
      (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P) ++ CardinalMatching.encRatVec _ z) =
      decOut S P (pcNet C1 (C1.n / 8) 8) z := by
  obtain ⟨t, ht⟩ : ∃ t, t = CardinalMatching.encRatVec _ z := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : X, p = (ConstrSOSP.encCircuit C1 ++ ConstrSOSP.encCircuit C2,
      (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P) ++ t) := ⟨_, rfl⟩
  rw [← ht, ← hp]
  have hN : C1.n / 8 = (IF S P).N := by rw [hC1]; omega
  have e2 : p.2 = ConstrSOSP.encCircuit S ++ (ConstrSOSP.encCircuit P ++ t) := by
    rw [hp, List.append_assoc]
  have hcS : cS p = EV.repC S := by unfold cS; rw [e2, EV.parseCirc_spec]
  have hcP : cP p = EV.repC P := by unfold cP; rw [e2, EV.parseCirc_spec, EV.parseCirc_spec]
  have htO : tOf p = t := by unfold tOf; rw [e2, EV.parseCirc_spec, EV.parseCirc_spec]
  have hNB : NB p = (IF S P).N := by
    unfold NB; rw [hp, EV.parseCirc_spec]; exact hN

  have htlen : 11 * (pcNet C1 (C1.n / 8) 8).length + 1 ≤ t.length := by
    have := encRatVec_len _ z
    rw [← ht] at this
    exact this
  have hgl := pcNet_len C1 (C1.n / 8)
  rw [hN] at hgl htlen
  have hNge : S.n ≤ 2 * (IF S P).N := by
    have := n_le_nfold S.n
    rw [IF_N]; omega
  have hN1 : 1 ≤ (IF S P).N := by rw [IF_N]; omega
  have hK1 : 1 ≤ pcK (IF S P).N 8 := by
    unfold pcK; omega
  have hA : (IF S P).N ≤ pcK (IF S P).N 8 * ((IF S P).N * pcK (IF S P).N 8 * 2) := by
    have h1 : (IF S P).N ≤ (IF S P).N * pcK (IF S P).N 8 * 2 := by
      calc (IF S P).N = (IF S P).N * 1 * 1 := by ring
        _ ≤ (IF S P).N * pcK (IF S P).N 8 * 2 := by
          apply Nat.mul_le_mul (Nat.mul_le_mul le_rfl hK1) (by norm_num)
    calc (IF S P).N ≤ (IF S P).N * pcK (IF S P).N 8 * 2 := h1
      _ = 1 * ((IF S P).N * pcK (IF S P).N 8 * 2) := by ring
      _ ≤ _ := Nat.mul_le_mul hK1 le_rfl
  have hB : pcK (IF S P).N 8 ≤ pcK (IF S P).N 8 * ((IF S P).N * pcK (IF S P).N 8 * 2) := by
    have : 1 ≤ (IF S P).N * pcK (IF S P).N 8 * 2 := by
      have := Nat.mul_le_mul hN1 hK1; omega
    calc pcK (IF S P).N 8 = pcK (IF S P).N 8 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul le_rfl this
  have hnU : nU p = S.n := by
    unfold nU; rw [htO, hcS]; show min t.length S.n = S.n; omega
  have hKU : KU p = 3 * (IF S P).N * 8 * 8 := by
    unfold KU; rw [htO, hNB]
    have : 3 * (IF S P).N * 64 = pcK (IF S P).N 8 := by unfold pcK; ring
    rw [this]; unfold pcK at *; omega
  have hbs : bsOf p = bsZ (pcNet C1 (C1.n / 8) 8) z := by
    unfold bsOf bsZ; rw [htO, ← List.append_nil t, ht, csOf_spec]

  unfold core decOut
  rw [hKU, hnU, hbs, hNB, hcS, hcP, List.find?_map]
  have hc : ∀ c, candB (bsZ (pcNet C1 (C1.n / 8) 8) z) (IF S P).N S.n c = bitsN S.n (candW S P (pcNet C1 (C1.n / 8) 8) z c) := by
    intro c; rw [candB_eq, candW_eq]
  have hf : ((fun x => okB (EV.repC S) (EV.repC P) S.n x) ∘
      (fun c => candB (bsZ (pcNet C1 (C1.n / 8) 8) z) (IF S P).N S.n c)) =
      (fun k => decide (QuasiStrictNE.EOLSolution S P (bitsN S.n (candW S P (pcNet C1 (C1.n / 8) 8) z k)))) := by
    funext k
    simp only [Function.comp_apply, hc]
    rw [okB_spec S P _ (length_bitsN _ _)]
  rw [hf]
  cases (List.range (3 * (IF S P).N * 8 * 8)).find?
      (fun k => decide (QuasiStrictNE.EOLSolution S P (bitsN S.n (candW S P (pcNet C1 (C1.n / 8) 8) z k)))) with
  | none => rfl
  | some k => simp only [Option.map_some, Option.getD_some, hc]

end ContiguousCake597.Approximate.HD.HTD

set_option autoImplicit false

namespace ContiguousCake597.Approximate.HD.HTD
open Turing.MultiTapeTM

theorem bmin {γ : Type} {e : γ ↪ List Bool} {l r : γ → ℕ}
    (hl : ComputableTidilyInPolyTime l e encNat) (hr : ComputableTidilyInPolyTime r e encNat) :
    ComputableTidilyInPolyTime (fun x => min (l x) (r x)) e encNat := by
  have : (fun x => min (l x) (r x)) = (fun x => if l x ≤ r x then l x else r x) := by
    funext x; rw [min_def]
  rw [this]
  exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_le' hl hr) hl hr

theorem fstep_poly : ComputableTidilyInPolyTime fstep encNat encNat := by
  unfold fstep
  fun_prop

theorem size_fstep (W : ℕ) : (encNat (fstep W)).length ≤ (encNat W).length + 3 := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  have h := Nat.lt_size_self W
  rw [pow_add]
  unfold fstep
  have : 1 ≤ 2 ^ W.size := Nat.one_le_two_pow
  omega

theorem iter_poly : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => fstep^[p.2] p.1)
    (encPair encNat encUnary) encNat :=
  ComputableTidilyInPolyTime.iterate_of_bounded_growth (ComputableTidilyInPolyTime.snd _ _)
    (ComputableTidilyInPolyTime.fst _ _) fstep_poly (growth := 3) size_fstep

theorem W0_poly : ComputableTidilyInPolyTime W0 encUnary encNat := by
  unfold W0
  have := ComputableTidilyInPolyTime.binary_two_pow
  fun_prop

theorem aOf_poly : ComputableTidilyInPolyTime aOf encUnary encUnary := by
  unfold aOf
  have hl : ComputableTidilyInPolyTime (fun n : ℕ => List.range (n + 12)) encUnary
      (encList encUnary) := by fun_prop
  refine ComputableTidilyInPolyTime.countPWithInput hl ?_
  have hi : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => fstep^[p.2] (W0 p.1))
      (encPair encUnary encUnary) encNat :=
    iter_poly.comp ((W0_poly.comp (ComputableTidilyInPolyTime.fst _ _)).prod
      (ComputableTidilyInPolyTime.snd _ _))
  exact ComputableTidilyInPolyTime.binary_lt' (ComputableTidilyInPolyTime.const 8) hi

theorem bitAt_poly {γ : Type} {e : γ ↪ List Bool} {bs : γ → List Bool} {i : γ → ℕ}
    (hbs : ComputableTidilyInPolyTime bs e (encList encBool))
    (hi : ComputableTidilyInPolyTime i e encNat) :
    ComputableTidilyInPolyTime (fun x => bitAt (bs x) (i x)) e encBool := by
  unfold bitAt
  have hlen : ComputableTidilyInPolyTime (fun x => (bs x).length - 1) e encUnary := by
    fun_prop
  have hm : ComputableTidilyInPolyTime (fun x => min ((bs x).length - 1) (i x)) e encUnary :=
    (ComputableInPolyTime.binary_min_unary' (.of_tidy hlen) (.of_tidy hi)).tidy
  have hm' : (fun x => (bs x).getD (min (i x) ((bs x).length - 1)) false) =
      (fun x => (bs x).getD (min ((bs x).length - 1) (i x)) false) := by
    funext x; rw [min_comm]
  rw [hm']
  exact (ComputableTidilyInPolyTime.listGetD (encA := encBool) (encL := encList encBool) false).comp
    (hbs.prod hm)

theorem ptv_poly {γ : Type} {e : γ ↪ List Bool} {bs : γ → List Bool} {N c i : γ → ℕ}
    (hbs : ComputableTidilyInPolyTime bs e (encList encBool))
    (hN : ComputableTidilyInPolyTime N e encNat) (hc : ComputableTidilyInPolyTime c e encNat)
    (hi : ComputableTidilyInPolyTime i e encNat) :
    ComputableTidilyInPolyTime (fun x => ptv (bs x) (N x) (c x) (i x)) e encNat := by
  unfold ptv
  have hl : ComputableTidilyInPolyTime
      (fun x => (List.range 8).map (fun j => bitAt (bs x) (pcLeaf (N x) 8 (c x) (i x) j))) e
        (encList encBool) := by
    refine ComputableTidilyInPolyTime.mapConst _ (fun j _ => bitAt_poly hbs ?_)
    unfold pcLeaf pcK
    fun_prop
  have hcnt := ComputableTidilyInPolyTime.countWithInput hl
    (ComputableTidilyInPolyTime.const (encIn := e) (encMid := encBool) true)
  have hmax : ComputableTidilyInPolyTime (fun x => max 1
      (((List.range 8).map (fun j => bitAt (bs x) (pcLeaf (N x) 8 (c x) (i x) j))).count true))
      e encUnary :=
    ComputableTidilyInPolyTime.unary_max.comp ((ComputableTidilyInPolyTime.const 1).prod hcnt)
  exact ComputableTidilyInPolyTime.unary_to_binary.comp hmax

theorem fcell_poly : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => fcell p.1 p.2.1 p.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  unfold fcell
  fun_prop

theorem stepW_poly : ComputableTidilyInPolyTime (fun p : ℕ × (ℕ × ℕ) => stepW p.1 p.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  unfold stepW
  have hg : ComputableTidilyInPolyTime (fun p : ℕ × (ℕ × ℕ) => ((p.2.1 + 1) / 3, p.1, p.2.2))
      (encPair encNat (encPair encNat encNat)) (encPair encNat (encPair encNat encNat)) := by
    fun_prop
  have h : ComputableTidilyInPolyTime (fun p : ℕ × (ℕ × ℕ) => fcell ((p.2.1 + 1) / 3) p.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) encNat :=
    fcell_poly.comp hg
  have h2 : ComputableTidilyInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.1)
      (encPair encNat (encPair encNat encNat)) encNat := by fun_prop
  exact bmin h h2

abbrev Y := (List Bool × ℕ × ℕ) × ℕ
abbrev encY : Y ↪ List Bool := encPair (encPair (encList encBool) (encPair encNat encUnary)) encUnary

theorem y_bs : ComputableTidilyInPolyTime (fun y : Y => y.1.1) encY (encList encBool) := by fun_prop
theorem y_N : ComputableTidilyInPolyTime (fun y : Y => y.1.2.1) encY encNat := by fun_prop
theorem y_n : ComputableTidilyInPolyTime (fun y : Y => y.1.2.2) encY encUnary := by fun_prop
theorem y_c : ComputableTidilyInPolyTime (fun y : Y => y.2) encY encNat :=
  ComputableTidilyInPolyTime.unary_to_binary.comp (ComputableTidilyInPolyTime.snd _ _)

theorem wPairs_poly : ComputableTidilyInPolyTime (fun y : Y => wPairs y.1.1 y.1.2.1 y.1.2.2 y.2)
    encY (encList (encPair encNat encNat)) := by
  unfold wPairs
  have hl : ComputableTidilyInPolyTime (fun y : Y => (List.range (aOf y.1.2.2)).reverse) encY
      (encList encUnary) :=
    ComputableTidilyInPolyTime.listReverseWithInput
      (ComputableTidilyInPolyTime.range.comp (aOf_poly.comp y_n))
  refine ComputableTidilyInPolyTime.mapWithInput hl ?_
  have f1 := (ComputableTidilyInPolyTime.fst encY encUnary)
  have hk : ComputableTidilyInPolyTime (fun p : Y × ℕ => p.2) (encPair encY encUnary) encUnary :=
    ComputableTidilyInPolyTime.snd _ _
  have hW : ComputableTidilyInPolyTime (fun p : Y × ℕ => fstep^[p.2] (W0 p.1.1.2.2))
      (encPair encY encUnary) encNat :=
    iter_poly.comp ((W0_poly.comp (y_n.comp f1)).prod hk)
  have hk3 : ComputableTidilyInPolyTime (fun p : Y × ℕ => 3 + p.2) (encPair encY encUnary) encNat :=
    ComputableTidilyInPolyTime.binary_add' (ComputableTidilyInPolyTime.const 3)
      (ComputableTidilyInPolyTime.unary_to_binary.comp hk)
  have hp := ptv_poly (y_bs.comp f1) (y_N.comp f1) (y_c.comp f1) hk3
  exact hW.prod (bmin hp (ComputableTidilyInPolyTime.const 8))

theorem iter_le_max (k W : ℕ) : fstep^[k] W ≤ max W 8 := by
  induction k generalizing W with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine (ih _).trans ?_
    unfold fstep; omega

theorem W0_ge (n : ℕ) : 8 ≤ W0 n := by unfold W0; omega

theorem walkP_growth (bs : List Bool) (N n c st : ℕ) (v : ℕ × ℕ) (hv : v ∈ wPairs bs N n c) :
    (encNat (stepW st v)).length ≤ (encNat st).length + (encNat (W0 n)).length := by
  unfold wPairs at hv
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hv
  have h1 : stepW st (fstep^[k] (W0 n), min (ptv bs N c (3 + k)) 8) ≤ W0 n := by
    unfold stepW
    refine (min_le_right _ _).trans ((iter_le_max _ _).trans ?_)
    have := W0_ge n; omega
  have h2 := Nat.size_le_size h1
  rw [encNat_apply, encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len,
    Nat.size_eq_bits_len]
  omega

theorem walkP_init : ComputableTidilyInPolyTime
    (fun y : Y => min (ptv y.1.1 y.1.2.1 y.2 0) (fstep^[aOf y.1.2.2] (W0 y.1.2.2))) encY encNat :=
  bmin (ptv_poly y_bs y_N y_c (ComputableTidilyInPolyTime.const 0))
    (iter_poly.comp ((W0_poly.comp y_n).prod (aOf_poly.comp y_n)))

theorem walkP_step : ComputableTidilyInPolyTime (fun p : (Bool × ℕ) × (ℕ × ℕ) => stepW p.1.2 p.2)
    (encPair (encPair encBool encNat) (encPair encNat encNat)) encNat :=
  stepW_poly.comp (f := fun p : ℕ × (ℕ × ℕ) => stepW p.1 p.2)
    (g := fun p : (Bool × ℕ) × (ℕ × ℕ) => (p.1.2, p.2))
    ((ComputableTidilyInPolyTime.snd _ _ |>.comp (ComputableTidilyInPolyTime.fst _ _)).prod
      (ComputableTidilyInPolyTime.snd _ _))

theorem walkP_poly : ComputableTidilyInPolyTime (fun y : Y => walkP y.1.1 y.1.2.1 y.1.2.2 y.2)
    encY encNat := by
  have h := ComputableTidilyInPolyTime.foldlWith_of_bounded_growth (par := fun _ => false)
    (step := fun (_ : Bool) y v => stepW y v) (ComputableTidilyInPolyTime.const false) wPairs_poly
    walkP_init walkP_step
    (growth := fun y : Y => (encNat (W0 y.1.2.2)).length) (W0_poly.comp y_n).polyBounded_length
    (fun y st v hv => walkP_growth _ _ _ _ st v hv)
  exact h

theorem candN_poly : ComputableTidilyInPolyTime (fun y : Y => candN y.1.1 y.1.2.1 y.1.2.2 y.2)
    encY encNat := by
  have h2 : ComputableTidilyInPolyTime (fun y : Y => 2 ^ y.1.2.2) encY encNat :=
    ComputableTidilyInPolyTime.binary_two_pow.comp y_n
  have hw := walkP_poly
  have c : ∀ k : ℕ, ComputableTidilyInPolyTime (fun _ : Y => k) encY encNat :=
    fun k => ComputableTidilyInPolyTime.const k
  have ha := ComputableTidilyInPolyTime.binary_div' (ComputableTidilyInPolyTime.binary_sub' hw (c 1)) (c 64)
  have hb := ComputableTidilyInPolyTime.binary_sub' (ComputableTidilyInPolyTime.binary_add'
    (ComputableTidilyInPolyTime.binary_mul' (c 24) h2) (c 5)) (c 1)
  have hm := bmin ha hb
  have hr := ComputableTidilyInPolyTime.binary_div' (ComputableTidilyInPolyTime.binary_sub'
    (ComputableTidilyInPolyTime.binary_div' (ComputableTidilyInPolyTime.binary_add' hm (c 1)) (c 4))
      (c 1)) (c 6)
  exact hr

theorem candB_poly : ComputableTidilyInPolyTime (fun y : Y => candB y.1.1 y.1.2.1 y.1.2.2 y.2)
    encY encBits := by
  unfold candB
  refine ComputableTidilyInPolyTime.mapToBitsWithInput
    (ComputableTidilyInPolyTime.range.comp y_n) ?_
  exact ComputableTidilyInPolyTime.binary_testBit
    (candN_poly.comp (ComputableTidilyInPolyTime.fst _ _)) (ComputableTidilyInPolyTime.snd _ _)

abbrev Z := (EV.CD × EV.CD × ℕ) × List Bool
abbrev encZ : Z ↪ List Bool := encPair (encPair EV.eC (encPair EV.eC encUnary)) encBits

theorem okB_poly : ComputableTidilyInPolyTime (fun q : Z => okB q.1.1 q.1.2.1 q.1.2.2 q.2)
    encZ encBool := by
  unfold okB
  have hS : ComputableTidilyInPolyTime (fun q : Z => q.1.1) encZ EV.eC := by fun_prop
  have hP : ComputableTidilyInPolyTime (fun q : Z => q.1.2.1) encZ EV.eC := by fun_prop
  have hn : ComputableTidilyInPolyTime (fun q : Z => q.1.2.2) encZ encUnary := by fun_prop
  have hx : ComputableTidilyInPolyTime (fun q : Z => q.2) encZ encBits := by fun_prop
  have ev : ∀ {A B : Z → _}, ComputableTidilyInPolyTime A encZ EV.eC →
      ComputableTidilyInPolyTime B encZ encBits →
      ComputableTidilyInPolyTime (fun q => EV.evalL (A q) (B q)) encZ encBits :=
    fun hA hB => EV.evalL_poly.comp (hA.prod hB)
  have h1 := ComputableTidilyInPolyTime.decide_ne (ev hP (ev hS hx)) hx
  have h2 := ComputableTidilyInPolyTime.decide_ne (ev hS (ev hP hx)) hx
  have h3 := ComputableTidilyInPolyTime.decide_ne hx
    ((ComputableTidilyInPolyTime.bitsReplicate false).comp hn)
  fun_prop

attribute [local irreducible] cS cP tOf nU NB KU bsOf candB okB TRGBin.csOf EV.parseCirc

theorem hp1 : ComputableTidilyInPolyTime (fun p : X => EV.parseCirc p.2) (encPair encBits encBits)
    (encPair EV.eC encBits) := EV.parseCirc_poly.comp (ComputableTidilyInPolyTime.snd encBits encBits)

theorem hp2 : ComputableTidilyInPolyTime (fun p : X => EV.parseCirc (EV.parseCirc p.2).2)
    (encPair encBits encBits) (encPair EV.eC encBits) :=
  EV.parseCirc_poly.comp ((ComputableTidilyInPolyTime.snd _ _).comp hp1)

theorem hcS : ComputableTidilyInPolyTime cS (encPair encBits encBits) EV.eC := by
  unfold cS
  exact (ComputableTidilyInPolyTime.fst _ _).comp hp1

theorem hcP : ComputableTidilyInPolyTime cP (encPair encBits encBits) EV.eC := by
  unfold cP
  exact (ComputableTidilyInPolyTime.fst _ _).comp hp2

theorem htO : ComputableTidilyInPolyTime tOf (encPair encBits encBits) encBits := by
  unfold tOf
  exact (ComputableTidilyInPolyTime.snd _ _).comp hp2

theorem hT : ComputableTidilyInPolyTime (fun p : X => (tOf p).length) (encPair encBits encBits)
    encUnary := ComputableTidilyInPolyTime.length_bits_comp htO

theorem hnU : ComputableTidilyInPolyTime nU (encPair encBits encBits) encUnary := by
  unfold nU
  have : ComputableTidilyInPolyTime (fun p : X => (cS p).1) (encPair encBits encBits) encNat :=
    (ComputableTidilyInPolyTime.fst _ _).comp hcS
  exact (ComputableInPolyTime.binary_min_unary' (.of_tidy hT) (.of_tidy this)).tidy

theorem hNB : ComputableTidilyInPolyTime NB (encPair encBits encBits) encNat := by
  unfold NB
  have : ComputableTidilyInPolyTime (fun p : X => (EV.parseCirc p.1).1.1)
      (encPair encBits encBits) encNat :=
    (ComputableTidilyInPolyTime.fst _ _).comp ((ComputableTidilyInPolyTime.fst _ _).comp
      (EV.parseCirc_poly.comp (ComputableTidilyInPolyTime.fst encBits encBits)))
  exact ComputableTidilyInPolyTime.binary_div' this (ComputableTidilyInPolyTime.const 8)

theorem hKU : ComputableTidilyInPolyTime KU (encPair encBits encBits) encUnary := by
  unfold KU
  have : ComputableTidilyInPolyTime (fun p : X => 3 * NB p * 64) (encPair encBits encBits)
      encNat := ComputableTidilyInPolyTime.binary_mul' (ComputableTidilyInPolyTime.binary_mul'
        (ComputableTidilyInPolyTime.const 3) hNB) (ComputableTidilyInPolyTime.const 64)
  exact (ComputableInPolyTime.binary_min_unary' (.of_tidy hT) (.of_tidy this)).tidy

theorem hbs : ComputableTidilyInPolyTime bsOf (encPair encBits encBits) (encList encBool) := by
  unfold bsOf
  have hle : ComputableTidilyInPolyTime (fun r : ℚ => decide ((11 / 12 : ℚ) ≤ r))
      Encoding.encRat encBool :=
    (ComputableInPolyTime.rat_le' (ComputableInPolyTime.const _)
      (ComputableInPolyTime.id' (encIn := Encoding.encRat))).tidy
  exact (ComputableTidilyInPolyTime.map hle).comp (TRGBin.csOf_poly.comp htO)

theorem hY : ComputableTidilyInPolyTime (fun q : X × ℕ => ((bsOf q.1, NB q.1, nU q.1), q.2))
    (encPair (encPair encBits encBits) encUnary) encY :=
  ((hbs.comp (ComputableTidilyInPolyTime.fst _ _)).prod
    ((hNB.comp (ComputableTidilyInPolyTime.fst _ _)).prod
      (hnU.comp (ComputableTidilyInPolyTime.fst _ _)))).prod (ComputableTidilyInPolyTime.snd _ _)

theorem hlist : ComputableTidilyInPolyTime
    (fun p : X => (List.range (KU p)).map (fun c => candB (bsOf p) (NB p) (nU p) c))
    (encPair encBits encBits) (encList encBits) :=
  ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp hKU)
    (candB_poly.comp hY)

theorem hZ : ComputableTidilyInPolyTime (fun q : X × List Bool => ((cS q.1, cP q.1, nU q.1), q.2))
    (encPair (encPair encBits encBits) encBits) encZ :=
  ((hcS.comp (ComputableTidilyInPolyTime.fst _ _)).prod
    ((hcP.comp (ComputableTidilyInPolyTime.fst _ _)).prod
      (hnU.comp (ComputableTidilyInPolyTime.fst _ _)))).prod (ComputableTidilyInPolyTime.snd _ _)

theorem core_tidy : ComputableTidilyInPolyTime core (encPair encBits encBits) encBits := by
  unfold core
  exact ComputableTidilyInPolyTime.optionGetDWithInput
    (ComputableTidilyInPolyTime.findWithInput hlist (okB_poly.comp hZ))
    ((ComputableTidilyInPolyTime.bitsReplicate false).comp hnU)

theorem core_poly : ComputableInPolyTime core (encPair encBits encBits) encBits :=
  .of_tidy core_tidy

end ContiguousCake597.Approximate.HD.HTD

set_option autoImplicit false

namespace ContiguousCake597.Approximate.HD
open Turing.MultiTapeTM

theorem dec_impl_pf (F : List Bool → List Bool) (hF : CookPvsNP.PolyTimeComputable F) :
    ∃ g : List (Option (Bool ⊕ Bool)) → List Bool, CookPvsNP.PolyTimeComputable g ∧
    ∀ (S P C1 C2 : ConstrSOSP.Circuit), S.WF → P.WF → S.n = P.n → 1 ≤ S.n →
      F (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P) =
        ConstrSOSP.encCircuit C1 ++ ConstrSOSP.encCircuit C2 →
      C1.n = (IF S P).N * 8 →
      ∀ z : Fin (kcompile (pcNet C1 (C1.n / 8) 8)).n → ℚ,
        g (pairEnc (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P)
            (CardinalMatching.encRatVec _ z)) =
          decOut S P (pcNet C1 (C1.n / 8) 8) z := by
  obtain ⟨p1, hp1, hp1e⟩ := CookPvsNP.polyTimeComputable_pairFst Bool Bool
  have happ : ComputableInPolyTime (fun p : List Bool × List Bool => p.1 ++ p.2)
      (encPair encBits encBits) encBits :=
    .of_tidy (ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.fst _ _)
      (ComputableTidilyInPolyTime.snd _ _))
  obtain ⟨g1, hg1, hg1e⟩ := NadlerCLS.decoder_of_clib (fun p => p.1 ++ p.2) happ
  obtain ⟨g0, hg0, hg0e⟩ := NadlerCLS.decoder_of_clib HTD.core HTD.core_poly
  have ht := CookPvsNP.polyTimeComputable_tagged_pair (F ∘ p1) g1
    (CookPvsNP.polyTimeComputable_comp p1 F hp1 hF) hg1
  refine ⟨g0 ∘ (fun x => ((F ∘ p1) x).map (some ∘ Sum.inl) ++ none :: (g1 x).map (some ∘ Sum.inr)),
    CookPvsNP.polyTimeComputable_comp _ g0 ht hg0, ?_⟩
  intro S P C1 C2 _ _ _ _ hF' hC1 z
  simp only [Function.comp_apply]
  unfold pairEnc
  rw [hp1e, hg1e, hg0e, hF']
  exact HTD.core_spec S P C1 C2 hC1 z

end ContiguousCake597.Approximate.HD

open ContiguousCake597.Approximate.HD in
theorem solution (F : List Bool → List Bool) (hF : CookPvsNP.PolyTimeComputable F) :
    ∃ g : List (Option (Bool ⊕ Bool)) → List Bool, CookPvsNP.PolyTimeComputable g ∧
    ∀ (S P C1 C2 : ConstrSOSP.Circuit), S.WF → P.WF → S.n = P.n → 1 ≤ S.n →
      F (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P) =
        ConstrSOSP.encCircuit C1 ++ ConstrSOSP.encCircuit C2 →
      C1.n = (IF S P).N * 8 →
      ∀ z : Fin (kcompile (pcNet C1 (C1.n / 8) 8)).n → ℚ,
        g (pairEnc (ConstrSOSP.encCircuit S ++ ConstrSOSP.encCircuit P)
            (CardinalMatching.encRatVec _ z)) =
          decOut S P (pcNet C1 (C1.n / 8) 8) z :=
  ContiguousCake597.Approximate.HD.dec_impl_pf F hF
