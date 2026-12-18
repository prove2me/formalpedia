-- Prove2me | Definitions.hex_b0.hex_d7.Def_OptCorrEqEFG_R2K_T
-- name    : OptCorrEqEFG_R2K_T
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:25:57.522545+00:00
-- url     : https://prove2.me/theorems/b0d7ef16-fe36-50eb-99e3-a46809b13fc4
-- title:
--   ETR ≤ bilinear feasibility: polynomial-time parser
-- statement:
--   Proof library for the polynomial-time reduction from the existential theory of the reals to bilinear feasibility on two simplices, given the Basu–Roy ball bound. It proves that the parser and the gate list are computable in polynomial time on multi-tape Turing machines.
-- source:
--   Schaefer and Stefankovic, Fixed points, Nash equilibria, and the existential theory of the reals, Theory Comput. Syst. 60 (2017), Lemma 3.2; Berthelsen and Hansen, arXiv:2001.05196, Proposition 2 and Lemma 1, pp. 6-8; used for Theorem 2 of Cheval et al., arXiv:2507.11509v2

import Definitions.hex_3e.hex_cb.Def_OptCorrEqEFG_R2K_A
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
section PK_Sol2_PPT
set_option autoImplicit false
namespace OptCorrEqEFG.R2.PPT
open ApproxPolySatCH.Main ApproxPolySatCH.Main.Supplement OptCorrEqEFG.BilinearGame Turing.MultiTapeTM
open OptCorrEqEFG.R2 ComputableTidilyInPolyTime
variable {γ : Type} {input : γ ↪ List Bool}
@[local fun_prop] theorem pRdLen {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => rdLen (s x)) input encUnary :=
  idxOfWithInput (bitsToList.comp h) (const false)
@[local fun_prop] theorem pRdVal {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => rdVal (s x)) input encNat := by
  unfold rdVal
  have hm := pRdLen h
  exact bitsToNat.comp (bitsTakeWithInput (bitsDropWithInput h (by fun_prop)) hm)
@[local fun_prop] theorem pRdRest {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => rdRest (s x)) input encBits := by
  unfold rdRest
  have hm := pRdLen h
  exact bitsDropWithInput h (by fun_prop)
@[local fun_prop] theorem pRdOk {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun x => rdOk (s x)) input encBool := by
  unfold rdOk
  have hm := pRdLen h
  have hl : ComputableTidilyInPolyTime (fun x => (s x).length) input encUnary := length_bits.comp h
  have hg : ComputableTidilyInPolyTime (fun x => (s x).getD (2 * rdLen (s x)) false) input encBool :=
    bitsGetDWithInput h (by fun_prop) false
  fun_prop
theorem pMinU {v c : γ → ℕ} (hv : ComputableTidilyInPolyTime v input encNat)
    (hc : ComputableTidilyInPolyTime c input encUnary) :
    ComputableTidilyInPolyTime (fun x => min (c x) (v x)) input encUnary := by
  have h := bitsBoundedBinaryValueWithInput hc (bitsReverse.comp hv.encoded)
  convert h using 1
  funext a
  simp only [Function.comp_apply, encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits]
@[local fun_prop] theorem pDropB {r : γ → Bits} {n : γ → ℕ} (hr : ComputableTidilyInPolyTime r input encBits)
    (hn : ComputableTidilyInPolyTime n input encNat) :
    ComputableTidilyInPolyTime (fun x => (r x).drop (n x)) input encBits := by
  have hl : ComputableTidilyInPolyTime (fun x => (r x).length) input encUnary := length_bits.comp hr
  convert bitsDropWithInput hr (pMinU hn hl) using 1
  funext x
  rcases le_total (r x).length (n x) with h | h
  · rw [min_eq_left h, List.drop_eq_nil_of_le h, List.drop_length]
  · rw [min_eq_right h]
@[local fun_prop] theorem pTakeB {r : γ → Bits} {n : γ → ℕ} (hr : ComputableTidilyInPolyTime r input encBits)
    (hn : ComputableTidilyInPolyTime n input encNat) :
    ComputableTidilyInPolyTime (fun x => (r x).take (n x)) input encBits := by
  have hl : ComputableTidilyInPolyTime (fun x => (r x).length) input encUnary := length_bits.comp hr
  convert bitsTakeWithInput hr (pMinU hn hl) using 1
  funext x
  rcases le_total (r x).length (n x) with h | h
  · rw [min_eq_left h, List.take_of_length_le h, List.take_length]
  · rw [min_eq_right h]
@[local fun_prop] theorem pLenB {r : γ → Bits} (hr : ComputableTidilyInPolyTime r input encBits) :
    ComputableTidilyInPolyTime (fun x => (r x).length) input encNat :=
  unary_to_binary.comp (length_bits.comp hr)
@[local fun_prop] theorem pOffOf {p : γ → ℕ} {l r : γ → Bits} (hp : ComputableTidilyInPolyTime p input encNat)
    (hl : ComputableTidilyInPolyTime l input encBits) (hr : ComputableTidilyInPolyTime r input encBits) :
    ComputableTidilyInPolyTime (fun x => offOf (p x) (l x) (r x)) input encNat := by
  unfold offOf; fun_prop
@[local fun_prop] theorem pIsNil {α : Type} {e : α ↪ List Bool} {l : γ → List α}
    (h : ComputableTidilyInPolyTime l input (encList e)) :
    ComputableTidilyInPolyTime (fun x => decide (l x = [])) input encBool := by
  have := (listIsEmpty (encA := e)).comp h
  convert this using 1
  funext x; simp only [Function.comp_apply]; generalize l x = m; cases m <;> rfl
abbrev encTask : Task ↪ List Bool := encPair encNat (encPair encNat encBool)
abbrev encRec : Rec ↪ List Bool := encPair encNat (encPair encBool (encPair encNat (encPair encNat encNat)))
abbrev encSt : PState ↪ List Bool := encPair (encList encTask) (encPair (encList encRec) encBool)
abbrev encPar : Bits × ℕ ↪ List Bool := encPair encBits encNat
abbrev Q := (Bits × ℕ) × PState
abbrev encQ : Q ↪ List Bool := encPair encPar encSt
def qW (q : Q) : Bits := q.1.1
def qT (q : Q) : Task := q.2.1.headD (0, 0, false)
def qL (q : Q) : Bits := ((qW q).drop (qT q).1).take (qT q).2.1
def qR1 (q : Q) : Bits := rdRest (qL q)
def qR2 (q : Q) : Bits := rdRest (qR1 q)
def qR3 (q : Q) : Bits := (qR2 q).drop (rdVal (qR1 q))
def qR4 (q : Q) : Bits := rdRest (qR3 q)
def qTag (q : Q) : ℕ := rdVal (qL q)
def qLA (q : Q) : ℕ := rdVal (qR1 q)
def qLB (q : Q) : ℕ := rdVal (qR3 q)
def qPA (q : Q) : ℕ := offOf (qT q).1 (qL q) (qR2 q)
def qPB (q : Q) : ℕ := offOf (qT q).1 (qL q) (qR4 q)
def qOkIn (q : Q) : Bool := decide ((qT q).1 + (qT q).2.1 ≤ (qW q).length) && rdOk (qL q)
theorem pqW : ComputableTidilyInPolyTime qW encQ encBits := by unfold qW; fun_prop
theorem pqT : ComputableTidilyInPolyTime qT encQ encTask := by unfold qT; fun_prop
theorem pqL : ComputableTidilyInPolyTime qL encQ encBits := by
  unfold qL
  have hW := pqW; have hT := pqT
  fun_prop
theorem pqR1 : ComputableTidilyInPolyTime qR1 encQ encBits := pRdRest pqL
theorem pqR2 : ComputableTidilyInPolyTime qR2 encQ encBits := pRdRest pqR1
theorem pqR3 : ComputableTidilyInPolyTime qR3 encQ encBits := pDropB pqR2 (pRdVal pqR1)
theorem pqR4 : ComputableTidilyInPolyTime qR4 encQ encBits := pRdRest pqR3
theorem pqTag : ComputableTidilyInPolyTime qTag encQ encNat := pRdVal pqL
theorem pqLA : ComputableTidilyInPolyTime qLA encQ encNat := pRdVal pqR1
theorem pqLB : ComputableTidilyInPolyTime qLB encQ encNat := pRdVal pqR3
theorem pqPA : ComputableTidilyInPolyTime qPA encQ encNat := by
  unfold qPA; have := pqT; have := pqL; have := pqR2; fun_prop
theorem pqPB : ComputableTidilyInPolyTime qPB encQ encNat := by
  unfold qPB; have := pqT; have := pqL; have := pqR4; fun_prop
theorem pqOkIn : ComputableTidilyInPolyTime qOkIn encQ encBool := by
  unfold qOkIn; have := pqT; have := pqL; have := pqW; fun_prop
def bLeaf (q : Q) : PState := (q.2.1.tail, q.2.2.1 ++ [((qT q).1, false, qTag q, 0, 0)],
  q.2.2.2 && qOkIn q && (qR1 q).isEmpty)
def bVar (q : Q) : PState := (q.2.1.tail, q.2.2.1 ++ [((qT q).1, false, 2, qLA q, 0)],
  q.2.2.2 && qOkIn q && rdOk (qR1 q) && (qR2 q).isEmpty && decide (qLA q < q.1.2))
def bNeg (q : Q) : PState := (((qPA q, qLA q, true) : Task) :: q.2.1.tail,
  q.2.2.1 ++ [((qT q).1, true, 2, qPA q, 0)], q.2.2.2 && qOkIn q && rdOk (qR1 q) && (qR2 q).length == qLA q)
def bBin (q : Q) : PState :=
  (((qPA q, qLA q, (qT q).2.2 && decide (3 ≤ qTag q)) : Task) ::
    ((qPB q, qLB q, (qT q).2.2 && decide (3 ≤ qTag q)) : Task) :: q.2.1.tail,
   q.2.2.1 ++ [((qT q).1, (qT q).2.2, qTag q, qPA q, qPB q)],
   q.2.2.2 && qOkIn q && rdOk (qR1 q) && decide (qLA q ≤ (qR2 q).length) && rdOk (qR3 q) &&
     (qR4 q).length == qLB q)
def bBad (q : Q) : PState := (q.2.1.tail, q.2.2.1, false)
def stepB (q : Q) : PState :=
  if q.2.1 = [] then q.2
  else if !(qT q).2.2 && decide (qTag q ≤ 1) then bLeaf q
  else if !(qT q).2.2 && qTag q == 2 then bVar q
  else if (qT q).2.2 && qTag q == 2 then bNeg q
  else if decide (qTag q ≤ 4) then bBin q
  else bBad q
theorem step_eq (q : Q) : step q.1.1 q.1.2 q.2 = stepB q := rfl
theorem pbLeaf : ComputableTidilyInPolyTime bLeaf encQ encSt := by
  unfold bLeaf; have := pqT; have := pqTag; have := pqOkIn; have := pqR1; fun_prop
theorem pbVar : ComputableTidilyInPolyTime bVar encQ encSt := by
  unfold bVar; have := pqT; have := pqLA; have := pqOkIn; have := pqR1; have := pqR2; fun_prop
theorem pbNeg : ComputableTidilyInPolyTime bNeg encQ encSt := by
  unfold bNeg; have := pqT; have := pqLA; have := pqPA; have := pqOkIn; have := pqR1; have := pqR2; fun_prop
theorem pbBin : ComputableTidilyInPolyTime bBin encQ encSt := by
  unfold bBin; have := pqT; have := pqLA; have := pqLB; have := pqPA; have := pqPB; have := pqTag
  have := pqOkIn; have := pqR1; have := pqR2; have := pqR3; have := pqR4; fun_prop
theorem pbBad : ComputableTidilyInPolyTime bBad encQ encSt := by unfold bBad; fun_prop
theorem pStepB : ComputableTidilyInPolyTime stepB encQ encSt := by
  unfold stepB; have := pqT; have := pqTag; have := pbLeaf; have := pbVar; have := pbNeg; have := pbBin
  have := pbBad; fun_prop
theorem ofBits_lt (u : List Bool) : ofBits u < 2 ^ u.length := by
  induction u with
  | nil => simp [ofBits]
  | cons b u ih =>
    have h : ofBits (b :: u) = Nat.bit b (ofBits u) := rfl
    rw [h, Nat.bit_val, List.length_cons, pow_succ]
    cases b <;> simp <;> omega
theorem rdVal_lt (l : Bits) : rdVal l < 2 ^ l.length := by
  unfold rdVal
  refine lt_of_lt_of_le (ofBits_lt _) (Nat.pow_le_pow_right (by norm_num) ?_)
  simp only [List.length_take, List.length_drop]; omega
theorem rdRest_len (l : Bits) : (rdRest l).length ≤ l.length := by
  unfold rdRest; simp
theorem bits_len {n k : ℕ} (h : n < 2 ^ k) : (encNat n).length ≤ k := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr h
theorem qfacts (q : Q) (hp : (qT q).1 ≤ (qW q).length) :
    qPA q ≤ (qW q).length ∧ qPB q ≤ (qW q).length ∧ qTag q < 2 ^ (qW q).length ∧
      qLA q < 2 ^ (qW q).length ∧ qLB q < 2 ^ (qW q).length := by
  have hL : (qL q).length + (qT q).1 ≤ (qW q).length := by
    unfold qL; simp only [List.length_take, List.length_drop]; omega
  have h1 : (qR1 q).length ≤ (qL q).length := rdRest_len _
  have h2 : (qR2 q).length ≤ (qR1 q).length := rdRest_len _
  have h3 : (qR3 q).length ≤ (qR2 q).length := by unfold qR3; simp
  have h4 : (qR4 q).length ≤ (qR3 q).length := rdRest_len _
  have hw (l : Bits) (hl : l.length ≤ (qW q).length) : rdVal l < 2 ^ (qW q).length :=
    lt_of_lt_of_le (rdVal_lt l) (Nat.pow_le_pow_right (by norm_num) hl)
  refine ⟨?_, ?_, hw _ (by omega), hw _ (by omega), hw _ (by omega)⟩
  · unfold qPA offOf; omega
  · unfold qPB offOf; omega
def Inv (w : Bits) (i : ℕ) (st : PState) : Prop :=
  st.1.length ≤ i + 1 ∧ st.2.1.length ≤ i ∧
  (∀ t ∈ st.1, t.1 ≤ w.length ∧ t.2.1 < 2 ^ w.length) ∧
  (∀ r ∈ st.2.1, r.1 ≤ w.length ∧ r.2.2.1 ≤ 4 ∧ r.2.2.2.1 < 2 ^ w.length ∧ r.2.2.2.2 ≤ w.length)
theorem inv_init (w : Bits) : Inv w 0 (initState w) := by
  refine ⟨by simp [initState], by simp [initState], ?_, by simp [initState]⟩
  intro t ht
  simp only [initState, List.mem_singleton] at ht
  subst ht
  refine ⟨by unfold rootOff; omega, ?_⟩
  exact lt_of_lt_of_le (rdVal_lt _) (Nat.pow_le_pow_right (by norm_num) (rdRest_len w))
theorem inv_step (w : Bits) (i : ℕ) (st : PState) (h : Inv w i st) :
    Inv w (i + 1) (step w (rdVal w) st) := by
  obtain ⟨hn, hr, ht, hrr⟩ := h
  rw [show step w (rdVal w) st = stepB ((w, rdVal w), st) from step_eq ((w, rdVal w), st)]
  set q : Q := ((w, rdVal w), st) with hq
  have hW : qW q = w := rfl
  by_cases he : st.1 = []
  · have : stepB q = st := by simp [stepB, q, he]
    rw [this]; exact ⟨by omega, by omega, ht, hrr⟩
  have hmem : qT q ∈ st.1 := by
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil he
    simp [qT, q, hl]
  have htl : ∀ t ∈ st.1.tail, t ∈ st.1 := fun t h => List.mem_of_mem_tail h
  obtain ⟨hpa, hpb, htag, hla, hlb⟩ := qfacts q (by rw [hW]; exact (ht _ hmem).1)
  rw [hW] at hpa hpb htag hla hlb
  have hwl : w.length < 2 ^ w.length := Nat.lt_two_pow_self
  have hlen1 : st.1.tail.length + 1 = st.1.length := by
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil he; simp [hl]
  have hp := (ht _ hmem).1
  simp only [q] at hpa hpb htag hla hlb hp
  simp only [stepB, q, he, if_false]
  split_ifs with c1 c2 c3 c4
  · refine ⟨by simp [bLeaf]; omega, by simp [bLeaf]; omega, fun t h => ht t (htl t h), ?_⟩
    intro r hr'
    simp only [bLeaf, List.mem_append, List.mem_singleton] at hr'
    rcases hr' with hr' | rfl
    · exact hrr r hr'
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at c1
      exact ⟨hp, by simp only; omega, by simp only; omega, by simp only; omega⟩
  · refine ⟨by simp [bVar]; omega, by simp [bVar]; omega, fun t h => ht t (htl t h), ?_⟩
    intro r hr'
    simp only [bVar, List.mem_append, List.mem_singleton] at hr'
    rcases hr' with hr' | rfl
    · exact hrr r hr'
    · exact ⟨hp, by simp only; omega, hla, by simp only; omega⟩
  · refine ⟨by simp [bNeg]; omega, by simp [bNeg]; omega, ?_, ?_⟩
    · intro t h
      simp only [bNeg, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨hpa, hla⟩
      · exact ht t (htl t h)
    · intro r hr'
      simp only [bNeg, List.mem_append, List.mem_singleton] at hr'
      rcases hr' with hr' | rfl
      · exact hrr r hr'
      · exact ⟨hp, by simp only; omega, by simp only; omega, by simp only; omega⟩
  · refine ⟨by simp [bBin]; omega, by simp [bBin]; omega, ?_, ?_⟩
    · intro t h
      simp only [bBin, List.mem_cons] at h
      rcases h with rfl | rfl | h
      · exact ⟨hpa, hla⟩
      · exact ⟨hpb, hlb⟩
      · exact ht t (htl t h)
    · intro r hr'
      simp only [bBin, List.mem_append, List.mem_singleton] at hr'
      rcases hr' with hr' | rfl
      · exact hrr r hr'
      · simp only [decide_eq_true_eq] at c4
        exact ⟨hp, by simp only; omega, by simp only; omega, by simp only; omega⟩
  · refine ⟨by simp [bBad]; omega, by simp [bBad]; omega, fun t h => ht t (htl t h), hrr⟩
theorem encList_len_le {α : Type} (e : α ↪ List Bool) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (e a).length ≤ B) : (encList e l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    nlinarith
theorem inv_size (w : Bits) (i : ℕ) (st : PState) (hi : i ≤ w.length + 1) (h : Inv w i st) :
    (encSt st).length ≤ 100 * (w.length + 2) ^ 2 := by
  obtain ⟨hn, hr, ht, hrr⟩ := h
  have hwl : w.length < 2 ^ w.length := Nat.lt_two_pow_self
  have hb : ∀ b, (encBool b).length = 1 := fun b => rfl
  have hT : ∀ t ∈ st.1, (encTask t).length ≤ 8 * w.length + 12 := by
    intro t htm
    obtain ⟨h1, h2⟩ := ht t htm
    have a1 := bits_len (lt_of_le_of_lt h1 hwl)
    have a2 := bits_len h2
    simp only [encTask, length_encPair, hb]; omega
  have hR : ∀ r ∈ st.2.1, (encRec r).length ≤ 8 * w.length + 12 := by
    intro r hrm
    obtain ⟨h1, h2, h3, h4⟩ := hrr r hrm
    have a1 := bits_len (lt_of_le_of_lt h1 hwl)
    have a2 := bits_len (show r.2.2.1 < 2 ^ 3 by omega)
    have a3 := bits_len h3
    have a4 := bits_len (lt_of_le_of_lt h4 hwl)
    simp only [encRec, length_encPair, hb]; omega
  have X := encList_len_le encTask st.1 _ hT
  have Y := encList_len_le encRec st.2.1 _ hR
  simp only [encSt, length_encPair, hb]
  have e1 : st.1.length * (2 * (8 * w.length + 12) + 1) ≤ (w.length + 2) * (16 * w.length + 25) := by
    apply Nat.mul_le_mul <;> omega
  have e2 : st.2.1.length * (2 * (8 * w.length + 12) + 1) ≤ (w.length + 1) * (16 * w.length + 25) := by
    apply Nat.mul_le_mul <;> omega
  nlinarith
theorem pInit : ComputableTidilyInPolyTime initState encBits encSt := by
  unfold initState rootOff
  have h1 := pRdRest (id' (encIn := encBits))
  have h2 := pRdRest h1
  fun_prop
theorem pPar : ComputableTidilyInPolyTime (fun x : Bits => (x, rdVal x)) encBits encPar := by
  have := pRdVal (id' (encIn := encBits)); fun_prop
theorem pCount : ComputableTidilyInPolyTime (fun x : Bits => x.length + 1) encBits encUnary := by fun_prop
theorem pStep2 : ComputableTidilyInPolyTime (fun p : (Bits × ℕ) × PState => step p.1.1 p.1.2 p.2)
    (encPair encPar encSt) encSt := by
  have e : (fun p : (Bits × ℕ) × PState => step p.1.1 p.1.2 p.2) = stepB := funext step_eq
  rw [e]; exact pStepB
theorem pS : PolyBounded (fun x : Bits => (encBits x).length) (fun x => 100 * (x.length + 2) ^ 2) :=
  polyBounded (by fun_prop)
def stepP (p : Bits × ℕ) (st : PState) : PState := step p.1 p.2 st
theorem run_iter : run = fun x : Bits => (stepP (x, rdVal x))^[x.length + 1] (initState x) := by
  funext x; rfl
theorem run_poly : ComputableTidilyInPolyTime run encBits encSt := by
  have h := (iterateWith_spec (par := fun x : Bits => (x, rdVal x)) (count := fun x : Bits => x.length + 1)
    (init := initState) (step := stepP) pPar pCount pInit pStep2
    (fun x i st => Inv x i st) (fun x => inv_init x)
    (fun x i st _ h => inv_step x i st h) pS
    (fun x i st hi h => inv_size x i st hi h)).1
  rw [run_iter]; exact h
abbrev encGate : Gate ↪ List Bool := encPair encNat (encPair encNat (encPair encNat encNat))
@[local fun_prop] theorem cNat (n : ℕ) : ComputableTidilyInPolyTime (fun _ : γ => n) input encNat := const n
@[local fun_prop] theorem cBool (b : Bool) : ComputableTidilyInPolyTime (fun _ : γ => b) input encBool := const b
@[local fun_prop] theorem pG1 {t a b c : γ → ℕ} (ht : ComputableTidilyInPolyTime t input encNat)
    (ha : ComputableTidilyInPolyTime a input encNat) (hb : ComputableTidilyInPolyTime b input encNat)
    (hc : ComputableTidilyInPolyTime c input encNat) :
    ComputableTidilyInPolyTime (fun x => ([(t x, a x, b x, c x)] : List Gate)) input (encList encGate) := by
  have h : ComputableTidilyInPolyTime (fun x => ((t x, a x, b x, c x) : Gate)) input encGate :=
    ht.prod (ha.prod (hb.prod hc))
  exact (cons encGate).comp' (g := fun x => (((t x, a x, b x, c x) : Gate), ([] : List Gate))) (h.prod (const _))
@[local fun_prop] theorem pGcons {t a b c : γ → ℕ} {l : γ → List Gate} (ht : ComputableTidilyInPolyTime t input encNat)
    (ha : ComputableTidilyInPolyTime a input encNat) (hb : ComputableTidilyInPolyTime b input encNat)
    (hc : ComputableTidilyInPolyTime c input encNat) (hl : ComputableTidilyInPolyTime l input (encList encGate)) :
    ComputableTidilyInPolyTime (fun x => ((t x, a x, b x, c x) : Gate) :: l x) input (encList encGate) := by
  have h : ComputableTidilyInPolyTime (fun x => ((t x, a x, b x, c x) : Gate)) input encGate :=
    ht.prod (ha.prod (hb.prod hc))
  exact (cons encGate).comp' (g := fun x => (((t x, a x, b x, c x) : Gate), l x)) (h.prod hl)
theorem pRecs : ComputableTidilyInPolyTime recs encBits (encList encRec) := by
  unfold recs; have := run_poly; fun_prop
theorem pFirstVar : ComputableTidilyInPolyTime (fun p : List Rec × ℕ => firstVar p.1 p.2)
    (encPair (encList encRec) encNat) encNat := by
  unfold firstVar
  have hb : ComputableTidilyInPolyTime (fun q : (List Rec × ℕ) × Rec => q.2.2.1)
      (encPair (encPair (encList encRec) encNat) encRec) encBool := by fun_prop
  have ht2 : ComputableTidilyInPolyTime (fun q : (List Rec × ℕ) × Rec => q.2.2.2.1)
      (encPair (encPair (encList encRec) encNat) encRec) encNat := by fun_prop
  have ha : ComputableTidilyInPolyTime (fun q : (List Rec × ℕ) × Rec => q.2.2.2.2.1)
      (encPair (encPair (encList encRec) encNat) encRec) encNat := by fun_prop
  have hi : ComputableTidilyInPolyTime (fun q : (List Rec × ℕ) × Rec => q.1.2)
      (encPair (encPair (encList encRec) encNat) encRec) encNat := by fun_prop
  have e1 := beq ht2 (const (encMid := encNat) 2)
  have e2 := beq ha hi
  have ht : ComputableTidilyInPolyTime
      (fun q : (List Rec × ℕ) × Rec => !q.2.2.1 && q.2.2.2.1 == 2 && q.2.2.2.2.1 == q.1.2)
      (encPair (encPair (encList encRec) encNat) encRec) encBool :=
    bool_and' (bool_and' (bool_not.comp' hb) e1) e2
  have hfl := filterWithInput (test := fun (p : List Rec × ℕ) (r : Rec) => !r.2.1 && r.2.2.1 == 2 && r.2.2.2.1 == p.2)
    (list := fun p : List Rec × ℕ => p.1) (fst _ _) ht
  have hh := listHeadDWithInput ((0, false, 0, 0, 0) : Rec) hfl
  exact (fst encNat _).comp' hh
@[local fun_prop] theorem pSlot {p j : γ → ℕ} (hp : ComputableTidilyInPolyTime p input encNat)
    (hj : ComputableTidilyInPolyTime j input encNat) :
    ComputableTidilyInPolyTime (fun x => slot (p x) (j x)) input encNat := by
  unfold slot; fun_prop
def termG (rs : List Rec) (r : Rec) : List Gate :=
  if r.2.2.1 = 0 then [(1, slot r.1 0, 1, 1)]
  else if r.2.2.1 = 1 then [(1, slot r.1 0, 0, 1)]
  else if r.2.2.1 = 2 then [(1, slot r.1 0, slot (firstVar rs r.2.2.2.1) 0, 1)]
  else if r.2.2.1 = 3 then [(1, slot r.1 0, slot r.2.2.2.1 0, slot r.2.2.2.2 0)]
  else [(2, slot r.1 0, slot r.2.2.2.1 0, slot r.2.2.2.2 0)]
def fmlG (r : Rec) : List Gate :=
  if r.2.2.1 = 0 then [(1, slot r.2.2.2.2 0, slot r.1 3, slot r.2.2.2.1 0), (1, slot r.1 1, slot r.1 3, 1),
            (2, slot r.1 5, slot r.1 4, slot r.1 3), (1, slot r.1 5, slot r.1 2, 0)]
  else if r.2.2.1 = 1 then [(1, slot r.2.2.2.2 0, slot r.1 3, slot r.2.2.2.1 0), (2, slot r.1 5, slot r.1 4, slot r.1 4),
            (2, slot r.1 6, slot r.1 5, slot r.1 3), (1, slot r.1 6, slot r.1 1, 0),
            (2, slot r.1 8, slot r.1 7, slot r.1 7), (1, slot r.1 9, slot r.1 2, slot r.1 8), (1, 1, slot r.1 9, slot r.1 3)]
  else if r.2.2.1 = 2 then [(1, slot r.1 1, slot r.2.2.2.1 2, 1), (1, slot r.1 2, slot r.2.2.2.1 1, 1)]
  else if r.2.2.1 = 3 then [(2, slot r.1 3, slot r.2.2.2.1 1, slot r.2.2.2.1 1), (2, slot r.1 4, slot r.2.2.2.2 1, slot r.2.2.2.2 1),
            (1, slot r.1 1, slot r.1 3, slot r.1 4), (2, slot r.1 2, slot r.2.2.2.1 2, slot r.2.2.2.2 2)]
  else [(2, slot r.1 1, slot r.2.2.2.1 1, slot r.2.2.2.2 1), (2, slot r.1 3, slot r.2.2.2.1 2, slot r.2.2.2.1 2), (2, slot r.1 4, slot r.2.2.2.2 2, slot r.2.2.2.2 2),
            (1, slot r.1 2, slot r.1 3, slot r.1 4)]
def recGatesB (rs : List Rec) (r : Rec) : List Gate := if r.2.1 then fmlG r else termG rs r
theorem recGates_eq (rs : List Rec) (r : Rec) : recGates rs r = recGatesB rs r := by
  rcases r with ⟨p, f, t, a, b⟩
  rcases t with _ | _ | _ | _ | t <;> cases f <;> simp [recGates, recGatesB, termG, fmlG]
theorem pTermG : ComputableTidilyInPolyTime (fun q : List Rec × Rec => termG q.1 q.2)
    (encPair (encList encRec) encRec) (encList encGate) := by
  unfold termG
  have hf : ComputableTidilyInPolyTime (fun q : List Rec × Rec => firstVar q.1 q.2.2.2.2.1)
      (encPair (encList encRec) encRec) encNat :=
    pFirstVar.comp' (g := fun q : List Rec × Rec => (q.1, q.2.2.2.2.1)) (by fun_prop)
  fun_prop
theorem pFmlG : ComputableTidilyInPolyTime fmlG encRec (encList encGate) := by
  unfold fmlG; fun_prop
theorem pRecGatesB : ComputableTidilyInPolyTime (fun q : List Rec × Rec => recGatesB q.1 q.2)
    (encPair (encList encRec) encRec) (encList encGate) := by
  unfold recGatesB
  have h1 := pTermG
  have h2 : ComputableTidilyInPolyTime (fun q : List Rec × Rec => fmlG q.2)
      (encPair (encList encRec) encRec) (encList encGate) :=
    pFmlG.comp' (g := fun q : List Rec × Rec => q.2) (snd _ _)
  fun_prop
end OptCorrEqEFG.R2.PPT
namespace OptCorrEqEFG.R2
open Turing.MultiTapeTM ComputableTidilyInPolyTime OptCorrEqEFG.R2.PPT
theorem valid_poly : ComputableTidilyInPolyTime valid encBits encBool := by
  unfold valid; have := run_poly; fun_prop
theorem gates_eq (w : Bits) : gates w = [(0, 0, 0, 0), (1, 1, 1, 1), (1, slot (rootOff w) 1, 1, 1)] ++
    (recs w).flatMap (recGatesB (recs w)) := by
  unfold gates gatesOf
  congr 1
  exact List.flatMap_congr (fun r _ => recGates_eq _ r)
theorem pRoot : ComputableTidilyInPolyTime rootOff encBits encNat := by
  unfold rootOff
  have h1 := pRdRest (pRdRest (id' (encIn := encBits)))
  fun_prop
theorem pFM : ComputableTidilyInPolyTime (fun w : Bits => (recs w).flatMap (recGatesB (recs w)))
    encBits (encList encGate) := by
  have hf : ComputableTidilyInPolyTime (fun p : List Bool × Rec => recGatesB (recs p.1) p.2)
      (encPair encBits encRec) (encList encGate) :=
    pRecGatesB.comp' (g := fun p : List Bool × Rec => (recs p.1, p.2))
      ((pRecs.comp' (fst _ _)).prod (snd _ _))
  exact flatMapWithInput (f := fun (w : Bits) (r : Rec) => recGatesB (recs w) r) pRecs hf
theorem pHead3 : ComputableTidilyInPolyTime (fun w : Bits => ([(0, 0, 0, 0), (1, 1, 1, 1),
      (1, slot (rootOff w) 1, 1, 1)] : List Gate)) encBits (encList encGate) := by
  have hs : ComputableTidilyInPolyTime (fun w : Bits => slot (rootOff w) 1) encBits encNat :=
    pSlot pRoot (cNat 1)
  exact pGcons (cNat 0) (cNat 0) (cNat 0) (cNat 0)
    (pGcons (cNat 1) (cNat 1) (cNat 1) (cNat 1) (pG1 (cNat 1) hs (cNat 1) (cNat 1)))
theorem gates_poly : ComputableTidilyInPolyTime gates encBits
    (encList (encPair encNat (encPair encNat (encPair encNat encNat)))) := by
  have e : gates = fun w => ([(0, 0, 0, 0), (1, 1, 1, 1), (1, slot (rootOff w) 1, 1, 1)] : List Gate) ++
      (recs w).flatMap (recGatesB (recs w)) := funext gates_eq
  rw [e]
  exact listAppend' pHead3 pFM
end OptCorrEqEFG.R2

end PK_Sol2_PPT


