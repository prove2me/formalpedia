-- Prove2me | Definitions.hex_83.hex_93.Def_CommutativeRankNC_Approximation_L3_RoundA
-- name    : CommutativeRankNC_Approximation_L3_RoundA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:37:12.741251+00:00
-- url     : https://prove2.me/theorems/83933ed3-cd2e-4fb3-8178-ae2fe65cbe47
-- title:
--   Boosting rounds as a circuit block (part 1): interface and candidate arithmetic
-- statement:
--   The round component of the circuit: a block tree running round $0$ (sign candidates) and $T$ boosting rounds. In every round all candidates $(d\,a+\ell\,s\,b,\ s\,d)$ are formed in carry-save arithmetic modulo $2^W$, their matrices $\sum_i a_i B^{\mathbb Z}_i$ and Gram matrices are computed, ranks are read off from the nonzero coefficients of $\det(I-XG)$ (Berkowitz block), and the first candidate of maximal rank is selected. This part contains the interface and the first correctness lemmas.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_f8.hex_73.Def_CommutativeRankNC_Approximation_L3_BerkB
import Definitions.hex_9c.hex_f8.Def_CommutativeRankNC_Approximation_ConstB
import Definitions.hex_98.hex_35.Def_CommutativeRankNC_Approximation_AlgZLib
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS
def minE (a b : E) : E := .lt a b a b
def isEq (a b : E) : E := CE.eqE a b (.c 1) (.c 0)
def isLt (a b : E) : E := .lt a b (.c 1) (.c 0)
def andE (a b : E) : E := .lt (.c 0) a (isLt (.c 0) b) (.c 0)
def log2E (x : E) : E := .sub (CE.clogE (.add x (.c 1))) (.c 1)
def wE (k : ℕ) : E := .mul (.c (2 ^ (8 * k + 8))) (.mul (.add .N (.c 2)) (.add .N (.c 2)))
def lE (k : ℕ) : E := CE.clogE (wE k)
def hNE : E := CE.clogE (.add .N (.c 1))
def tE (k : ℕ) : E :=
  .mul (.c (2 * 50 ^ k)) (.add (log2E (.add (.mul (.c k) .N) (.c 1))) (.c 1))
def seedPE (s : E) (j e : ℕ) : E := .pow2 (.add (.mul (.c (4 * j)) (CE.rE s)) (.c e))
def kE (k : ℕ) : E :=
  CE.maxE (seedPE .N 1 0) (.mul (seedPE (.add .N (.c 1)) k k) (.add .N (.c 1)))
def hKE (k : ℕ) : E := CE.clogE (kE k)
def treeDims (hE : E) : List E := [.add hE (.c 1), .pow2 hE]
def treeBody (t : ℕ) (hE opE : E) (S : E → BBody) : BBody :=
  let l := E.v t
  let j := E.v (t + 1)
  let me : E → E → BRef := fun l' j' => .loc t [] [l', j']
  let lm := E.sub l (.c 1)
  let j0 := E.mul (.c 2) j
  let j1 := E.add (.mul (.c 2) j) (.c 1)
  .ite l (.c 1) (S j)
    (.ite j (.div (.pow2 hE) (pw2c l hE))
      (.ite (.c 0) opE (.and (me lm j0) (me lm j1)) (.or (me lm j0) (me lm j1)))
      (.const false))
def tree (t : ℕ) (hE opE : E) (S : E → BBody) : Block := .leaf (treeDims hE) (treeBody t hE opE S)
section refs
variable (k : ℕ)
def rFA (jj c i tm p b : E) : BRef := .loc 0 [0, 0] [jj, c, i, tm, p, b, hNE, .c 0]
def rRL (jj c pol : E) : BRef := .loc 0 [0, 1] [jj, c, pol, .mul (.c 2) hNE, .c 0]
def rST (r i p b : E) : BRef := .loc 1 [8] [r, i, hKE k, .c 1, .c 0, .add (.c 8) p, b]
def hCand (k : ℕ) : E := dotH (.c 2) (lE k)
def hZ (k : ℕ) : E := dotH hNE (lE k)
def rFB (i tm p b : E) : BRef := .loc 2 [0] [i, tm, p, b]
def rCAND (c i p b : E) : BRef := .loc 2 [1] [c, i, hCand k, .c 1, .c 0, .add (.c 8) p, b]
def rZM (c u v p b : E) : BRef := .loc 2 [2] [c, u, v, hZ k, .c 1, .c 0, .add (.c 8) p, b]
def rGR (c u w p b : E) : BRef := .loc 2 [3] [c, u, w, hZ k, .c 1, .c 0, .add (.c 8) p, b]
def rNZ (c d : E) : BRef :=
  .loc 2 [4, 6] [c, d, .add (.mul (.c 2) (lE k)) (.c 1), .c 3, .sub (wE k) (.c 1)]
def rNZ2 (c d sl : E) : BRef := .loc 2 [5] [c, d, sl]
def rCMP (a b kd : E) : BRef := .loc 2 [6] [a, b, kd, hNE, .c 0]
def rSEL (c : E) : BRef := .loc 2 [7] [c, hKE k, .c 0]
def rSTfin (r i p b : E) : BRef := .loc 0 [1, 8] [r, i, hKE k, .c 1, .c 0, .add (.c 8) p, b]
end refs
section consts
variable (k : ℕ)
def faBitE (jj c i tm p b m' : E) : E :=
  let mm := minE m' .N
  let n1 := E.add .N (.c 1)
  let dslot := E.div c n1
  let l := E.mod c n1
  let tup := E.div dslot (.c (2 ^ k))
  let sub := E.mod dslot (.c (2 ^ k))
  let off0 := CE.subsetSignSumOffE k (.add mm (.c 1)) tup sub (.c 0)
  let doff := CE.eqE off0 (.c k) (.c (k + 1)) off0
  let offi := CE.subsetSignSumOffE k (.add mm (.c 1)) tup sub (.add i (.c 1))
  let bitD := CE.twosBitE doff (.c k) (lE k) b
  let bitB := .lt i mm (CE.twosBitE (.mul l offi) (.mul l (.c k)) (lE k) b) (.c 0)
  let bitS := .lt i mm (CE.twosBitE (.c 1) (.mul (.c 2) (CE.signSeedE mm (.c 4) c i)) (lE k) b)
    (isEq i .N |> fun e => andE e (isEq b (.c 0)))
  let v1 := CE.eqE tm (.c 0) bitD (CE.eqE tm (.c 1) bitB (.c 0))
  let v0 := CE.eqE tm (.c 2) bitS (.c 0)
  andE (isEq p (.c 0)) (andE (isLt m' n1) (.lt jj (.c 1) v0 v1))
def realE (jj c m' n' : E) : E :=
  let mm := minE m' .N
  let nn := minE n' .N
  let n1 := E.add .N (.c 1)
  .lt jj (.c 1) (isLt c (seedPE mm 1 0))
    (andE (isLt (.div c n1) (seedPE (.add mm (.c 1)) k k)) (isLt (.mod c n1) (.add nn (.c 1))))
end consts
section blk
variable (k : ℕ) (BI : E → E → E → E → E → BRef) (MO NO : E → BRef)
def faLeaf : Block :=
  tree 8 hNE (.c 0) fun j =>
    .ite (.c 0) (faBitE k (.v 2) (.v 3) (.v 4) (.v 5) (.v 6) (.v 7) j) (cpy (MO j)) (.const false)
def rlLeaf : Block :=
  tree 5 (.mul (.c 2) hNE) (.c 0) fun z =>
    let m' := E.div z (.pow2 hNE)
    let n' := E.mod z (.pow2 hNE)
    .ite (.c 0)
      (andE (isLt m' (.add .N (.c 1))) (andE (isLt n' (.add .N (.c 1)))
        (isEq (.add (realE k (.v 2) (.v 3) m' n') (.v 4)) (.c 1))))
      (.and (MO m') (NO n')) (.const false)
def tabBlk : Block :=
  .seq [.loop (.c 2) (.loop (kE k) (.loop (.add .N (.c 1)) (.loop (.c 4) (.loop (.c 2)
          (.loop (wE k) (faLeaf k MO)))))),
        .loop (.c 2) (.loop (kE k) (.loop (.c 2) (rlLeaf k MO NO)))]
def fbBody : BBody :=
  let r := E.v 1; let i := E.v 3; let tm := E.v 4; let p := E.v 5; let b := E.v 6
  .ite tm (.c 2)
    (.ite r (.c 1) (.const false)
      (cpy (rST k (.sub r (.c 1)) (.lt tm (.c 1) i .N) p b)))
    (.ite tm (.c 3) (bconst (andE (isEq p (.c 0)) (isEq b (.c 0)))) (.const false))
def fbLeaf : Block := .leaf (csDims (wE k)) (fbBody k)
def candLeaf : Block :=
  csSum 5 (hCand k) (wE k) (dotS (lE k) (fun _ => .c 1)
    (fun tm p b => rFA (.lt (.v 1) (.c 1) (.c 0) (.c 1)) (.v 3) (.v 4) tm p b)
    (fun tm q b => rFB (.v 4) tm q b))
def zmLeaf : Block :=
  csSum 6 (hZ k) (wE k) (dotS (lE k) (fun i => isLt i .N)
    (fun i p b => rCAND k (.v 3) i p b)
    (fun i q b => BI i (.v 4) (.v 5) q b))
def grLeaf : Block :=
  csSum 6 (hZ k) (wE k) (dotS (lE k) (fun v => isLt v .N)
    (fun v p b => rZM k (.v 3) v (.v 4) p b)
    (fun v q b => rZM k (.v 3) v (.v 5) q b))
def bkBlk : Block :=
  Berk.berk 4 .N hNE (lE k) (wE k) (fun u w p b => rGR k (.v 3) u w p b)
def nz2Leaf : Block :=
  .leaf [.c 2] (.ite (.v 5) (.c 1) (cpy (rNZ k (.v 3) (.v 4))) (.not (rNZ k (.v 3) (.v 4))))
def cmpLeaf : Block :=
  tree 6 hNE (.v 5) fun d =>
    .ite d (.add .N (.c 1))
      (.ite (.v 5) (.c 1) (.and (rNZ2 (.v 3) d (.c 1)) (rNZ2 (.v 4) d (.c 0)))
        (.or (rNZ2 (.v 4) d (.c 1)) (rNZ2 (.v 3) d (.c 0))))
      (.ite (.v 5) (.c 1) (.const false) (.const true))
def selLeaf : Block :=
  tree 4 (hKE k) (.c 1) fun c' =>
    let jj := E.lt (.v 1) (.c 1) (.c 0) (.c 1)
    let c := E.v 3
    .ite c' c (.or (rRL jj c' (.c 1)) (rCMP c' c (.c 0)))
      (.ite c' (.add c (.c 1)) (cpy (rRL jj c (.c 0)))
        (.ite c' (kE k) (.or (rRL jj c' (.c 1)) (rCMP c c' (.c 1))) (.const true)))
def stLeaf : Block :=
  csSum 4 (hKE k) (wE k) (selS (fun c => isLt c (kE k)) (fun c => rSEL k c)
    (fun c p b => rCAND k c (.v 3) p b))
def rndBlk : Block :=
  .loop (.add (tE k) (.c 1)) (.seq [
    .loop (.add .N (.c 1)) (.loop (.c 4) (fbLeaf k)),
    .loop (kE k) (.loop (.add .N (.c 1)) (candLeaf k)),
    .loop (kE k) (.loop .N (.loop .N (zmLeaf k BI))),
    .loop (kE k) (.loop .N (.loop .N (grLeaf k))),
    .loop (kE k) (bkBlk k),
    .loop (kE k) (.loop (.add .N (.c 1)) (nz2Leaf k)),
    .loop (kE k) (.loop (kE k) (.loop (.c 2) cmpLeaf)),
    .loop (kE k) (selLeaf k),
    .loop (.add .N (.c 1)) (stLeaf k)])
def finLeaf : Block :=
  csSum 3 (hZ k) (wE k) (dotS (lE k) (fun i => isLt i .N)
    (fun i p b => rSTfin k (tE k) i p b)
    (fun i q b => BI i (.v 1) (.v 2) q b))
def roundRoot : Block :=
  .seq [tabBlk k MO NO, rndBlk k BI, .loop .N (.loop .N (finLeaf k BI))]
end blk
def roundR : ℕ := 16
def roundOut (k N u v p b : ℕ) : List ℕ :=
  padN roundR [2, u, v, Nat.clog 2 (N + 1) + 1 + Nat.clog 2 (Z.Wfun k N), 1, 0, 8 + p, b]
def roundOutE (k : ℕ) (u v p b : E) : List E :=
  padE roundR [.c 2, u, v, hZ k, .c 1, .c 0, .add (.c 8) p, b]
structure InputsV (P : Prog) (x : List Bool) (self : ℕ) (k : ℕ)
    (BI : E → E → E → E → E → BRef) (MO NO : E → BRef) (n m : ℕ)
    (bib : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Prop where
  bi : ∀ (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ) (ei eu ev ep eb : E),
    ei.eval x.length σ < x.length → eu.eval x.length σ < x.length →
    ev.eval x.length σ < x.length → ep.eval x.length σ < 2 → eb.eval x.length σ < Z.Wfun k x.length →
    ROk P x.length self ctx R σ (BI ei eu ev ep eb) ∧
    refV P x self ctx R σ (BI ei eu ev ep eb) =
      bib (ei.eval x.length σ) (eu.eval x.length σ) (ev.eval x.length σ) (ep.eval x.length σ)
        (eb.eval x.length σ)
  mo : ∀ (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ) (ej : E), ej.eval x.length σ ≤ x.length →
    ROk P x.length self ctx R σ (MO ej) ∧
    refV P x self ctx R σ (MO ej) = decide (ej.eval x.length σ = m)
  no : ∀ (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ) (ej : E), ej.eval x.length σ ≤ x.length →
    ROk P x.length self ctx R σ (NO ej) ∧
    refV P x self ctx R σ (NO ej) = decide (ej.eval x.length σ = n)
structure InputsD (P : Prog) (N self : ℕ) (k : ℕ)
    (BI : E → E → E → E → E → BRef) (MO NO : E → BRef) (D : ℕ) : Prop where
  bi : ∀ (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ) (ei eu ev ep eb : E),
    ei.eval N σ < N → eu.eval N σ < N → ev.eval N σ < N → ep.eval N σ < 2 →
    eb.eval N σ < Z.Wfun k N →
    ROk P N self ctx R σ (BI ei eu ev ep eb) ∧ refD P N self ctx R σ (BI ei eu ev ep eb) ≤ D
  mo : ∀ (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ) (ej : E), ej.eval N σ ≤ N →
    ROk P N self ctx R σ (MO ej) ∧ refD P N self ctx R σ (MO ej) ≤ D
  no : ∀ (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ) (ej : E), ej.eval N σ ≤ N →
    ROk P N self ctx R σ (NO ej) ∧ refD P N self ctx R σ (NO ej) ≤ D
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS Berk
theorem leafAtL_eq (bs : List Block) (c : ℕ) (b : Block) (hc : bs[c]? = some b) (q : List ℕ) :
    leafAtL bs c q = leafAt b q := by
  induction bs generalizing c with
  | nil => simp at hc
  | cons a bs ih =>
    cases c with
    | zero => simp at hc; subst hc; simp [leafAtL]
    | succ c => simp at hc; simp [leafAtL, ih c hc]
theorem coordsL_eq (bs : List Block) (c : ℕ) (b : Block) (hc : bs[c]? = some b) (q d : List ℕ) :
    coordsL bs c q d = coords b q d := by
  induction bs generalizing c with
  | nil => simp at hc
  | cons a bs ih =>
    cases c with
    | zero => simp at hc; subst hc; simp [coordsL]
    | succ c => simp at hc; simp [coordsL, ih c hc]
theorem InRangeL_eq (N : ℕ) (bs : List Block) (c : ℕ) (b : Block) (hc : bs[c]? = some b)
    (q d : List ℕ) : InRangeL N bs c q d = InRange N b q d := by
  induction bs generalizing c with
  | nil => simp at hc
  | cons a bs ih =>
    cases c with
    | zero => simp at hc; subst hc; simp [InRangeL]
    | succ c => simp at hc; simp [InRangeL, ih c hc]
theorem pathCtxL_eq (d : ℕ) (bs : List Block) (c : ℕ) (b : Block) (hc : bs[c]? = some b)
    (q : List ℕ) : pathCtxL d bs c q = pathCtx d b q := by
  induction bs generalizing c with
  | nil => simp at hc
  | cons a bs ih =>
    cases c with
    | zero => simp at hc; subst hc; simp [pathCtxL]
    | succ c => simp at hc; simp [pathCtxL, ih c hc]
theorem ldepthL_eq (bs : List Block) (c : ℕ) (b : Block) (hc : bs[c]? = some b) (q : List ℕ) :
    ldepthL bs c q = ldepth b q := by
  induction bs generalizing c with
  | nil => simp at hc
  | cons a bs ih =>
    cases c with
    | zero => simp at hc; subst hc; simp [ldepthL]
    | succ c => simp at hc; simp [ldepthL, ih c hc]
theorem rsubEnv_root (P : Prog) (N self : ℕ) (root : Block)
    (hP : P.decls[self]? = some (root.compile self)) :
    SubEnv P N self [] (rank root) 0 [] root := by
  refine ⟨rfl, by simp, ?_⟩
  intro q dpre cs dims body hl hc hlen hin
  have := leafEnv_of P N self root hP q dpre cs dims body hl hc hlen hin
  simpa using this
theorem rsubEnv_seq {P : Prog} {N self : ℕ} {top : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
    {bs : List Block} (h : SubEnv P N self top R t pfx (.seq bs)) (c : ℕ) (b : Block)
    (hc : bs[c]? = some b) :
    SubEnv P N self (top ++ [(t, .seq bs)]) R (t + 1) (pfx ++ [c]) b := by
  refine ⟨by simp [(SubEnv.len h)], ?_, ?_⟩
  · intro e he
    simp at he
    rcases he with he | he
    · have := SubEnv.topLt h e he; omega
    · subst he; simp
  · intro q dpre cs dims body hl hcs hlen hin
    have := SubEnv.leaf h (c :: q) dpre (c :: cs) dims body
      (by simp [leafAt, leafAtL_eq bs c b hc, hl])
      (by simp [coords, coordsL_eq bs c b hc, hcs])
      (by simp [ldepth, ldepthL_eq bs c b hc, hlen])
      (by intro dq hdq; simp only [InRange, InRangeL_eq N bs c b hc]; exact hin dq hdq)
    have e1 : t + ldepth (.seq bs) (c :: q) = t + 1 + ldepth b q := by
      simp [ldepth, ldepthL_eq bs c b hc]; omega
    rw [e1] at this
    simpa [pathCtx, pathCtxL_eq (t + 1) bs c b hc, List.append_assoc] using this
theorem rsubEnv_loop {P : Prog} {N self : ℕ} {top : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
    {cnt : E} {b : Block} (h : SubEnv P N self top R t pfx (.loop cnt b)) (i : ℕ)
    (hi : i < cnt.eval N []) :
    SubEnv P N self (top ++ [(t, .loop cnt b)]) R (t + 1) (pfx ++ [i]) b := by
  refine ⟨by simp [(SubEnv.len h)], ?_, ?_⟩
  · intro e he
    simp at he
    rcases he with he | he
    · have := SubEnv.topLt h e he; omega
    · subst he; simp
  · intro q dpre cs dims body hl hcs hlen hin
    have := SubEnv.leaf h q (i :: dpre) (i :: cs) dims body
      (by simp [leafAt, hl])
      (by simp [coords, hcs])
      (by simp [ldepth, hlen])
      (by intro dq hdq; simp only [List.cons_append, InRange]; exact ⟨hi, hin dq hdq⟩)
    have e1 : t + ldepth (.loop cnt b) q = t + 1 + ldepth b q := by
      simp [ldepth]; omega
    rw [e1] at this
    simpa [pathCtx, List.append_assoc] using this
theorem rsubEnv_leaf {P : Prog} {N self : ℕ} {top : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
    {dims : List E} {body : BBody} (h : SubEnv P N self top R t pfx (.leaf dims body)) :
    LeafEnv P N self (top ++ [(t, .leaf dims body)]) R t pfx dims body := by
  have := SubEnv.leaf h [] [] [] dims body (by simp [leafAt]) (by simp [coords]) (by simp [ldepth])
    (by intro dq hdq; simpa [InRange] using hdq)
  simpa [pathCtx, ldepth] using this
theorem getD_padN_add (R t : ℕ) (pfx l : List ℕ) (hlen : pfx.length = t) (j : ℕ) :
    (padN R (pfx ++ l)).getD (t + j) 0 = l.getD j 0 := by
  subst hlen
  simp only [padN, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  by_cases hj : j < l.length
  · rw [List.getElem?_append_left hj]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := l) (by omega)]
    simp [List.getElem?_replicate]
    split_ifs <;> rfl
theorem getD_padN_t (R t : ℕ) (pfx l : List ℕ) (hlen : pfx.length = t) :
    (padN R (pfx ++ l)).getD t 0 = l.getD 0 0 := by
  simpa using getD_padN_add R t pfx l hlen 0
theorem getD_padN_lt (R : ℕ) (pfx l : List ℕ) (i : ℕ) (hi : i < pfx.length) :
    (padN R (pfx ++ l)).getD i 0 = pfx.getD i 0 := by
  simp only [padN, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_left hi]
theorem range_map_padN (R t : ℕ) (pfx l : List ℕ) (hlen : pfx.length = t) :
    (List.range t).map (fun i => (padN R (pfx ++ l)).getD i 0) = pfx := by
  subst hlen
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_padN_lt R pfx l n (by simpa using h1)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
def GoodCtx (top : List (ℕ × Block)) (t : ℕ) (Bk : Block) (ctx : List (ℕ × Block)) : Prop :=
  ∃ c3, ctx = top ++ (t, Bk) :: c3
theorem ctxFind_good {top : List (ℕ × Block)} {t : ℕ} {Bk : Block} {ctx : List (ℕ × Block)}
    (htop : ∀ e ∈ top, e.1 < t) (h : GoodCtx top t Bk ctx) : ctxFind ctx t = some Bk := by
  obtain ⟨c3, rfl⟩ := h
  have : top.find? (fun q => q.1 == t) = none := by
    rw [List.find?_eq_none]
    intro e he
    have := htop e he
    simp; omega
  simp [ctxFind, List.find?_append, this]
theorem locTarget_eq (ctx : List (ℕ × Block)) (R N t : ℕ) (pfx rest : List ℕ) (Bk : Block)
    (hlen : pfx.length = t) (hc : ctxFind ctx t = some Bk) (p : List ℕ) (d : List E) :
    locTarget ctx R N (padN R (pfx ++ rest)) t p d =
      some (padN R (pfx ++ (walk Bk p d).map (E.eval N (padN R (pfx ++ rest))))) := by
  simp only [locTarget, hc, range_map_padN R t pfx rest hlen]
theorem refV_loc (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx rest : List ℕ) (Bk : Block) (hlen : pfx.length = t) (hc : ctxFind ctx t = some Bk)
    (p : List ℕ) (d : List E) :
    refV P x self ctx R (padN R (pfx ++ rest)) (.loc t p d) =
      val P x self (padN R (pfx ++ (walk Bk p d).map (E.eval x.length (padN R (pfx ++ rest))))) := by
  simp only [refV, locTarget_eq ctx R x.length t pfx rest Bk hlen hc]
theorem refD_loc (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx rest : List ℕ) (Bk : Block) (hlen : pfx.length = t) (hc : ctxFind ctx t = some Bk)
    (p : List ℕ) (d : List E) :
    refD P N self ctx R (padN R (pfx ++ rest)) (.loc t p d) =
      dep P N self (padN R (pfx ++ (walk Bk p d).map (E.eval N (padN R (pfx ++ rest))))) := by
  simp only [refD, locTarget_eq ctx R N t pfx rest Bk hlen hc]
def lexS : List ℕ → List ℕ → Prop
  | a :: as, b :: bs => a < b ∨ (a = b ∧ lexS as bs)
  | _, _ => False
theorem lexLt_append_of_lexS : ∀ (a b z1 z2 : List ℕ), lexS a b → lexLt (a ++ z1) (b ++ z2)
  | [], _, _, _, h => by simp [lexS] at h
  | _ :: _, [], _, _, h => by simp [lexS] at h
  | x :: as, y :: bs, z1, z2, h => by
    simp only [lexS] at h
    simp only [List.cons_append, lexLt]
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, lexLt_append_of_lexS as bs z1 z2 h2⟩
theorem lexLt_padN (R : ℕ) (pfx a b : List ℕ) (h : lexS a b) :
    lexLt (padN R (pfx ++ a)) (padN R (pfx ++ b)) := by
  simp only [padN, List.append_assoc]
  generalize R - (pfx ++ a).length = r1
  generalize R - (pfx ++ b).length = r2
  induction pfx with
  | nil => exact lexLt_append_of_lexS a b _ _ h
  | cons c pfx ih =>
    simp only [List.cons_append, lexLt, lt_irrefl, true_and, false_or]; exact ih
theorem ROk_loc (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx rest : List ℕ) (Bk : Block) (hlen : pfx.length = t) (hc : ctxFind ctx t = some Bk)
    (p : List ℕ) (d : List E) (tg : List ℕ)
    (htg : (walk Bk p d).map (E.eval N (padN R (pfx ++ rest))) = tg)
    (hin : List.Forall₂ (· < ·) (padN R (pfx ++ tg)) ((declAt P self).dimsN N))
    (hlex : lexS tg rest) :
    ROk P N self ctx R (padN R (pfx ++ rest)) (.loc t p d) := by
  refine ⟨_, locTarget_eq ctx R N t pfx rest Bk hlen hc p d, ?_, ?_⟩
  · rw [htg]; exact hin
  · rw [htg]; exact lexLt_padN R pfx tg rest hlex
theorem ref_ok (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx rest : List ℕ) (Bk : Block) (hlen : pfx.length = t) (hc : ctxFind ctx t = some Bk)
    (p : List ℕ) (d : List E) (tg : List ℕ)
    (htg : (walk Bk p d).map (E.eval x.length (padN R (pfx ++ rest))) = tg)
    (hin : List.Forall₂ (· < ·) (padN R (pfx ++ tg)) ((declAt P self).dimsN x.length))
    (hlex : lexS tg rest) :
    ROk P x.length self ctx R (padN R (pfx ++ rest)) (.loc t p d) ∧
      refV P x self ctx R (padN R (pfx ++ rest)) (.loc t p d) = val P x self (padN R (pfx ++ tg)) :=
  ⟨ROk_loc P x.length self ctx R t pfx rest Bk hlen hc p d tg htg hin hlex, by
    rw [refV_loc P x self ctx R t pfx rest Bk hlen hc, htg]⟩
theorem ref_dep (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx rest : List ℕ) (Bk : Block) (hlen : pfx.length = t) (hc : ctxFind ctx t = some Bk)
    (p : List ℕ) (d : List E) (tg : List ℕ)
    (htg : (walk Bk p d).map (E.eval N (padN R (pfx ++ rest))) = tg)
    (hin : List.Forall₂ (· < ·) (padN R (pfx ++ tg)) ((declAt P self).dimsN N))
    (hlex : lexS tg rest) :
    ROk P N self ctx R (padN R (pfx ++ rest)) (.loc t p d) ∧
      refD P N self ctx R (padN R (pfx ++ rest)) (.loc t p d) = dep P N self (padN R (pfx ++ tg)) :=
  ⟨ROk_loc P N self ctx R t pfx rest Bk hlen hc p d tg htg hin hlex, by
    rw [refD_loc P N self ctx R t pfx rest Bk hlen hc, htg]⟩
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS Berk
def tv (op : Bool) (bit : ℕ → Bool) (l j : ℕ) : Bool :=
  if op then decide (∀ i < 2 ^ l, bit (j * 2 ^ l + i) = true)
  else decide (∃ i < 2 ^ l, bit (j * 2 ^ l + i) = true)
theorem tv_zero (op : Bool) (bit : ℕ → Bool) (j : ℕ) : tv op bit 0 j = bit j := by
  cases op <;> simp [tv]
theorem tv_succ (op : Bool) (bit : ℕ → Bool) (l j : ℕ) :
    tv op bit (l + 1) j =
      if op then (tv op bit l (2 * j) && tv op bit l (2 * j + 1))
      else (tv op bit l (2 * j) || tv op bit l (2 * j + 1)) := by
  have e1 : ∀ i, j * 2 ^ (l + 1) + i = 2 * j * 2 ^ l + i := fun i => by rw [pow_succ]; ring
  have e2 : ∀ i, (2 * j + 1) * 2 ^ l + i = 2 * j * 2 ^ l + (2 ^ l + i) := fun i => by ring
  have hp : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [pow_succ]; ring
  cases op
  · simp only [tv, Bool.false_eq_true, if_false, e1, e2]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, Bool.or_eq_true]
    constructor
    · rintro ⟨i, hi, h⟩
      by_cases hil : i < 2 ^ l
      · exact Or.inl ⟨i, hil, h⟩
      · refine Or.inr ⟨i - 2 ^ l, by omega, ?_⟩
        rw [show 2 ^ l + (i - 2 ^ l) = i by omega]; exact h
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨i, by omega, h⟩
      · exact ⟨2 ^ l + i, by omega, h⟩
  · simp only [tv, if_true, e1, e2]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · intro h
      exact ⟨fun i hi => h i (by omega), fun i hi => h _ (by omega)⟩
    · rintro ⟨h1, h2⟩ i hi
      by_cases hil : i < 2 ^ l
      · exact h1 i hil
      · have := h2 (i - 2 ^ l) (by omega)
        rwa [show 2 ^ l + (i - 2 ^ l) = i by omega] at this
theorem bv_ite0 (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R : ℕ)
    (σ : List ℕ) (e : E) (a b : BBody) :
    bv P x self ctx R σ (.ite (.c 0) e a b) =
      if 0 < e.eval x.length σ then bv P x self ctx R σ a else bv P x self ctx R σ b := rfl
theorem BOk_ite0 (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R : ℕ)
    (σ : List ℕ) (e : E) (a b : BBody) :
    BOk P N self ctx R σ (.ite (.c 0) e a b) =
      if 0 < e.eval N σ then BOk P N self ctx R σ a else BOk P N self ctx R σ b := rfl
theorem bd_ite0 (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R : ℕ)
    (σ : List ℕ) (e : E) (a b : BBody) :
    bd P N self ctx R σ (.ite (.c 0) e a b) =
      if 0 < e.eval N σ then bd P N self ctx R σ a else bd P N self ctx R σ b := rfl
theorem tb_BOk (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ) (σ : List ℕ)
    (hE opE : E) (S : E → BBody)
    (h1 : ¬ (E.v t).eval N σ < (E.c 1).eval N σ)
    (h2 : (E.v (t+1)).eval N σ < (E.div (.pow2 hE) (pw2c (.v t) hE)).eval N σ) :
    BOk P N self ctx R σ (treeBody t hE opE S) ↔
     (ROk P N self ctx R σ (.loc t [] [E.sub (.v t) (.c 1), E.mul (.c 2) (.v (t + 1))]) ∧
      ROk P N self ctx R σ (.loc t [] [E.sub (.v t) (.c 1), E.add (E.mul (.c 2) (.v (t + 1))) (.c 1)])) := by
  unfold treeBody
  simp only [BOk]
  rw [if_neg h1, if_pos h2]
  by_cases hc : (E.c 0).eval N σ < opE.eval N σ
  · rw [if_pos hc]
  · rw [if_neg hc]
theorem tb_bv (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ) (σ : List ℕ)
    (hE opE : E) (S : E → BBody)
    (h1 : ¬ (E.v t).eval x.length σ < (E.c 1).eval x.length σ)
    (h2 : (E.v (t+1)).eval x.length σ < (E.div (.pow2 hE) (pw2c (.v t) hE)).eval x.length σ) :
    bv P x self ctx R σ (treeBody t hE opE S) =
     (if 0 < opE.eval x.length σ then
       (refV P x self ctx R σ (.loc t [] [E.sub (.v t) (.c 1), E.mul (.c 2) (.v (t + 1))]) &&
        refV P x self ctx R σ (.loc t [] [E.sub (.v t) (.c 1), E.add (E.mul (.c 2) (.v (t + 1))) (.c 1)]))
      else
       (refV P x self ctx R σ (.loc t [] [E.sub (.v t) (.c 1), E.mul (.c 2) (.v (t + 1))]) ||
        refV P x self ctx R σ (.loc t [] [E.sub (.v t) (.c 1), E.add (E.mul (.c 2) (.v (t + 1))) (.c 1)]))) := by
  unfold treeBody
  simp only [bv]
  rw [if_neg h1, if_pos h2]
  by_cases hc : (E.c 0).eval x.length σ < opE.eval x.length σ
  · rw [if_pos hc, if_pos (by simpa [E.eval] using hc)]
  · rw [if_neg hc, if_neg (by simpa [E.eval] using hc)]
theorem tb_bd (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ) (σ : List ℕ)
    (hE opE : E) (S : E → BBody)
    (h1 : ¬ (E.v t).eval N σ < (E.c 1).eval N σ)
    (h2 : (E.v (t+1)).eval N σ < (E.div (.pow2 hE) (pw2c (.v t) hE)).eval N σ) :
    bd P N self ctx R σ (treeBody t hE opE S) =
     max (refD P N self ctx R σ (.loc t [] [E.sub (.v t) (.c 1), E.mul (.c 2) (.v (t + 1))]))
      (refD P N self ctx R σ (.loc t [] [E.sub (.v t) (.c 1), E.add (E.mul (.c 2) (.v (t + 1))) (.c 1)])) + 1 := by
  unfold treeBody
  simp only [bd]
  rw [if_neg h1, if_pos h2]
  by_cases hc : (E.c 0).eval N σ < opE.eval N σ
  · rw [if_pos hc]
  · rw [if_neg hc]
theorem tb0_BOk (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ) (σ : List ℕ)
    (hE opE : E) (S : E → BBody) (h1 : (E.v t).eval N σ < (E.c 1).eval N σ) :
    BOk P N self ctx R σ (treeBody t hE opE S) ↔ BOk P N self ctx R σ (S (.v (t + 1))) := by
  unfold treeBody; simp only [BOk]; rw [if_pos h1]
theorem tb0_bv (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (σ : List ℕ) (hE opE : E) (S : E → BBody) (h1 : (E.v t).eval x.length σ < (E.c 1).eval x.length σ) :
    bv P x self ctx R σ (treeBody t hE opE S) = bv P x self ctx R σ (S (.v (t + 1))) := by
  unfold treeBody; simp only [bv]; rw [if_pos h1]
theorem tb0_bd (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ) (σ : List ℕ)
    (hE opE : E) (S : E → BBody) (h1 : (E.v t).eval N σ < (E.c 1).eval N σ) :
    bd P N self ctx R σ (treeBody t hE opE S) = bd P N self ctx R σ (S (.v (t + 1))) := by
  unfold treeBody; simp only [bd]; rw [if_pos h1]
section tree
variable {P : Prog} {self : ℕ} {ctx : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
  {hE opE : E} {S : E → BBody}
theorem tree_inr {N : ℕ} (env : LeafEnv P N self ctx R t pfx (treeDims hE) (treeBody t hE opE S))
    (h : ℕ) (hh : hE.eval N [] = h) (l j : ℕ) (hl : l ≤ h) (hj : j < 2 ^ h) :
    List.Forall₂ (· < ·) (padN R (pfx ++ [l, j])) ((declAt P self).dimsN N) :=
  env.inr [l, j] (by simp [treeDims, E.eval, hh]; omega)
theorem tree_ev {N : ℕ} (env : LeafEnv P N self ctx R t pfx (treeDims hE) (treeBody t hE opE S))
    (l j : ℕ) : (padN R (pfx ++ [l, j])).getD t 0 = l ∧
      (padN R (pfx ++ [l, j])).getD (t + 1) 0 = j := by
  have h0 := getD_padN_add R t pfx [l, j] env.len 0
  have h1 := getD_padN_add R t pfx [l, j] env.len 1
  exact ⟨by simpa using h0, by simpa using h1⟩
theorem tree_loc {N : ℕ} (env : LeafEnv P N self ctx R t pfx (treeDims hE) (treeBody t hE opE S))
    (rest : List ℕ) (a b : E) :
    locTarget ctx R N (padN R (pfx ++ rest)) t [] [a, b] =
      some (padN R (pfx ++ [a.eval N (padN R (pfx ++ rest)), b.eval N (padN R (pfx ++ rest))])) := by
  rw [locTarget_eq ctx R N t pfx rest _ env.len env.find]
  simp [walk]
theorem tree_conds {N : ℕ} (env : LeafEnv P N self ctx R t pfx (treeDims hE) (treeBody t hE opE S))
    (h : ℕ) (hh : ∀ σ, hE.eval N σ = h) (l j : ℕ) (hl : l + 1 ≤ h) (hj : j < 2 ^ (h - (l + 1))) :
    ¬ (E.v t).eval N (padN R (pfx ++ [l + 1, j])) < (E.c 1).eval N (padN R (pfx ++ [l + 1, j])) ∧
    (E.v (t+1)).eval N (padN R (pfx ++ [l + 1, j])) <
      (E.div (.pow2 hE) (pw2c (.v t) hE)).eval N (padN R (pfx ++ [l + 1, j])) := by
  have ev := tree_ev env (l + 1) j
  have hmin : (if l + 1 < h then l + 1 else h) = l + 1 := by split_ifs <;> omega
  simp only [E.eval, pw2c, ev.1, ev.2, hh, hmin]
  refine ⟨by omega, ?_⟩
  rw [Nat.pow_div hl (by norm_num)]; exact hj
theorem tree_c0 {N : ℕ} (env : LeafEnv P N self ctx R t pfx (treeDims hE) (treeBody t hE opE S))
    (j : ℕ) : (E.v t).eval N (padN R (pfx ++ [0, j])) < (E.c 1).eval N (padN R (pfx ++ [0, j])) := by
  have ev := tree_ev env 0 j
  simp only [E.eval, ev.1]; omega
theorem tree_val_node (x : List Bool)
    (env : LeafEnv P x.length self ctx R t pfx (treeDims hE) (treeBody t hE opE S))
    (h : ℕ) (hh : ∀ σ, hE.eval x.length σ = h) (op : Bool)
    (hop : ∀ dq, (0 < opE.eval x.length (padN R (pfx ++ dq)) ↔ op = true)) (bit : ℕ → Bool)
    (hS : ∀ j < 2 ^ h, BOk P x.length self ctx R (padN R (pfx ++ [0, j])) (S (.v (t + 1))) ∧
      bv P x self ctx R (padN R (pfx ++ [0, j])) (S (.v (t + 1))) = bit j) :
    ∀ l ≤ h, ∀ j < 2 ^ (h - l), val P x self (padN R (pfx ++ [l, j])) = tv op bit l j := by
  intro l
  induction l with
  | zero =>
    intro _ j hj
    have hj' : j < 2 ^ h := by simpa using hj
    have hd : List.Forall₂ (· < ·) [0, j] ((treeDims hE).map (E.eval x.length [])) := by
      simp [treeDims, E.eval, hh, hj']
    rw [env.hval x rfl [0, j] hd, tv_zero, tb0_bv _ _ _ _ _ _ _ _ _ _ (tree_c0 env j)]
    · exact (hS j hj').2
    · rw [tb0_BOk _ _ _ _ _ _ _ _ _ _ (tree_c0 env j)]; exact (hS j hj').1
  | succ l ih =>
    intro hl j hj
    have hjh : j < 2 ^ h := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hd : List.Forall₂ (· < ·) [l + 1, j] ((treeDims hE).map (E.eval x.length [])) := by
      simp [treeDims, E.eval, hh, hjh]; omega
    have hpow : 2 ^ (h - l) = 2 * 2 ^ (h - (l + 1)) := by
      rw [show h - l = h - (l + 1) + 1 by omega, pow_succ]; ring
    have ev := tree_ev env (l + 1) j
    have cc := tree_conds env h hh l j hl hj
    have hc0 := ih (by omega) (2 * j) (by omega)
    have hc1 := ih (by omega) (2 * j + 1) (by omega)
    have hin0 := tree_inr env h (hh []) l (2 * j) (by omega)
      (lt_of_lt_of_le (by omega : 2 * j < 2 ^ (h - l)) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hin1 := tree_inr env h (hh []) l (2 * j + 1) (by omega)
      (lt_of_lt_of_le (by omega : 2 * j + 1 < 2 ^ (h - l)) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have r0 := ref_ok P x self ctx R t pfx [l + 1, j] _ env.len env.find [] [E.sub (.v t) (.c 1),
      E.mul (.c 2) (.v (t + 1))] [l, 2 * j]
      (by simp only [walk, List.map_cons, List.map_nil, E.eval, ev.1, ev.2, Nat.add_sub_cancel])
      hin0 (by simp [lexS])
    have r1 := ref_ok P x self ctx R t pfx [l + 1, j] _ env.len env.find [] [E.sub (.v t) (.c 1),
      E.add (E.mul (.c 2) (.v (t + 1))) (.c 1)] [l, 2 * j + 1]
      (by simp only [walk, List.map_cons, List.map_nil, E.eval, ev.1, ev.2, Nat.add_sub_cancel])
      hin1 (by simp [lexS])
    have hop' := hop [l + 1, j]
    rw [env.hval x rfl [l + 1, j] hd, tv_succ, ← hc0, ← hc1, tb_bv _ _ _ _ _ _ _ _ _ _ cc.1 cc.2,
      r0.2, r1.2]
    · by_cases hb : op = true
      · rw [if_pos (hop'.2 hb), if_pos hb]
      · rw [if_neg (fun h' => hb (hop'.1 h')), if_neg hb]
    · rw [tb_BOk _ _ _ _ _ _ _ _ _ _ cc.1 cc.2]; exact ⟨r0.1, r1.1⟩
theorem tree_val (x : List Bool)
    (env : LeafEnv P x.length self ctx R t pfx (treeDims hE) (treeBody t hE opE S))
    (h : ℕ) (hh : ∀ σ, hE.eval x.length σ = h) (op : Bool)
    (hop : ∀ dq, (0 < opE.eval x.length (padN R (pfx ++ dq)) ↔ op = true)) (bit : ℕ → Bool)
    (hS : ∀ j < 2 ^ h, BOk P x.length self ctx R (padN R (pfx ++ [0, j])) (S (.v (t + 1))) ∧
      bv P x self ctx R (padN R (pfx ++ [0, j])) (S (.v (t + 1))) = bit j) :
    val P x self (padN R (pfx ++ [h, 0])) =
      if op then decide (∀ i < 2 ^ h, bit i = true) else decide (∃ i < 2 ^ h, bit i = true) := by
  rw [tree_val_node x env h hh op hop bit hS h le_rfl 0 (by simp)]
  simp [tv]
theorem tree_dep_node {N : ℕ}
    (env : LeafEnv P N self ctx R t pfx (treeDims hE) (treeBody t hE opE S))
    (h : ℕ) (hh : ∀ σ, hE.eval N σ = h) (D : ℕ)
    (hS : ∀ j < 2 ^ h, BOk P N self ctx R (padN R (pfx ++ [0, j])) (S (.v (t + 1))) ∧
      bd P N self ctx R (padN R (pfx ++ [0, j])) (S (.v (t + 1))) ≤ D) :
    ∀ l ≤ h, ∀ j < 2 ^ (h - l), dep P N self (padN R (pfx ++ [l, j])) ≤ D + l := by
  intro l
  induction l with
  | zero =>
    intro _ j hj
    have hj' : j < 2 ^ h := by simpa using hj
    have hd : List.Forall₂ (· < ·) [0, j] ((treeDims hE).map (E.eval N [])) := by
      simp [treeDims, E.eval, hh, hj']
    refine le_trans (env.hdep [0, j] hd ?_) ?_
    · rw [tb0_BOk _ _ _ _ _ _ _ _ _ _ (tree_c0 env j)]; exact (hS j hj').1
    · rw [tb0_bd _ _ _ _ _ _ _ _ _ _ (tree_c0 env j)]; simpa using (hS j hj').2
  | succ l ih =>
    intro hl j hj
    have hjh : j < 2 ^ h := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hd : List.Forall₂ (· < ·) [l + 1, j] ((treeDims hE).map (E.eval N [])) := by
      simp [treeDims, E.eval, hh, hjh]; omega
    have hpow : 2 ^ (h - l) = 2 * 2 ^ (h - (l + 1)) := by
      rw [show h - l = h - (l + 1) + 1 by omega, pow_succ]; ring
    have ev := tree_ev env (l + 1) j
    have cc := tree_conds env h hh l j hl hj
    have hc0 := ih (by omega) (2 * j) (by omega)
    have hc1 := ih (by omega) (2 * j + 1) (by omega)
    have hin0 := tree_inr env h (hh []) l (2 * j) (by omega)
      (lt_of_lt_of_le (by omega : 2 * j < 2 ^ (h - l)) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hin1 := tree_inr env h (hh []) l (2 * j + 1) (by omega)
      (lt_of_lt_of_le (by omega : 2 * j + 1 < 2 ^ (h - l)) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have r0 := ref_dep P N self ctx R t pfx [l + 1, j] _ env.len env.find [] [E.sub (.v t) (.c 1),
      E.mul (.c 2) (.v (t + 1))] [l, 2 * j]
      (by simp only [walk, List.map_cons, List.map_nil, E.eval, ev.1, ev.2, Nat.add_sub_cancel])
      hin0 (by simp [lexS])
    have r1 := ref_dep P N self ctx R t pfx [l + 1, j] _ env.len env.find [] [E.sub (.v t) (.c 1),
      E.add (E.mul (.c 2) (.v (t + 1))) (.c 1)] [l, 2 * j + 1]
      (by simp only [walk, List.map_cons, List.map_nil, E.eval, ev.1, ev.2, Nat.add_sub_cancel])
      hin1 (by simp [lexS])
    refine le_trans (env.hdep [l + 1, j] hd
      ((tb_BOk _ _ _ _ _ _ _ _ _ _ cc.1 cc.2).2 ⟨r0.1, r1.1⟩)) ?_
    rw [tb_bd _ _ _ _ _ _ _ _ _ _ cc.1 cc.2, r0.2, r1.2]
    omega
theorem tree_dep {N : ℕ}
    (env : LeafEnv P N self ctx R t pfx (treeDims hE) (treeBody t hE opE S))
    (h : ℕ) (hh : ∀ σ, hE.eval N σ = h) (D : ℕ)
    (hS : ∀ j < 2 ^ h, BOk P N self ctx R (padN R (pfx ++ [0, j])) (S (.v (t + 1))) ∧
      bd P N self ctx R (padN R (pfx ++ [0, j])) (S (.v (t + 1))) ≤ D) :
    dep P N self (padN R (pfx ++ [h, 0])) ≤ D + h :=
  tree_dep_node env h hh D hS h le_rfl 0 (by simp)
end tree
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
def fmStep (rk : ℕ → ℕ) (best c : ℕ) : ℕ := if rk best < rk c then c else best
theorem fold_spec (rk : ℕ → ℕ) : ∀ (xs : List ℕ) (b : ℕ) (Q : ℕ → Prop), Q b →
    (∀ y, Q y → rk y ≤ rk b) → (∀ y, Q y → y < b → rk y < rk b) →
    (∀ y, Q y → ∀ z ∈ xs, y < z) → xs.Pairwise (· < ·) →
    (Q (xs.foldl (fmStep rk) b) ∨ xs.foldl (fmStep rk) b ∈ xs) ∧
    (∀ y, (Q y ∨ y ∈ xs) → rk y ≤ rk (xs.foldl (fmStep rk) b)) ∧
    (∀ y, (Q y ∨ y ∈ xs) → y < xs.foldl (fmStep rk) b → rk y < rk (xs.foldl (fmStep rk) b)) := by
  intro xs
  induction xs with
  | nil =>
    intro b Q hb h1 h2 _ _
    simp only [List.foldl_nil, List.not_mem_nil, or_false]
    exact ⟨hb, h1, h2⟩
  | cons c xs ih =>
    intro b Q hb h1 h2 h3 hp
    rw [List.pairwise_cons] at hp
    simp only [List.foldl_cons]
    have hbc : b < c := h3 b hb c (by simp)
    have key := ih (fmStep rk b c) (fun y => Q y ∨ y = c)
      (by unfold fmStep; split_ifs <;> simp [hb])
      (by
        intro y hy; unfold fmStep
        split_ifs with h
        · rcases hy with hy | rfl
          · exact le_trans (h1 y hy) h.le
          · exact le_rfl
        · rcases hy with hy | rfl
          · exact h1 y hy
          · omega)
      (by
        intro y hy hlt; unfold fmStep at hlt ⊢
        split_ifs at hlt ⊢ with h
        · rcases hy with hy | rfl
          · exact lt_of_le_of_lt (h1 y hy) h
          · omega
        · rcases hy with hy | rfl
          · exact h2 y hy hlt
          · omega)
      (by
        intro y hy z hz
        rcases hy with hy | rfl
        · exact h3 y hy z (by simp [hz])
        · exact hp.1 z hz)
      hp.2
    obtain ⟨k1, k2, k3⟩ := key
    refine ⟨?_, ?_, ?_⟩
    · rcases k1 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
      · exact Or.inr (by simp [h])
    · intro y hy
      apply k2
      simp only [List.mem_cons] at hy
      tauto
    · intro y hy hlt
      apply k3 y _ hlt
      simp only [List.mem_cons] at hy
      tauto
theorem fm_unique (rk : ℕ → ℕ) (Pm : ℕ → Prop) (a b : ℕ)
    (ha : Pm a ∧ (∀ y, Pm y → rk y ≤ rk a) ∧ (∀ y, Pm y → y < a → rk y < rk a))
    (hb : Pm b ∧ (∀ y, Pm y → rk y ≤ rk b) ∧ (∀ y, Pm y → y < b → rk y < rk b)) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have := hb.2.2 a ha.1 h; have := ha.2.1 b hb.1; omega
  · exact h
  · have := ha.2.2 b hb.1 h; have := hb.2.1 a ha.1; omega
theorem firstMax_map {α : Type} (r : α → ℕ) (d : α) (f : ℕ → α) (rk : ℕ → ℕ) (x : ℕ)
    (xs : List ℕ) (hr : ∀ c ∈ x :: xs, r (f c) = rk c) :
    Z.firstMax r d ((x :: xs).map f) = f (xs.foldl (fmStep rk) x) := by
  simp only [List.map_cons, Z.firstMax]
  have : ∀ (ys : List ℕ) (b : ℕ), b ∈ x :: xs → (∀ y ∈ ys, y ∈ x :: xs) →
      (ys.map f).foldl (fun best c => if r best < r c then c else best) (f b) =
        f (ys.foldl (fmStep rk) b) := by
    intro ys
    induction ys with
    | nil => intro b _ _; simp
    | cons y ys ih =>
      intro b hb hys
      simp only [List.map_cons, List.foldl_cons]
      have hy : y ∈ x :: xs := hys y (by simp)
      rw [hr b hb, hr y hy]
      unfold fmStep
      split_ifs
      · exact ih y hy (fun z hz => hys z (by simp [hz]))
      · exact ih b hb (fun z hz => hys z (by simp [hz]))
  exact this xs x (by simp) (fun y hy => by simp [hy])
theorem sel_spec {α : Type} (r : α → ℕ) (d : α) (f : ℕ → α) (rk : ℕ → ℕ) (K : ℕ)
    (p : ℕ → Bool) (hne : ∃ c < K, p c = true)
    (hr : ∀ c < K, p c = true → r (f c) = rk c) :
    ∃ cs, cs < K ∧ p cs = true ∧
      Z.firstMax r d (((List.range K).filter p).map f) = f cs ∧
      ∀ c < K, ((p c = true ∧ (∀ c' < c, p c' = true → rk c' < rk c) ∧
        (∀ c', c < c' → c' < K → p c' = true → rk c' ≤ rk c)) ↔ c = cs) := by
  obtain ⟨c0, hc0, hpc0⟩ := hne
  have hsorted : ((List.range K).filter p).Pairwise (· < ·) :=
    List.Pairwise.filter _ (List.pairwise_lt_range)
  have hmem : ∀ y, y ∈ (List.range K).filter p ↔ y < K ∧ p y = true := by
    intro y; simp
  cases hl : (List.range K).filter p with
  | nil =>
    exfalso
    have := (hmem c0).2 ⟨hc0, hpc0⟩
    rw [hl] at this; simp at this
  | cons x xs =>
    rw [hl] at hsorted
    have hmem' : ∀ y, y ∈ x :: xs ↔ y < K ∧ p y = true := by intro y; rw [← hl]; exact hmem y
    have hp := List.pairwise_cons.1 hsorted
    have spec := fold_spec rk xs x (fun y => y = x) rfl (fun y hy => by rw [hy])
      (fun y hy hlt => by omega) (fun y hy z hz => by rw [hy]; exact hp.1 z hz) hp.2
    set cs := xs.foldl (fmStep rk) x
    have hcsm : cs ∈ x :: xs := by
      rcases spec.1 with h | h
      · rw [h]; simp
      · simp [h]
    have hcsK := ((hmem' cs).1 hcsm)
    refine ⟨cs, hcsK.1, hcsK.2, ?_, ?_⟩
    · exact firstMax_map r d f rk x xs (fun c hc => hr c ((hmem' c).1 hc).1 ((hmem' c).1 hc).2)
    · intro c hcK
      have hPm : ∀ y, (y = x ∨ y ∈ xs) ↔ (y < K ∧ p y = true) := by
        intro y; rw [← hmem' y]; simp
      constructor
      · rintro ⟨hpc, hlt, hge⟩
        apply fm_unique rk (fun y => y < K ∧ p y = true) c cs
        · refine ⟨⟨hcK, hpc⟩, ?_, ?_⟩
          · intro y ⟨hyK, hpy⟩
            rcases lt_trichotomy y c with h | h | h
            · exact (hlt y h hpy).le
            · rw [h]
            · exact hge y h hyK hpy
          · intro y ⟨_, hpy⟩ h; exact hlt y h hpy
        · refine ⟨hcsK, ?_, ?_⟩
          · intro y hy; exact spec.2.1 y ((hPm y).2 hy)
          · intro y hy h; exact spec.2.2 y ((hPm y).2 hy) h
      · rintro rfl
        refine ⟨hcsK.2, ?_, ?_⟩
        · intro c' h hpc'; exact spec.2.2 c' ((hPm c').2 ⟨by omega, hpc'⟩) h
        · intro c' _ hc'K hpc'; exact spec.2.1 c' ((hPm c').2 ⟨hc'K, hpc'⟩)
theorem filter_range_lt (B B' : ℕ) (h : B' ≤ B) :
    (List.range B).filter (fun x => decide (x < B')) = List.range B' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.filter_append, List.filter_eq_self.2 (by simp),
    List.filter_eq_nil_iff.2 (by simp)]
  simp
theorem filter_range_mul_mod {α : Type} (A B B' : ℕ) (hB0 : 0 < B) (hB : B' ≤ B)
    (g : ℕ → ℕ → α) :
    (List.range A).flatMap (fun a => (List.range B').map (g a)) =
      ((List.range (A * B)).filter (fun c => decide (c % B < B'))).map
        (fun c => g (c / B) (c % B)) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.filter_append,
      List.map_append]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.filter_map, List.map_map]
    have e : (List.range B).filter ((fun c => decide (c % B < B')) ∘ (fun x => A * B + x)) =
        (List.range B).filter (fun x => decide (x < B')) := by
      apply List.filter_congr
      intro x hx
      simp only [List.mem_range] at hx
      simp only [Function.comp, Nat.mul_comm A B, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    rw [e, filter_range_lt B B' hB]
    apply List.map_congr_left
    intro x hx
    simp only [List.mem_range] at hx
    have hxB : x < B := by omega
    simp only [Function.comp]
    rw [show A * B + x = x + A * B by ring, Nat.add_mul_div_right _ _ hB0, Nat.div_eq_of_lt hxB,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxB, zero_add]
theorem filter_range_extend (M K : ℕ) (hMK : M ≤ K) (p : ℕ → Bool) (hp : ∀ c, p c = true → c < M) :
    (List.range M).filter p = (List.range K).filter p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMK
  rw [List.range_add, List.filter_append]
  have : ((List.range d).map (M + ·)).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨a', _, rfl⟩ := ha
    intro hpa; have := hp _ hpa; omega
  rw [this, List.append_nil]
def padZ {n : ℕ} (N : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin N) (Fin N) ℤ :=
  fun u v => if h : u.val < n ∧ v.val < n then M ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ else 0
open Matrix in
theorem padZ_eq_reindex {n : ℕ} (N : ℕ) (hn : n ≤ N) (M : Matrix (Fin n) (Fin n) ℤ) :
    padZ N M = reindex (finSumFinEquiv.trans (finCongr (by omega : n + (N - n) = N)))
      (finSumFinEquiv.trans (finCongr (by omega : n + (N - n) = N)))
      (fromBlocks M 0 0 (0 : Matrix (Fin (N - n)) (Fin (N - n)) ℤ)) := by
  ext u v
  simp only [padZ, reindex_apply, submatrix_apply, Equiv.symm_trans_apply, finCongr_symm]
  by_cases hu : u.val < n <;> by_cases hv : v.val < n
  · rw [dif_pos ⟨hu, hv⟩]
    have e1 : finSumFinEquiv.symm ((finCongr (by omega : N = n + (N - n))) u) = Sum.inl ⟨u.val, hu⟩ := by
      rw [Equiv.symm_apply_eq]; ext; simp
    have e2 : finSumFinEquiv.symm ((finCongr (by omega : N = n + (N - n))) v) = Sum.inl ⟨v.val, hv⟩ := by
      rw [Equiv.symm_apply_eq]; ext; simp
    rw [e1, e2]; rfl
  all_goals
    rw [dif_neg (by omega)]
    rcases h1 : finSumFinEquiv.symm ((finCongr (by omega : N = n + (N - n))) u) with a | a <;>
    rcases h2 : finSumFinEquiv.symm ((finCongr (by omega : N = n + (N - n))) v) with b | b <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply]
    all_goals
      rw [Equiv.symm_apply_eq] at h1 h2
      have h1' := congrArg Fin.val h1
      have h2' := congrArg Fin.val h2
      simp at h1' h2'
      omega
open Matrix in
theorem charpolyRev_padZ {n : ℕ} (N : ℕ) (hn : n ≤ N) (M : Matrix (Fin n) (Fin n) ℤ) :
    (padZ N M).charpolyRev = M.charpolyRev := by
  rw [← reverse_charpoly, ← reverse_charpoly, padZ_eq_reindex N hn M, charpoly_reindex,
    charpoly_fromBlocks_zero₁₂, charpoly_zero, Polynomial.reverse_mul_X_pow]
end Round
end UC
end CommutativeRankNC.Approximation
end
section
noncomputable section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
section model
variable (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n) (N : ℕ)
def bintZ (i u v : ℕ) : ℤ :=
  if h : i < m ∧ u < n ∧ v < n then Z.Bint B ⟨i, h.1⟩ ⟨u, h.2.1⟩ ⟨v, h.2.2⟩ else 0
def stv (r i : ℕ) : ℤ :=
  if h : i < m then (Z.stAt k B r).1 ⟨i, h⟩ else if i = N then (Z.stAt k B r).2 else 0
def btv (m : ℕ) (c j : ℕ) : ℤ :=
  if h : j < m + 1 then subsetSignSum k (m + 1) (c / (N + 1) / 2 ^ k) (c / (N + 1) % 2 ^ k) ⟨j, h⟩
  else 0
def dv (m : ℕ) (c : ℕ) : ℤ := if btv k N m c 0 = 0 then 1 else btv k N m c 0
def faZ (m : ℕ) (jj c i tm : ℕ) : ℤ :=
  if jj = 0 then
    (if tm = 2 then (if h : i < m then (if signSeed m 4 c ⟨i, h⟩ then -1 else 1)
      else if i = N then 1 else 0) else 0)
  else
    (if tm = 0 then dv k N m c
     else if tm = 1 then (if i < m then ((c % (N + 1) : ℕ) : ℤ) * btv k N m c (i + 1) else 0)
     else 0)
def fbZ (st : ℕ → ℤ) (r i tm : ℕ) : ℤ :=
  if tm = 0 then (if 1 ≤ r then st i else 0)
  else if tm = 1 then (if 1 ≤ r then st N else 0)
  else if tm = 2 then 1 else 0
def candZ (r c i : ℕ) : ℤ :=
  ∑ tm ∈ Finset.range 4, faZ k N m (min r 1) c i tm * fbZ N (stv k B N (r - 1)) r i tm
def zmZ (r c u v : ℕ) : ℤ := ∑ i ∈ Finset.range N, candZ k B N r c i * bintZ B i u v
def grZ (r c u w : ℕ) : ℤ := ∑ v ∈ Finset.range N, zmZ k B N r c v u * zmZ k B N r c v w
def grM (r c : ℕ) : Matrix (Fin N) (Fin N) ℤ := fun u w => grZ k B N r c u w
def coefv (r c : ℕ) : Fin m → ℤ := fun i => candZ k B N r c i
def realB (n m : ℕ) (r c : ℕ) : Bool :=
  if r = 0 then decide (c < seedCard m 4)
  else decide (c / (N + 1) < seedCard (m + 1) 4 ^ k * 2 ^ k ∧ c % (N + 1) ≤ n)
def numK : ℕ := max (seedCard N 4) (seedCard (N + 1) 4 ^ k * 2 ^ k * (N + 1))
end model
section closed
variable (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n) (N : ℕ)
theorem candZ_zero (c i : ℕ) : candZ k B N 0 c i = faZ k N m 0 c i 2 := by
  simp [candZ, Finset.sum_range_succ, fbZ, faZ]
theorem candZ_succ (j c i : ℕ) :
    candZ k B N (j + 1) c i = dv k N m c * stv k B N j i + faZ k N m 1 c i 1 * stv k B N j N := by
  simp [candZ, Finset.sum_range_succ, fbZ, faZ]
end closed
section lists
variable (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n) (N : ℕ)
theorem seedCard_mono (a b : ℕ) (h : a ≤ b) : seedCard a 4 ≤ seedCard b 4 := by
  unfold seedCard fieldCard fieldDegree
  apply Nat.pow_le_pow_left
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.clog_mono_right
  exact max_le_max le_rfl h
theorem initCands_slots (hm : m ≤ N) (K : ℕ) (hK : seedCard m 4 ≤ K) :
    Z.initCands m = ((List.range K).filter (realB k N n m 0)).map (coefv k B N 0) := by
  have e1 : (List.range K).filter (realB k N n m 0) =
      (List.range (seedCard m 4)).filter (fun c => decide (c < seedCard m 4)) := by
    rw [filter_range_extend (seedCard m 4) K hK]
    · apply List.filter_congr; intro c _; simp [realB]
    · intro c hc; simpa using hc
  rw [e1, filter_range_lt _ _ le_rfl, Z.initCands, signList, List.map_map]
  apply List.map_congr_left
  intro a _
  funext i
  simp [coefv, candZ_zero, faZ, i.isLt]
theorem dirInt_slots (m : ℕ) :
    Z.dirInt k m = (List.range (seedCard (m + 1) 4 ^ k * 2 ^ k)).map (fun ds =>
      (if subsetSignSum k (m + 1) (ds / 2 ^ k) (ds % 2 ^ k) 0 = 0 then 1
        else subsetSignSum k (m + 1) (ds / 2 ^ k) (ds % 2 ^ k) 0,
       fun i : Fin m => subsetSignSum k (m + 1) (ds / 2 ^ k) (ds % 2 ^ k) i.succ)) := by
  unfold Z.dirInt
  rw [filter_range_mul_mod _ (2 ^ k) (2 ^ k) (by positivity) le_rfl]
  rw [List.filter_eq_self.2 (by intro a _; simp [Nat.mod_lt _ (by positivity : 0 < 2 ^ k)])]
theorem stepCands_slots (hn : n ≤ N) (hm : m ≤ N) (K : ℕ)
    (hK : seedCard (m + 1) 4 ^ k * 2 ^ k * (N + 1) ≤ K) (j : ℕ) :
    Z.stepCands k (n := n) (Z.stAt k B j) =
      ((List.range K).filter (realB k N n m (j + 1))).map
        (fun c => (coefv k B N (j + 1) c, candZ k B N (j + 1) c N)) := by
  set A := seedCard (m + 1) 4 ^ k * 2 ^ k with hA
  unfold Z.stepCands
  have hco : ∀ M : ℕ, ((List.range M : List ℕ) : List ℤ) =
      List.map (fun a : ℕ => (a : ℤ)) (List.range M) := by
    intro M; simp; induction (List.range M) <;> simp_all
  simp only [hco, List.map_map]
  rw [dirInt_slots, List.flatMap_map]
  rw [filter_range_mul_mod A (N + 1) (n + 1) (by omega) (by omega)]
  have e1 : (List.range (A * (N + 1))).filter (fun c => decide (c % (N + 1) < n + 1)) =
      (List.range K).filter (realB k N n m (j + 1)) := by
    rw [← filter_range_extend (A * (N + 1)) K hK]
    · apply List.filter_congr
      intro c hc
      simp only [List.mem_range] at hc
      have : c / (N + 1) < A := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hc
      simp only [realB, Nat.add_one_ne_zero, if_false, Nat.lt_succ_iff, decide_eq_decide]
      constructor
      · intro h; exact ⟨this, by omega⟩
      · intro h; omega
    · intro c hc
      simp only [realB, Nat.add_one_ne_zero, if_false, decide_eq_true_eq] at hc
      have := hc.1
      rw [Nat.div_lt_iff_lt_mul (by omega)] at this
      exact this
  rw [e1]
  apply List.map_congr_left
  intro c hc
  simp only [List.mem_filter, List.mem_range, realB, Nat.add_one_ne_zero, if_false,
    decide_eq_true_eq] at hc
  have hNm : ¬ N < m := by omega
  simp only [Function.comp_apply, Prod.mk.injEq]
  constructor
  · funext i
    simp only [coefv, candZ_succ, stv, i.isLt, dif_pos, dv, btv, faZ, Nat.one_ne_zero, if_false,
      if_true, Nat.lt_succ_iff.2 (Nat.le_of_lt i.isLt), show i.val + 1 < m + 1 by omega]
    simp only [Fin.succ_mk, Nat.zero_lt_succ, dif_pos]
    have hs : ∀ h, (⟨i.val + 1, h⟩ : Fin (m + 1)) = i.succ := fun _ => rfl
    simp only [hs]
    rw [show (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 from rfl]
    push_cast
    split_ifs <;> ring
  · simp only [candZ_succ, stv, hNm, dif_neg, not_false_eq_true, if_true, dv, btv, faZ,
      Nat.one_ne_zero, if_false, Nat.zero_lt_succ, dif_pos]
    rw [show (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 from rfl]
    split_ifs <;> ring
end lists
end Round
end UC
end CommutativeRankNC.Approximation
end
end
section
noncomputable section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Matrix
theorem sum_range_fin {M : Type} [AddCommMonoid M] (m N : ℕ) (hm : m ≤ N) (f : ℕ → M)
    (hf : ∀ i, m ≤ i → i < N → f i = 0) :
    ∑ i ∈ Finset.range N, f i = ∑ i : Fin m, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f i) m]
  symm
  apply Finset.sum_subset
  · intro i; simp only [Finset.mem_range]; omega
  · intro i hi hni
    simp only [Finset.mem_range] at hi hni
    exact hf i (by omega) hi
section mat
variable (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n) (N : ℕ)
theorem zmZ_eq (hm : m ≤ N) (r c u v : ℕ) :
    zmZ k B N r c u v =
      if h : u < n ∧ v < n then Z.zmat B (coefv k B N r c) ⟨u, h.1⟩ ⟨v, h.2⟩ else 0 := by
  unfold zmZ
  rw [sum_range_fin m N hm]
  · split_ifs with h
    · simp only [Z.zmat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coefv, bintZ]
      apply Finset.sum_congr rfl
      intro i _
      rw [dif_pos ⟨i.isLt, h.1, h.2⟩]
    · apply Finset.sum_eq_zero
      intro i _
      simp only [bintZ]
      rw [dif_neg (by tauto), mul_zero]
  · intro i hi _
    simp only [bintZ]
    rw [dif_neg (by omega), mul_zero]
theorem grM_eq (hn : n ≤ N) (hm : m ≤ N) (r c : ℕ) :
    grM k B N r c = padZ N (Z.gram B (coefv k B N r c)) := by
  ext u w
  simp only [grM, grZ, padZ, Z.gram]
  rw [sum_range_fin n N hn]
  · split_ifs with h
    · rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro v _
      rw [zmZ_eq k B N hm, zmZ_eq k B N hm, dif_pos ⟨v.isLt, h.1⟩, dif_pos ⟨v.isLt, h.2⟩]
      rfl
    · apply Finset.sum_eq_zero
      intro v _
      rw [zmZ_eq k B N hm, zmZ_eq k B N hm]
      by_cases h1 : u.val < n
      · have h2 : ¬ w.val < n := by tauto
        rw [dif_neg (by tauto : ¬ (v.val < n ∧ w.val < n)), mul_zero]
      · rw [dif_neg (by tauto : ¬ (v.val < n ∧ u.val < n)), zero_mul]
  · intro v hv _
    rw [zmZ_eq k B N hm, dif_neg (by omega), zero_mul]
theorem K_ge0 (hm : m ≤ N) : seedCard m 4 ≤ numK k N :=
  le_trans (seedCard_mono m N hm) (le_max_left _ _)
theorem K_ge1 (hm : m ≤ N) : seedCard (m + 1) 4 ^ k * 2 ^ k * (N + 1) ≤ numK k N := by
  refine le_trans ?_ (le_max_right _ _)
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_left (seedCard_mono _ _ (by omega)) _
theorem mem_candsAt (hn : n ≤ N) (hm : m ≤ N) (r c : ℕ) (hc : c < numK k N)
    (hr : realB k N n m r c = true) :
    ∃ s, (coefv k B N r c, s) ∈ Z.candsAt k B r := by
  cases r with
  | zero =>
    refine ⟨1, ?_⟩
    simp only [Z.candsAt]
    rw [initCands_slots k B N hm (numK k N) (K_ge0 k N hm)]
    simp only [List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq, and_true]
    exact ⟨coefv k B N 0 c, ⟨c, ⟨hc, hr⟩, rfl⟩, rfl⟩
  | succ j =>
    refine ⟨candZ k B N (j + 1) c N, ?_⟩
    simp only [Z.candsAt]
    rw [stepCands_slots k B N hn hm (numK k N) (K_ge1 k N hm) j]
    simp only [List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨c, ⟨hc, hr⟩, rfl⟩
theorem int_emod_ne_zero_iff (x : ℤ) (W : ℕ) (h : |x| < 2 ^ W) :
    x % 2 ^ W ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h1 h2; rw [h2] at h1; simp at h1
  · intro hx h0
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h0
    rcases lt_trichotomy q 0 with hq0 | hq0 | hq0
    · have : (2 : ℤ) ^ W ≤ |x| := by
        rw [hq, abs_mul, abs_of_pos (by positivity)]
        have : 1 ≤ |q| := by rw [abs_of_neg hq0]; omega
        nlinarith [pow_pos (two_pos (α := ℤ)) W]
      linarith
    · rw [hq0, mul_zero] at hq; exact hx hq
    · have : (2 : ℤ) ^ W ≤ |x| := by
        rw [hq, abs_mul, abs_of_pos (by positivity)]
        have : 1 ≤ |q| := by rw [abs_of_pos hq0]; omega
        nlinarith [pow_pos (two_pos (α := ℤ)) W]
      linarith
theorem nz_iff (hk : 0 < k) (hn : n ≤ N) (hm : m ≤ N) (hN : N = (encodeInput B).length)
    (r : ℕ) (hrT : r ≤ roundSchedule k N) (c : ℕ) (hc : c < numK k N)
    (hr : realB k N n m r c = true) (d : ℕ) :
    (grM k B N r c).charpolyRev.coeff d % 2 ^ Z.Wfun k N ≠ 0 ↔
      d ≤ Z.zrank B (coefv k B N r c) := by
  rw [grM_eq k B N hn hm, charpolyRev_padZ N hn]
  obtain ⟨s, hs⟩ := mem_candsAt k B N hn hm r c hc hr
  have hb := (Z.bounds_proof k hk B).1 r (by rw [← hN]; exact hrT) _ hs d
  rw [← hN] at hb
  rw [int_emod_ne_zero_iff _ _ hb]
  exact Z.rank_iff_charpolyRev_proof _ d
theorem seedCard_pos (s : ℕ) : 0 < seedCard s 4 := by
  unfold seedCard fieldCard; positivity
def selCond (n m : ℕ) (r c : ℕ) : Prop :=
  realB k N n m r c = true ∧
    (∀ c' < c, realB k N n m r c' = true →
      Z.zrank B (coefv k B N r c') < Z.zrank B (coefv k B N r c)) ∧
    (∀ c', c < c' → c' < numK k N → realB k N n m r c' = true →
      Z.zrank B (coefv k B N r c') ≤ Z.zrank B (coefv k B N r c))
theorem round_sel (hn : n ≤ N) (hm : m ≤ N) (r : ℕ) :
    ∃ cs < numK k N, realB k N n m r cs = true ∧
      (∀ c < numK k N, (selCond k B N n m r c ↔ c = cs)) ∧
      ∀ i ≤ N, candZ k B N r cs i = stv k B N r i := by
  have hK0 : 0 < numK k N := lt_of_lt_of_le (seedCard_pos m) (K_ge0 k N hm)
  cases r with
  | zero =>
    obtain ⟨cs, hcs, hp, hfm, hiff⟩ := sel_spec (Z.zrank B) 0 (coefv k B N 0)
      (fun c => Z.zrank B (coefv k B N 0 c)) (numK k N) (realB k N n m 0)
      ⟨0, hK0, by simp [realB, seedCard_pos]⟩ (fun _ _ _ => rfl)
    refine ⟨cs, hcs, hp, fun c hc => hiff c hc, ?_⟩
    have hst : Z.stAt k B 0 = (coefv k B N 0 cs, 1) := by
      simp only [Z.stAt, Z.initSt]
      rw [initCands_slots k B N hm (numK k N) (K_ge0 k N hm), hfm]
    intro i hi
    simp only [stv, hst]
    split_ifs with h1 h2
    · rfl
    · subst h2; simp [candZ_zero, faZ, h1]
    · simp [candZ_zero, faZ, h1, h2]
  | succ j =>
    obtain ⟨cs, hcs, hp, hfm, hiff⟩ := sel_spec (fun c : Z.St m => Z.zrank B c.1) (Z.stAt k B j)
      (fun c => (coefv k B N (j + 1) c, candZ k B N (j + 1) c N))
      (fun c => Z.zrank B (coefv k B N (j + 1) c)) (numK k N) (realB k N n m (j + 1))
      ⟨0, hK0, by simp [realB, seedCard_pos]⟩ (fun _ _ _ => rfl)
    refine ⟨cs, hcs, hp, fun c hc => hiff c hc, ?_⟩
    have hst : Z.stAt k B (j + 1) = (coefv k B N (j + 1) cs, candZ k B N (j + 1) cs N) := by
      simp only [Z.stAt, Z.stepSt]
      rw [stepCands_slots k B N hn hm (numK k N) (K_ge1 k N hm) j, hfm]
    intro i hi
    simp only [stv, hst]
    split_ifs with h1 h2
    · rfl
    · subst h2; rfl
    · rw [candZ_succ]
      simp [stv, faZ, h1, h2]
end mat
end Round
end UC
end CommutativeRankNC.Approximation
end
end
section
noncomputable section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS
section evals
variable (N : ℕ) (σ : List ℕ)
@[simp] theorem eval_minE (a b : E) : (minE a b).eval N σ = min (a.eval N σ) (b.eval N σ) := by
  simp only [minE, E.eval]; split_ifs with h <;> omega
@[simp] theorem eval_isEq (a b : E) :
    (isEq a b).eval N σ = if a.eval N σ = b.eval N σ then 1 else 0 := by
  simp only [isEq, CE.eval_eqE, E.eval]
@[simp] theorem eval_isLt (a b : E) :
    (isLt a b).eval N σ = if a.eval N σ < b.eval N σ then 1 else 0 := by
  simp only [isLt, E.eval]
@[simp] theorem eval_andE (a b : E) :
    (andE a b).eval N σ = if 0 < a.eval N σ ∧ 0 < b.eval N σ then 1 else 0 := by
  simp only [andE, E.eval, eval_isLt]
  by_cases h1 : 0 < a.eval N σ <;> by_cases h2 : 0 < b.eval N σ <;> simp [h1, h2]
theorem wE_eval_proof (k N : ℕ) (σ : List ℕ) : (wE k).eval N σ = Z.Wfun k N := by
  simp only [wE, E.eval, Z.Wfun]; ring
@[simp] theorem eval_wE (k : ℕ) : (wE k).eval N σ = Z.Wfun k N := wE_eval_proof k N σ
@[simp] theorem eval_lE (k : ℕ) : (lE k).eval N σ = Nat.clog 2 (Z.Wfun k N) := by
  simp [lE]
@[simp] theorem eval_hNE : hNE.eval N σ = Nat.clog 2 (N + 1) := by
  simp [hNE, E.eval]
@[simp] theorem eval_seedPE (s : E) (j e : ℕ) :
    (seedPE s j e).eval N σ = seedCard (s.eval N σ) 4 ^ j * 2 ^ e := by
  simp only [seedPE, E.eval, CE.eval_rE]
  rw [CN.seedCard_pow, ← pow_add]; congr 1; ring
@[simp] theorem eval_kE (k : ℕ) : (kE k).eval N σ = numK k N := by
  simp [kE, numK, E.eval]
@[simp] theorem eval_hKE (k : ℕ) : (hKE k).eval N σ = Nat.clog 2 (numK k N) := by
  simp [hKE]
end evals
def bitOf (z : ℤ) (W b : ℕ) : ℕ := (z % 2 ^ W).toNat / 2 ^ b % 2
theorem bitOf_le (z : ℤ) (W b : ℕ) : bitOf z W b ≤ 1 := by
  unfold bitOf; omega
@[simp] theorem bitOf_zero (W b : ℕ) : bitOf 0 W b = 0 := by simp [bitOf]
theorem bitOf_one (W b : ℕ) (hW : 0 < W) : bitOf 1 W b = if b = 0 then 1 else 0 := by
  unfold bitOf
  have : (1 : ℤ) % 2 ^ W = 1 := Int.emod_eq_of_lt (by norm_num) (by
    have : (2 : ℤ) ≤ 2 ^ W := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW
    omega)
  rw [this]
  split_ifs with h
  · subst h; simp
  · simp only [Int.toNat_one]
    rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow h)]
section W
variable (k N : ℕ)
theorem W_ge (hk : 0 < k) : 2 ^ (8 * k + 8) * (N + 2) ^ 2 ≤ Z.Wfun k N := le_rfl
theorem pow_clog_ge : Z.Wfun k N ≤ 2 ^ Nat.clog 2 (Z.Wfun k N) := Nat.le_pow_clog (by norm_num) _
theorem clog_le_W : Nat.clog 2 (Z.Wfun k N) ≤ Z.Wfun k N := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  exact (Nat.lt_two_pow_self).le
theorem W_pos : 0 < Z.Wfun k N := by unfold Z.Wfun; positivity
theorem big_le_W (a : ℕ) (ha : a ≤ (2 * k + 2) * (N + 1)) : a < Z.Wfun k N := by
  unfold Z.Wfun
  have h1 : 2 * k + 2 < 2 ^ (8 * k + 8) := by
    have := Nat.lt_two_pow_self (n := 8 * k + 8)
    omega
  have h2 : N + 1 < (N + 2) ^ 2 := by nlinarith
  calc a ≤ (2 * k + 2) * (N + 1) := ha
    _ < 2 ^ (8 * k + 8) * (N + 2) ^ 2 := by
      apply Nat.mul_lt_mul'' h1 h2
theorem twos_eval (σ : List ℕ) (u kk : E) (b : E) (z : ℤ)
    (hz : (u.eval N σ : ℤ) - kk.eval N σ = z)
    (hb : b.eval N σ < Z.Wfun k N)
    (h1 : u.eval N σ ≤ kk.eval N σ + (2 * k + 2) * (N + 1))
    (h2 : kk.eval N σ ≤ u.eval N σ + (2 * k + 2) * (N + 1)) :
    (CE.twosBitE u kk (lE k) b).eval N σ = bitOf z (Z.Wfun k N) (b.eval N σ) := by
  have hL : (2 * k + 2) * (N + 1) < 2 ^ (lE k).eval N σ := by
    rw [eval_lE]; exact lt_of_lt_of_le (big_le_W k N _ le_rfl) (pow_clog_ge k N)
  rw [CE.eval_twosBitE N σ u kk (lE k) b (Z.Wfun k N) hb (by rw [eval_lE]; exact clog_le_W k N)
    (by omega) (by omega), hz]
  rfl
end W
section fa
variable (k N : ℕ)
theorem sss_abs (s t u : ℕ) (i : Fin s) : |subsetSignSum k s t u i| ≤ k := by
  unfold subsetSignSum
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc _ ≤ ∑ j ∈ Finset.range k, (1 : ℤ) := by
        apply Finset.sum_le_sum; intro j _; split_ifs <;> simp
    _ = k := by simp
theorem btv_abs (m c j : ℕ) : |btv k N m c j| ≤ k := by
  unfold btv
  split_ifs
  · exact sss_abs k _ _ _ _
  · simp
theorem twos_eval' (σ : List ℕ) (u kk : E) (b : E)
    (hb : b.eval N σ < Z.Wfun k N)
    (h1 : u.eval N σ ≤ kk.eval N σ + (2 * k + 2) * (N + 1))
    (h2 : kk.eval N σ ≤ u.eval N σ + (2 * k + 2) * (N + 1)) :
    (CE.twosBitE u kk (lE k) b).eval N σ =
      bitOf ((u.eval N σ : ℤ) - kk.eval N σ) (Z.Wfun k N) (b.eval N σ) :=
  twos_eval k N σ u kk b _ rfl hb h1 h2
theorem bit_ite (x : ℕ) (h : x ≤ 1) : (if 0 < x then 1 else 0) = x := by
  split_ifs <;> omega
theorem sssOff_eval (σ : List ℕ) (s tuple subset i : E) (S T U I : ℕ) (hs : s.eval N σ = S)
    (ht : tuple.eval N σ = T) (hu : subset.eval N σ = U) (hI : i.eval N σ = I) (hi : I < S) :
    (((CE.subsetSignSumOffE k s tuple subset i).eval N σ : ℕ) : ℤ) =
      subsetSignSum k S T U ⟨I, hi⟩ + k := by
  subst hs ht hu hI
  exact CE.eval_subsetSignSumOffE N σ k s tuple subset i hi
theorem sssOff_le (σ : List ℕ) (s tuple subset i : E) (hi : i.eval N σ < s.eval N σ) :
    (CE.subsetSignSumOffE k s tuple subset i).eval N σ ≤ 2 * k := by
  have h := CE.eval_subsetSignSumOffE N σ k s tuple subset i hi
  have := sss_abs k (s.eval N σ) (tuple.eval N σ) (subset.eval N σ) ⟨i.eval N σ, hi⟩
  rw [abs_le] at this
  omega
theorem faBitE_eval (σ : List ℕ) (jj c i tm p b m' : E)
    (hjj : jj.eval N σ < 2) (hb : b.eval N σ < Z.Wfun k N) (hm : m'.eval N σ ≤ N) :
    (faBitE k jj c i tm p b m').eval N σ =
      if p.eval N σ = 0 then
        bitOf (faZ k N (m'.eval N σ) (jj.eval N σ) (c.eval N σ) (i.eval N σ) (tm.eval N σ))
          (Z.Wfun k N) (b.eval N σ)
      else 0 := by
  unfold faBitE
  simp only [eval_andE, eval_isEq, eval_isLt, eval_minE, CE.eval_eqE, E.eval]
  have hmin : min (m'.eval N σ) N = m'.eval N σ := by omega
  simp only [hmin]
  by_cases hp : p.eval N σ = 0
  swap
  · simp [hp]
  have hmlt : m'.eval N σ < N + 1 := by omega
  simp only [hp, hmlt, if_true, Nat.lt_irrefl, Nat.zero_lt_one, true_and]
  set M := m'.eval N σ with hM
  set C := c.eval N σ with hC
  set I := i.eval N σ with hI
  set W := Z.Wfun k N with hW
  have hmmE : (minE m' E.N).eval N σ = M := by rw [eval_minE]; exact hmin
  have hBig : 1 ≤ (2 * k + 2) * (N + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hS : ∀ hIM : I < M, (CE.twosBitE (E.c 1) ((E.c 2).mul (CE.signSeedE (minE m' E.N) (E.c 4) c i))
      (lE k) b).eval N σ = bitOf (if signSeed M 4 C ⟨I, hIM⟩ then -1 else 1) W (b.eval N σ) := by
    intro hIM
    have hs := CE.eval_signSeedE N σ (minE m' E.N) (E.c 4) c i
    rw [hmmE] at hs
    have hs1 : (CE.signSeedE (minE m' E.N) (E.c 4) c i).eval N σ ≤ 1 := by
      rw [hs]; split_ifs <;> omega
    rw [twos_eval' k N σ _ _ b hb (by simp only [E.eval]; omega) (by simp only [E.eval]; nlinarith)]
    congr 1
    simp only [E.eval, hs]
    show _ = if traceBit M (seedEvaluation M 4 C I) then -1 else 1
    split_ifs with h <;> simp [h]
  have hD : (CE.twosBitE (CE.eqE (CE.subsetSignSumOffE k ((minE m' E.N).add (E.c 1))
        ((c.div (E.N.add (E.c 1))).div (E.c (2 ^ k))) ((c.div (E.N.add (E.c 1))).mod (E.c (2 ^ k)))
        (E.c 0)) (E.c k) (E.c (k + 1)) (CE.subsetSignSumOffE k ((minE m' E.N).add (E.c 1))
        ((c.div (E.N.add (E.c 1))).div (E.c (2 ^ k))) ((c.div (E.N.add (E.c 1))).mod (E.c (2 ^ k)))
        (E.c 0))) (E.c k) (lE k) b).eval N σ = bitOf (dv k N M C) W (b.eval N σ) := by
    have ho := sssOff_eval k N σ ((minE m' E.N).add (E.c 1))
      ((c.div (E.N.add (E.c 1))).div (E.c (2 ^ k))) ((c.div (E.N.add (E.c 1))).mod (E.c (2 ^ k)))
      (E.c 0) (M + 1) (C / (N + 1) / 2 ^ k) (C / (N + 1) % 2 ^ k) 0
      (by simp only [E.eval, hmmE]) (by simp only [E.eval] <;> rfl) (by simp only [E.eval] <;> rfl) rfl (by omega)
    have hb0 := sss_abs k (M + 1) (C / (N + 1) / 2 ^ k) (C / (N + 1) % 2 ^ k) ⟨0, by omega⟩
    rw [abs_le] at hb0
    generalize (CE.subsetSignSumOffE k ((minE m' E.N).add (E.c 1))
        ((c.div (E.N.add (E.c 1))).div (E.c (2 ^ k))) ((c.div (E.N.add (E.c 1))).mod (E.c (2 ^ k)))
        (E.c 0)) = O at ho ⊢
    have hO : O.eval N σ ≤ 2 * k := by
      have : ((O.eval N σ : ℕ) : ℤ) ≤ 2 * k := by rw [ho]; linarith [hb0.2]
      exact_mod_cast this
    have hBig2 : 2 * k + 2 ≤ (2 * k + 2) * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [twos_eval' k N σ _ _ b hb (by
        simp only [CE.eval_eqE, E.eval]
        by_cases hOk : O.eval N σ = k <;> simp only [hOk, if_true, if_false] <;> omega)
      (by
        simp only [CE.eval_eqE, E.eval]
        by_cases hOk : O.eval N σ = k <;> simp only [hOk, if_true, if_false] <;> omega)]
    congr 1
    simp only [CE.eval_eqE, E.eval, dv, btv, show 0 < M + 1 by omega, dif_pos]
    generalize subsetSignSum k (M + 1) (C / (N + 1) / 2 ^ k) (C / (N + 1) % 2 ^ k) ⟨0, _⟩ = S at ho ⊢
    by_cases hOk : O.eval N σ = k <;> by_cases hS0 : S = 0 <;>
      simp only [hOk, hS0, if_true, if_false] <;> push_cast <;> omega
  have hBb : ∀ hIM : I < M, (CE.twosBitE ((c.mod (E.N.add (E.c 1))).mul
        (CE.subsetSignSumOffE k ((minE m' E.N).add (E.c 1))
          ((c.div (E.N.add (E.c 1))).div (E.c (2 ^ k)))
          ((c.div (E.N.add (E.c 1))).mod (E.c (2 ^ k))) (i.add (E.c 1))))
        ((c.mod (E.N.add (E.c 1))).mul (E.c k)) (lE k) b).eval N σ =
      bitOf (((C % (N + 1) : ℕ) : ℤ) * btv k N M C (I + 1)) W (b.eval N σ) := by
    intro hIM
    have ho := sssOff_eval k N σ ((minE m' E.N).add (E.c 1))
      ((c.div (E.N.add (E.c 1))).div (E.c (2 ^ k))) ((c.div (E.N.add (E.c 1))).mod (E.c (2 ^ k)))
      (i.add (E.c 1)) (M + 1) (C / (N + 1) / 2 ^ k) (C / (N + 1) % 2 ^ k) (I + 1)
      (by simp only [E.eval, hmmE]) (by simp only [E.eval] <;> rfl) (by simp only [E.eval] <;> rfl)
      (by simp only [E.eval] <;> rfl) (by omega)
    have hb0 := sss_abs k (M + 1) (C / (N + 1) / 2 ^ k) (C / (N + 1) % 2 ^ k) ⟨I + 1, by omega⟩
    rw [abs_le] at hb0
    have hl : C % (N + 1) ≤ N := Nat.lt_succ_iff.1 (Nat.mod_lt _ (by omega))
    generalize (CE.subsetSignSumOffE k ((minE m' E.N).add (E.c 1))
        ((c.div (E.N.add (E.c 1))).div (E.c (2 ^ k)))
        ((c.div (E.N.add (E.c 1))).mod (E.c (2 ^ k))) (i.add (E.c 1))) = O at ho ⊢
    have hO : O.eval N σ ≤ 2 * k := by omega
    have a1 := Nat.mul_le_mul_left (C % (N + 1)) hO
    have a2 := Nat.mul_le_mul_right k hl
    have a3 : N * k ≤ (2 * k + 2) * (N + 1) := by nlinarith
    have a4 := Nat.zero_le (C % (N + 1) * O.eval N σ)
    rw [twos_eval' k N σ _ _ b hb (by simp only [E.eval]; rw [← hC]; linarith)
      (by simp only [E.eval]; rw [← hC]; linarith)]
    have hv : ((((c.mod (E.N.add (E.c 1))).mul O).eval N σ : ℕ) : ℤ) -
        (((c.mod (E.N.add (E.c 1))).mul (E.c k)).eval N σ : ℕ) =
        ((C % (N + 1) : ℕ) : ℤ) * btv k N M C (I + 1) := by
      simp only [E.eval]; rw [← hC]; push_cast; rw [ho, btv, dif_pos (by omega)]; ring
    rw [hv]
  have hfin : ∀ X : ℕ,
      X = bitOf (faZ k N M (jj.eval N σ) C I (tm.eval N σ)) W (b.eval N σ) →
      (if 0 < (if 0 < X then 1 else 0) then 1 else 0) =
        bitOf (faZ k N M (jj.eval N σ) C I (tm.eval N σ)) W (b.eval N σ) := by
    intro X hX; rw [hX, bit_ite _ (bitOf_le _ _ _), bit_ite _ (bitOf_le _ _ _)]
  apply hfin
  try simp only [← hM, ← hC, ← hI]
  have hW0 : 0 < W := W_pos k N
  rcases (by omega : jj.eval N σ = 0 ∨ jj.eval N σ = 1) with h0 | h1
  · simp only [h0, Nat.zero_lt_one, if_true, faZ]
    by_cases ht : tm.eval N σ = 2
    · simp only [ht, if_true]
      by_cases hIM : I < M
      · rw [if_pos hIM, hS hIM, dif_pos hIM]
      · rw [if_neg hIM, dif_neg hIM]
        by_cases hIN : I = N
        · simp only [hIN, if_true, Nat.zero_lt_one, true_and, bitOf_one _ _ hW0]
          by_cases hb0 : b.eval N σ = 0 <;> simp [hb0]
        · simp [hIN]
    · simp [ht]
  · simp only [h1, Nat.lt_irrefl, if_false, faZ, one_ne_zero]
    by_cases ht0 : tm.eval N σ = 0
    · simp only [ht0, if_true]; exact hD
    · by_cases ht1 : tm.eval N σ = 1
      · simp only [ht1, if_true, one_ne_zero, if_false]
        by_cases hIM : I < M
        · rw [if_pos hIM, hBb hIM, if_pos hIM]
        · rw [if_neg hIM, if_neg hIM, bitOf_zero]
      · simp [ht0, ht1]
theorem realE_eval (σ : List ℕ) (jj c m' n' : E) (hjj : jj.eval N σ < 2)
    (hm : m'.eval N σ ≤ N) (hn : n'.eval N σ ≤ N) :
    (realE k jj c m' n').eval N σ =
      if realB k N (n'.eval N σ) (m'.eval N σ) (jj.eval N σ) (c.eval N σ) then 1 else 0 := by
  unfold realE
  simp only [eval_andE, eval_isEq, eval_isLt, eval_minE, eval_seedPE, E.eval]
  have hmin : min (m'.eval N σ) N = m'.eval N σ := by omega
  have hmin' : min (n'.eval N σ) N = n'.eval N σ := by omega
  simp only [hmin, hmin', realB, pow_one, pow_zero, mul_one]
  rcases (by omega : jj.eval N σ = 0 ∨ jj.eval N σ = 1) with h0 | h1
  · simp only [h0, Nat.zero_lt_one, if_true]
    by_cases h : c.eval N σ < seedCard (m'.eval N σ) 4 <;> simp [h]
  · simp only [h1, Nat.lt_irrefl, if_false, one_ne_zero]
    by_cases h : c.eval N σ / (N + 1) < seedCard (m'.eval N σ + 1) 4 ^ k * 2 ^ k <;>
    by_cases h' : c.eval N σ % (N + 1) < n'.eval N σ + 1 <;> simp [h, h', Nat.lt_succ_iff] <;> omega
end fa
end Round
end UC
end CommutativeRankNC.Approximation
end
end
section
namespace CommutativeRankNC.Approximation.UC.Round
open Blk CS
theorem wE_eval (k N : ℕ) (σ : List ℕ) : (wE k).eval N σ = Z.Wfun k N  :=
  @CommutativeRankNC.Approximation.UC.Round.wE_eval_proof k N σ
end CommutativeRankNC.Approximation.UC.Round
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Round
open Blk CS Berk
theorem roundR_eq_proof (k : ℕ) (BI : E → E → E → E → E → BRef) (MO NO : E → BRef) :
    rank (roundRoot k BI MO NO) = roundR := by
  simp [roundRoot, tabBlk, rndBlk, faLeaf, rlLeaf, fbLeaf, candLeaf, zmLeaf, grLeaf, bkBlk, nz2Leaf,
    cmpLeaf, selLeaf, stLeaf, finLeaf, tree, treeDims, csSum, csSumDims, csDims, berk, powBlk, loop2,
    loop3, loop4, prdLeaf, mxLeaf, wvLeaf, ttLeaf, ng1Leaf, ng2Leaf, ppLeaf, pmLeaf, polyBlk, binLeaf,
    csBin, csBinDims, rank, rankL, roundR]
theorem clog_succ_eq (y : ℕ) (hy : 1 ≤ y) : Nat.clog 2 (y + 1) = Nat.log 2 y + 1 := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    exact Nat.lt_pow_succ_log_self (by norm_num) y
  · have h1 : 2 ^ Nat.log 2 y ≤ y := Nat.pow_log_le_self 2 (by omega)
    have h2 : y + 1 ≤ 2 ^ Nat.clog 2 (y + 1) := Nat.le_pow_clog (by norm_num) _
    have : 2 ^ Nat.log 2 y < 2 ^ Nat.clog 2 (y + 1) := by omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
    omega
@[simp] theorem eval_tE (k N : ℕ) (σ : List ℕ) : (tE k).eval N σ = roundSchedule k N := by
  simp only [tE, log2E, E.eval, CE.eval_clogE, roundSchedule]
  rw [clog_succ_eq _ (by omega), Nat.add_sub_cancel, Nat.log2_eq_log_two]
section blocks
variable (k : ℕ) (BI : E → E → E → E → E → BRef) (MO NO : E → BRef)
def rndBody : Block := .seq [
    .loop (.add .N (.c 1)) (.loop (.c 4) (fbLeaf k)),
    .loop (kE k) (.loop (.add .N (.c 1)) (candLeaf k)),
    .loop (kE k) (.loop .N (.loop .N (zmLeaf k BI))),
    .loop (kE k) (.loop .N (.loop .N (grLeaf k))),
    .loop (kE k) (bkBlk k),
    .loop (kE k) (.loop (.add .N (.c 1)) (nz2Leaf k)),
    .loop (kE k) (.loop (kE k) (.loop (.c 2) cmpLeaf)),
    .loop (kE k) (selLeaf k),
    .loop (.add .N (.c 1)) (stLeaf k)]
theorem rndBlk_eq : rndBlk k BI = .loop (.add (tE k) (.c 1)) (rndBody k BI) := rfl
def faS : E → BBody := fun j =>
  .ite (.c 0) (faBitE k (.v 2) (.v 3) (.v 4) (.v 5) (.v 6) (.v 7) j) (cpy (MO j)) (.const false)
def rlS : E → BBody := fun z =>
  .ite (.c 0)
    (andE (isLt (E.div z (.pow2 hNE)) (.add .N (.c 1))) (andE (isLt (E.mod z (.pow2 hNE)) (.add .N (.c 1)))
      (isEq (.add (realE k (.v 2) (.v 3) (E.div z (.pow2 hNE)) (E.mod z (.pow2 hNE))) (.v 4)) (.c 1))))
    (.and (MO (E.div z (.pow2 hNE))) (NO (E.mod z (.pow2 hNE)))) (.const false)
def cmpS : E → BBody := fun d =>
  .ite d (.add .N (.c 1))
    (.ite (.v 5) (.c 1) (.and (rNZ2 (.v 3) d (.c 1)) (rNZ2 (.v 4) d (.c 0)))
      (.or (rNZ2 (.v 4) d (.c 1)) (rNZ2 (.v 3) d (.c 0))))
    (.ite (.v 5) (.c 1) (.const false) (.const true))
def selSg : E → BBody := fun c' =>
  .ite c' (.v 3) (.or (rRL (E.lt (.v 1) (.c 1) (.c 0) (.c 1)) c' (.c 1)) (rCMP c' (.v 3) (.c 0)))
    (.ite c' (.add (.v 3) (.c 1)) (cpy (rRL (E.lt (.v 1) (.c 1) (.c 0) (.c 1)) (.v 3) (.c 0)))
      (.ite c' (kE k) (.or (rRL (E.lt (.v 1) (.c 1) (.c 0) (.c 1)) c' (.c 1)) (rCMP (.v 3) c' (.c 1)))
        (.const true)))
end blocks
section envs
variable {k : ℕ} {BI : E → E → E → E → E → BRef} {MO NO : E → BRef} {P : Prog} {N self : ℕ}
  (hP : P.decls[self]? = some ((roundRoot k BI MO NO).compile self))
include hP in
theorem envRoot : SubEnv P N self [] 16 0 [] (roundRoot k BI MO NO) := by
  have := rsubEnv_root P N self _ hP
  rwa [roundR_eq_proof] at this
include hP in
theorem envFA (jj c i tm p b : ℕ) (hjj : jj < 2) (hc : c < numK k N) (hi : i < N + 1) (htm : tm < 4)
    (hp : p < 2) (hb : b < Z.Wfun k N) :
    ∃ c3, LeafEnv P N self ((0, roundRoot k BI MO NO) :: c3) 16 8 [0, 0, jj, c, i, tm, p, b]
      (treeDims hNE) (treeBody 8 hNE (.c 0) (faS k MO)) := by
  have e := rsubEnv_leaf (rsubEnv_loop (rsubEnv_loop (rsubEnv_loop (rsubEnv_loop (rsubEnv_loop
    (rsubEnv_loop (rsubEnv_seq (rsubEnv_seq (envRoot (N := N) hP) 0 _ rfl) 0 _ rfl) jj (by simp [E.eval, hjj]))
    c (by simp [hc])) i (by simp [E.eval, hi])) tm (by simp [E.eval, htm])) p (by simp [E.eval, hp]))
    b (by simp [hb]))
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] at e
  exact ⟨_, e⟩
include hP in
theorem envRL (jj c pol : ℕ) (hjj : jj < 2) (hc : c < numK k N) (hpol : pol < 2) :
    ∃ c3, LeafEnv P N self ((0, roundRoot k BI MO NO) :: c3) 16 5 [0, 1, jj, c, pol]
      (treeDims (.mul (.c 2) hNE)) (treeBody 5 (.mul (.c 2) hNE) (.c 0) (rlS k MO NO)) := by
  have e := rsubEnv_leaf (rsubEnv_loop (rsubEnv_loop (rsubEnv_loop
    (rsubEnv_seq (rsubEnv_seq (envRoot (N := N) hP) 0 _ rfl) 1 _ rfl) jj (by simp [E.eval, hjj]))
    c (by simp [hc])) pol (by simp [E.eval, hpol]))
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] at e
  exact ⟨_, e⟩
include hP in
theorem envBody (r : ℕ) (hr : r < roundSchedule k N + 1) :
    SubEnv P N self [(0, roundRoot k BI MO NO), (1, rndBlk k BI)] 16 2 [1, r] (rndBody k BI) := by
  have e := rsubEnv_loop (rsubEnv_seq (envRoot (N := N) hP) 1 (rndBlk k BI) rfl) r
    (by simp [E.eval, hr])
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] at e
  exact e
abbrev rctx (k : ℕ) (BI : E → E → E → E → E → BRef) (MO NO : E → BRef) (c3 : List (ℕ × Block)) :
    List (ℕ × Block) :=
  (0, roundRoot k BI MO NO) :: (1, rndBlk k BI) :: (2, rndBody k BI) :: c3
include hP in
theorem envFB (r i tm : ℕ) (hr : r < roundSchedule k N + 1) (hi : i < N + 1) (htm : tm < 4) :
    ∃ c3, LeafEnv P N self (rctx k BI MO NO c3) 16 5 [1, r, 0, i, tm] (csDims (wE k)) (fbBody k) := by
  have e := rsubEnv_leaf (rsubEnv_loop (rsubEnv_loop (rsubEnv_seq (envBody hP r hr) 0 _ rfl) i
    (by simp [E.eval, hi])) tm (by simp [E.eval, htm]))
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] at e
  exact ⟨_, e⟩
include hP in
theorem envCAND (r c i : ℕ) (hr : r < roundSchedule k N + 1) (hc : c < numK k N) (hi : i < N + 1) :
    ∃ c3, LeafEnv P N self (rctx k BI MO NO c3) 16 5 [1, r, 1, c, i] (csSumDims (hCand k) (wE k))
      (csSumBody 5 (hCand k) (dotS (lE k) (fun _ => .c 1)
        (fun tm p b => rFA (.lt (.v 1) (.c 1) (.c 0) (.c 1)) (.v 3) (.v 4) tm p b)
        (fun tm q b => rFB (.v 4) tm q b))) := by
  have e := rsubEnv_leaf (rsubEnv_loop (rsubEnv_loop (rsubEnv_seq (envBody hP r hr) 1 _ rfl) c
    (by simp [hc])) i (by simp [E.eval, hi]))
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] at e
  exact ⟨_, e⟩
include hP in
theorem envZM (r c u v : ℕ) (hr : r < roundSchedule k N + 1) (hc : c < numK k N) (hu : u < N)
    (hv : v < N) :
    ∃ c3, LeafEnv P N self (rctx k BI MO NO c3) 16 6 [1, r, 2, c, u, v] (csSumDims (hZ k) (wE k))
      (csSumBody 6 (hZ k) (dotS (lE k) (fun i => isLt i .N)
        (fun i p b => rCAND k (.v 3) i p b)
        (fun i q b => BI i (.v 4) (.v 5) q b))) := by
  have e := rsubEnv_leaf (rsubEnv_loop (rsubEnv_loop (rsubEnv_loop
    (rsubEnv_seq (envBody hP r hr) 2 _ rfl) c (by simp [hc])) u (by simp [E.eval, hu]))
    v (by simp [E.eval, hv]))
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] at e
  exact ⟨_, e⟩
include hP in
theorem envGR (r c u w : ℕ) (hr : r < roundSchedule k N + 1) (hc : c < numK k N) (hu : u < N)
    (hw : w < N) :
    ∃ c3, LeafEnv P N self (rctx k BI MO NO c3) 16 6 [1, r, 3, c, u, w] (csSumDims (hZ k) (wE k))
      (csSumBody 6 (hZ k) (dotS (lE k) (fun v => isLt v .N)
        (fun v p b => rZM k (.v 3) v (.v 4) p b)
        (fun v q b => rZM k (.v 3) v (.v 5) q b))) := by
  have e := rsubEnv_leaf (rsubEnv_loop (rsubEnv_loop (rsubEnv_loop
    (rsubEnv_seq (envBody hP r hr) 3 _ rfl) c (by simp [hc])) u (by simp [E.eval, hu]))
    w (by simp [E.eval, hw]))
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] at e
  exact ⟨_, e⟩
include hP in
theorem envBK (r c : ℕ) (hr : r < roundSchedule k N + 1) (hc : c < numK k N) :
    SubEnv P N self [(0, roundRoot k BI MO NO), (1, rndBlk k BI), (2, rndBody k BI),
      (3, .loop (kE k) (bkBlk k))] 16 4 [1, r, 4, c] (bkBlk k) := by
  have e := rsubEnv_loop (rsubEnv_seq (envBody hP r hr) 4 _ rfl) c (by simp [hc])
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] at e
  exact e
include hP in
theorem envNZ2 (r c d : ℕ) (hr : r < roundSchedule k N + 1) (hc : c < numK k N) (hd : d < N + 1) :
    ∃ c3, LeafEnv P N self (rctx k BI MO NO c3) 16 5 [1, r, 5, c, d] [.c 2]
      (.ite (.v 5) (.c 1) (cpy (rNZ k (.v 3) (.v 4))) (.not (rNZ k (.v 3) (.v 4)))) := by
  have e := rsubEnv_leaf (rsubEnv_loop (rsubEnv_loop (rsubEnv_seq (envBody hP r hr) 5 _ rfl) c
    (by simp [hc])) d (by simp [E.eval, hd]))
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] at e
  exact ⟨_, e⟩
include hP in
theorem envCMP (r a b kd : ℕ) (hr : r < roundSchedule k N + 1) (ha : a < numK k N) (hb : b < numK k N)
    (hkd : kd < 2) :
    ∃ c3, LeafEnv P N self (rctx k BI MO NO c3) 16 6 [1, r, 6, a, b, kd]
      (treeDims hNE) (treeBody 6 hNE (.v 5) cmpS) := by
  have e := rsubEnv_leaf (rsubEnv_loop (rsubEnv_loop (rsubEnv_loop
    (rsubEnv_seq (envBody hP r hr) 6 _ rfl) a (by simp [ha])) b (by simp [hb]))
    kd (by simp [E.eval, hkd]))
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] at e
  exact ⟨_, e⟩
include hP in
theorem envSEL (r c : ℕ) (hr : r < roundSchedule k N + 1) (hc : c < numK k N) :
    ∃ c3, LeafEnv P N self (rctx k BI MO NO c3) 16 4 [1, r, 7, c]
      (treeDims (hKE k)) (treeBody 4 (hKE k) (.c 1) (selSg k)) := by
  have e := rsubEnv_leaf (rsubEnv_loop (rsubEnv_seq (envBody hP r hr) 7 _ rfl) c (by simp [hc]))
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] at e
  exact ⟨_, e⟩
include hP in
theorem envST (r i : ℕ) (hr : r < roundSchedule k N + 1) (hi : i < N + 1) :
    ∃ c3, LeafEnv P N self (rctx k BI MO NO c3) 16 4 [1, r, 8, i] (csSumDims (hKE k) (wE k))
      (csSumBody 4 (hKE k) (selS (fun c => isLt c (kE k)) (fun c => rSEL k c)
        (fun c p b => rCAND k c (.v 3) p b))) := by
  have e := rsubEnv_leaf (rsubEnv_loop (rsubEnv_seq (envBody hP r hr) 8 _ rfl) i
    (by simp [E.eval, hi]))
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] at e
  exact ⟨_, e⟩
include hP in
theorem envFIN (u v : ℕ) (hu : u < N) (hv : v < N) :
    ∃ c3, LeafEnv P N self ((0, roundRoot k BI MO NO) :: c3) 16 3 [2, u, v] (csSumDims (hZ k) (wE k))
      (csSumBody 3 (hZ k) (dotS (lE k) (fun i => isLt i .N)
        (fun i p b => rSTfin k (tE k) i p b)
        (fun i q b => BI i (.v 1) (.v 2) q b))) := by
  have e := rsubEnv_leaf (rsubEnv_loop (rsubEnv_loop (rsubEnv_seq (envRoot (N := N) hP) 2 _ rfl) u
    (by simp [E.eval, hu])) v (by simp [E.eval, hv]))
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] at e
  exact ⟨_, e⟩
end envs
end Round
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Round
open Blk CS
theorem roundR_eq (k : ℕ) (BI : E → E → E → E → E → BRef) (MO NO : E → BRef) :
    rank (roundRoot k BI MO NO) = roundR  :=
  @CommutativeRankNC.Approximation.UC.Round.roundR_eq_proof k BI MO NO
end CommutativeRankNC.Approximation.UC.Round
end


