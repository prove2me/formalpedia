-- Prove2me | Definitions.hex_f4.hex_8e.Def_ZLIPPadding_Padding_Red_C
-- name    : ZLIPPadding_Padding_Red_C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:59:17.385565+00:00
-- url     : https://prove2.me/theorems/f48e6ddf-96ef-5755-a8f8-b2f4f4fac8e1
-- title:
--   Dimension padding (Thm 7.1): controllers and their polynomial running time
-- statement:
--   The controllers of the vector, basis and sampler reductions of Theorem 7.1 as functions on bit strings (state machines that parse the request $(G,b,u)$, request the padding dimension $N$, call the finite randomizer on $\mathrm{pad}(G,N)$ with precision $8N$, query the oracle, project and screen answers, collect orthogonal axes and finish the basis, and sample a uniform signed basis vector), together with proofs that each controller is computable in polynomial time by a multi-tape Turing machine (Complexitylib's `ComputableInPolyTime`).
--
--   **Formalization Note** Supporting library module (definitions together with their proofs), one of five units whose union proves Theorem 7.1 (`ZLIPPadding.Padding.dimension_padding_reduction`) in the platform's bit-machine model.
-- source:
--   S. Jiang, On ZLIP: Combinatorial Structures and Reduction to sqrt(n)-ZSVP, Section 7 (dimension padding), Theorem 7.1 and its proof (Sections 7.1-7.6); this unit is part of the machine-checked proof of the platform theorem ZLIPPadding.Padding.dimension_padding_reduction.

import Definitions.hex_19.hex_bd.Def_ZLIPPadding_Padding_Red_A
import Definitions.hex_5c.hex_49.Def_ZLIPPadding_Padding_ReductionSpec
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_7b.hex_e3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Int_Binary
import Definitions.hex_be.hex_b7.Def_Complexitylib_0ebd467_Computability_PolyTime_Int_ExactDiv
import Definitions.hex_f5.hex_14.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Gcd
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_11.hex_ba.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Log
import Definitions.hex_13.hex_55.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Length
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_ea.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Int_BinaryDiv
section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ZLIPPadding.Padding.ZL
open ZLIPPadding.Padding
noncomputable section
open Classical
def encBlobs (l : List Bits) : Bits := l.flatMap frame
def decBlobs (w : Bits) : List Bits := Turing.MultiTapeTM.frames w
def gB (l : List Bits) (i : ℕ) : Bits := l.getD i []
def unaryB (k : ℕ) : Bits := List.replicate k true
def tagOf : Ev → Bits
  | .halt => [false, false, false]
  | .query => [false, false, true]
  | .callR => [false, true, false]
  | .callD => [false, true, true]
  | .coin => [true, false, false]
  | .unary => [true, false, true]
  | .bad => [true, true, true]
def emit (ev : Ev) (st : List Bits) (p : Bits) : Bits := tagOf ev ++ frame (encBlobs st) ++ p
def haltWith (p : Bits) : Bits := emit .halt [] p
def mkCtrl (stepF : List Bits → Bits → Bits) (x : Bits) : Bits :=
  stepF (decBlobs (Turing.MultiTapeTM.unframe x)) (Turing.MultiTapeTM.dropFrame x)
def parseReq (w : Bits) : Option (ℕ × ℕ × ℕ × List ℤ) :=
  match readNat w with
  | none => none
  | some (n, r1) =>
    match readNat r1 with
    | none => none
    | some (b, r2) =>
      match readNat r2 with
      | none => none
      | some (u, r3) =>
        match readInts r3 with
        | none => none
        | some z => if z.length = n * n then some (n, b, u, z) else none
def padL (n N : ℕ) (z : List ℤ) : List ℤ :=
  (List.range N).flatMap fun i => (List.range N).map fun j =>
    if i < n ∧ j < n then z.getD (n * i + j) 0 else if i = j then 1 else 0
def reqL (N m : ℕ) (Kl : List ℤ) : Bits := encNat N ++ encNat m ++ encNat 0 ++ encInts Kl
def decRandomL (N : ℕ) (w : Bits) : Option (List ℤ × List ℤ) :=
  match readInts w with
  | none => none
  | some z => if z.length = 2 * N * N then some (z.take (N * N), z.drop (N * N)) else none
def decVecL (N : ℕ) (w : Bits) : Option (List ℤ) :=
  match readInts w with
  | none => none
  | some z => if z.length = N then some z else none
def mulVecL (N : ℕ) (Ul q : List ℤ) : List ℤ :=
  (List.range N).map fun i => ((List.range N).map fun j => Ul.getD (N * i + j) 0 * q.getD j 0).sum
def projectL (n : ℕ) (c : List ℤ) : List ℤ := (List.range n).map fun i => c.getD i 0
def innerL (n : ℕ) (Gl a c : List ℤ) : ℤ :=
  ((List.range n).map fun i =>
    a.getD i 0 * ((List.range n).map fun j => Gl.getD (n * i + j) 0 * c.getD j 0).sum).sum
def qnormL (n : ℕ) (Gl a : List ℤ) : ℤ := innerL n Gl a a
def screenL (n : ℕ) (Gl a : List ℤ) : Option (List ℤ) :=
  if a.all (· = 0) then none else
    let g := (a.map Int.natAbs).foldl Nat.gcd 0
    let p := a.map fun x => x / (g : ℤ)
    if qnormL n Gl p = 1 then some p else none
def collectL (n : ℕ) (Gl : List ℤ) : List (Option (List ℤ)) → List (List ℤ)
  | [] => []
  | none :: xs => collectL n Gl xs
  | some a :: xs =>
      let ys := collectL n Gl xs
      if qnormL n Gl a = 1 ∧ ∀ c ∈ ys, innerL n Gl a c = 0 then a :: ys else ys
def finishL (n : ℕ) (Gl : List ℤ) (xs : List (Option (List ℤ))) : Option (List ℤ) :=
  let vs := collectL n Gl xs
  if vs.length = n then
    some ((List.range n).flatMap fun i => (List.range n).map fun j => (vs.getD j []).getD i 0)
  else none
def basisUnitL (n : ℕ) (Al : List ℤ) (j : ℕ) : List ℤ :=
  (List.range n).map fun i =>
    (if j % 2 = 0 then 1 else -1) * (if j / 2 < n then Al.getD (n * i + j / 2) 0 else 0)
def trialsZ (n N num den limit : ℕ) : ℕ :=
  ((List.range (limit + 1)).find? fun t =>
    decide (((8 * N : ℤ) - 5 * n) ^ t * den ≤ (num : ℤ) * (8 * N : ℤ) ^ t)).getD limit
def trialsV (n N b u : ℕ) : ℕ := trialsZ n N u (2 ^ (b + 1)) (8 * N * (b + u + 10))
def trialsB (n N b u : ℕ) : ℕ :=
  trialsZ n N u (2 ^ (b + 1) * (64 * n * basisRounds n b u))
    (8 * N * (b + u + 64 * n + basisRounds n b u + 10))
def encOptL : Option (List ℤ) → Bits
  | none => [false]
  | some v => true :: encInts v
def decOptL : Bits → Option (List ℤ)
  | true :: r => (readInts r)
  | _ => none
def nextTrialV (st : List Bits) : Bits :=
  match parseReq (gB st 1) with
  | none => haltWith []
  | some (n, _, _, z) =>
    let N := (gB st 2).length
    let b := (gB st 3).length
    let u := (gB st 4).length
    let t := (gB st 5).length + 1
    if trialsV n N b u ≤ t then haltWith [] else
      emit .callR [unaryB 5, gB st 1, gB st 2, gB st 3, gB st 4, unaryB t]
        (reqL N (8 * N) (padL n N z))
def stepV (st : List Bits) (res : Bits) : Bits :=
  match (gB st 0).length with
  | 0 =>
    match parseReq res with
    | none => haltWith []
    | some (n, _, _, _) => emit .callD [unaryB 1, res] (encNat n)
  | 1 =>
    match readNat res with
    | some (N, []) => emit .unary [unaryB 2, gB st 1] N.bits
    | _ => haltWith []
  | 2 =>
    match parseReq (gB st 1) with
    | none => haltWith []
    | some (_, b, _, _) => emit .unary [unaryB 3, gB st 1, res] b.bits
  | 3 =>
    match parseReq (gB st 1) with
    | none => haltWith []
    | some (_, _, u, _) => emit .unary [unaryB 4, gB st 1, gB st 2, res] u.bits
  | 4 =>
    match parseReq (gB st 1) with
    | none => haltWith []
    | some (n, _, _, z) =>
      let N := (gB st 2).length
      let b := (gB st 3).length
      let u := res.length
      if trialsV n N b u = 0 then haltWith [] else
        emit .callR [unaryB 5, gB st 1, gB st 2, gB st 3, res, []] (reqL N (8 * N) (padL n N z))
  | 5 =>
    let N := (gB st 2).length
    match decRandomL N res with
    | none => nextTrialV st
    | some (Hl, Ul) => emit .query (st.take 6 |>.set 0 (unaryB 6) |>.concat (encInts Ul))
        (encNat N ++ encInts Hl)
  | 6 =>
    match parseReq (gB st 1) with
    | none => haltWith []
    | some (n, _, _, z) =>
      let N := (gB st 2).length
      match decVecL N res, readInts (gB st 6) with
      | some q, some Ul =>
        match screenL n z (projectL n (mulVecL N Ul q)) with
        | some a => haltWith (encInts a)
        | none => nextTrialV st
      | _, _ => nextTrialV st
  | _ => haltWith []
def ctrlV : Bits → Bits := mkCtrl stepV
def setBS (st : List Bits) (ph : ℕ) (upd : List (ℕ × Bits)) : List Bits :=
  (List.range 11).map fun i =>
    if i = 0 then unaryB ph else ((upd.find? fun e => e.1 = i).map Prod.snd).getD (gB st i)
def startAttempt (sampler : Bool) (st : List Bits) (Al : List ℤ) (k : ℕ) : Bits :=
  match parseReq (gB st 1) with
  | none => haltWith []
  | some (n, _, _, _) =>
    let b := (gB st 3).length
    if b - 3 ≤ k then haltWith [] else
      if sampler then
        emit .coin (setBS st 8 [] ++ [encInts Al, unaryB k, []]) []
      else haltWith []
def finishBS (sampler : Bool) (st : List Bits) : Bits :=
  match parseReq (gB st 1) with
  | none => haltWith []
  | some (n, _, _, z) =>
    match finishL n z ((decBlobs (gB st 6)).map decOptL) with
    | none => haltWith []
    | some Al => if sampler then startAttempt sampler st Al 0 else haltWith (encInts Al)
def startRound (sampler : Bool) (st : List Bits) (j : ℕ) : Bits :=
  match parseReq (gB st 1) with
  | none => haltWith []
  | some (n, b, u, z) =>
    if basisRounds n (gB st 3).length (gB st 4).length ≤ j then
      finishBS sampler (setBS st 5 [(5, unaryB j)])
    else emit .callR (setBS st 5 [(5, unaryB j)]) (reqL n (32 * n) z)
def recordRound (sampler : Bool) (st : List Bits) (o : Option (List ℤ)) : Bits :=
  let j := (gB st 5).length + 1
  startRound sampler (setBS st 5 [(6, gB st 6 ++ frame (encOptL o))]) j
def startInner (sampler : Bool) (st : List Bits) (t : ℕ) : Bits :=
  match parseReq (gB st 1) with
  | none => haltWith []
  | some (n, _, _, _) =>
    let N := (gB st 2).length
    let b := (gB st 3).length
    let u := (gB st 4).length
    if trialsB n N b u ≤ t then recordRound sampler st none else
      match readInts (gB st 7) with
      | none => haltWith []
      | some H'l => emit .callR (setBS st 6 [(9, unaryB t)]) (reqL N (8 * N) (padL n N H'l))
def stepBS (sampler : Bool) (st : List Bits) (res : Bits) : Bits :=
  match (gB st 0).length with
  | 0 =>
    match parseReq res with
    | none => haltWith []
    | some (n, _, _, _) => emit .callD [unaryB 1, res] (encNat n)
  | 1 =>
    match readNat res with
    | some (N, []) => emit .unary [unaryB 2, gB st 1] N.bits
    | _ => haltWith []
  | 2 =>
    match parseReq (gB st 1) with
    | none => haltWith []
    | some (_, b, _, _) => emit .unary [unaryB 3, gB st 1, res] b.bits
  | 3 =>
    match parseReq (gB st 1) with
    | none => haltWith []
    | some (_, _, u, _) => emit .unary [unaryB 4, gB st 1, gB st 2, res] u.bits
  | 4 => startRound sampler [unaryB 4, gB st 1, gB st 2, gB st 3, res, [], []] 0
  | 5 =>
    match parseReq (gB st 1) with
    | none => haltWith []
    | some (n, _, _, _) =>
      match decRandomL n res with
      | none => recordRound sampler st none
      | some (H'l, U'l) =>
        startInner sampler (setBS st 6 [(7, encInts H'l), (8, encInts U'l)]) 0
  | 6 =>
    let N := (gB st 2).length
    match decRandomL N res with
    | none => startInner sampler st ((gB st 9).length + 1)
    | some (Hl, Ul) => emit .query (setBS st 7 [(10, encInts Ul)]) (encNat N ++ encInts Hl)
  | 7 =>
    match parseReq (gB st 1) with
    | none => haltWith []
    | some (n, _, _, _) =>
      let N := (gB st 2).length
      match decVecL N res, readInts (gB st 10), readInts (gB st 7), readInts (gB st 8) with
      | some q, some Ul, some H'l, some U'l =>
        match screenL n H'l (projectL n (mulVecL N Ul q)) with
        | some a => recordRound sampler st (some (mulVecL n U'l a))
        | none => startInner sampler st ((gB st 9).length + 1)
      | _, _, _, _ => startInner sampler st ((gB st 9).length + 1)
  | 8 =>
    match parseReq (gB st 1), readInts (gB st 11) with
    | some (n, _, _, _), some Al =>
      let coins := gB st 13 ++ res
      let k := (gB st 12).length
      if coins.length < (2 * n - 1).log2 + 1 then
        emit .coin (st.take 13 ++ [coins]) []
      else
        let j := binVal coins
        if j < 2 * n then haltWith (encInts (basisUnitL n Al j))
        else startAttempt sampler st Al (k + 1)
    | _, _ => haltWith []
  | _ => haltWith []
def ctrlB : Bits → Bits := mkCtrl (stepBS false)
def ctrlS : Bits → Bits := mkCtrl (stepBS true)
def fR (R : RandomizerCode) (p : Bits) : ℕ :=
  match readNat p with
  | none => 0
  | some (N, r) =>
    match readNat r with
    | none => 0
    | some (m, _) => R.clock.eval (p.length - (encNat m).length - 1 + N + m + 1)
def fD (D : DimensionCode) (p : Bits) : ℕ :=
  match readNat p with
  | none => 0
  | some (n, _) => D.clock.eval (n + 1)
end
end ZLIPPadding.Padding.ZL
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL.PT
open ZLIPPadding.Padding ZLIPPadding.Padding.ZL
open Turing.MultiTapeTM (ComputableInPolyTime encPair encList encBits encUnary encIntBin encOption encBool)
theorem takeWhile_id_length (w : Bits) : (w.takeWhile id).length = w.idxOf false := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [List.takeWhile_cons, List.idxOf_cons, ih]
theorem foldr_eq_ofBits (b : Bits) :
    b.foldr (fun x a => 2 * a + if x then 1 else 0) 0 = Turing.MultiTapeTM.ofBits b := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    simp only [List.foldr_cons, ih, Turing.MultiTapeTM.ofBits]
    cases x <;> simp [Nat.bit]
def zNat (n : ℕ) : Bits := List.replicate n.bits.length true ++ [false] ++ n.bits
theorem encNat_eq (n : ℕ) : encNat n = zNat n := rfl
def readNatI (w : Bits) : Option (ℕ × Bits) :=
  if w.length < 2 * w.idxOf false + 1 then none else
    if zNat (Turing.MultiTapeTM.ofBits ((w.drop (w.idxOf false + 1)).take (w.idxOf false)))
        = w.take (2 * w.idxOf false + 1)
    then some (Turing.MultiTapeTM.ofBits ((w.drop (w.idxOf false + 1)).take (w.idxOf false)),
      w.drop (2 * w.idxOf false + 1))
    else none
theorem readNat_eq (w : Bits) : readNat w = readNatI w := by
  unfold readNat readNatI
  simp only [takeWhile_id_length, foldr_eq_ofBits, encNat_eq]
theorem zNat_poly : ComputableInPolyTime zNat Turing.MultiTapeTM.encNat encBits := by
  unfold zNat; fun_prop
theorem idxF_poly : ComputableInPolyTime (fun w : Bits => w.idxOf false) encBits encUnary :=
  Turing.MultiTapeTM.ComputableInPolyTime.idxOfWithInput
    Turing.MultiTapeTM.ComputableInPolyTime.bitsToList
    (Turing.MultiTapeTM.ComputableInPolyTime.const false)
def readNatB (p : Bits × ℕ) : Option (ℕ × Bits) :=
  if p.1.length < 2 * p.2 + 1 then none else
    if zNat (Turing.MultiTapeTM.ofBits ((p.1.drop (p.2 + 1)).take p.2)) = p.1.take (2 * p.2 + 1)
    then some (Turing.MultiTapeTM.ofBits ((p.1.drop (p.2 + 1)).take p.2), p.1.drop (2 * p.2 + 1))
    else none
theorem readNatB_poly : ComputableInPolyTime readNatB (encPair encBits encUnary)
    (encOption (encPair Turing.MultiTapeTM.encNat encBits)) := by
  have := zNat_poly
  unfold readNatB; fun_prop
theorem readNatI_poly : ComputableInPolyTime readNatI encBits
    (encOption (encPair Turing.MultiTapeTM.encNat encBits)) := by
  have h := readNatB_poly.comp (Turing.MultiTapeTM.ComputableInPolyTime.prod
    (Turing.MultiTapeTM.ComputableInPolyTime.id' (encIn := encBits)) idxF_poly)
  exact h
def readIntI (w : Bits) : Option (ℤ × Bits) :=
  (readNatI w.tail).elim none fun p =>
    if (w.headD false && p.1 == 0) then none
    else some ((if w.headD false then -(p.1 : ℤ) else (p.1 : ℤ)), p.2)
theorem readInt_eq (w : Bits) : readInt w = readIntI w := by
  cases w with
  | nil => rfl
  | cons s w =>
    unfold readInt readIntI
    rw [← readNat_eq]
    simp only [List.tail_cons, List.headD_cons]
    rcases readNat w with _ | ⟨a, r⟩ <;> rfl
theorem readIntI_poly : ComputableInPolyTime readIntI encBits
    (encOption (encPair encIntBin encBits)) := by
  have h1 : ComputableInPolyTime (fun w : Bits => readNatI w.tail) encBits
      (encOption (encPair Turing.MultiTapeTM.encNat encBits)) :=
    readNatI_poly.comp (Turing.MultiTapeTM.ComputableInPolyTime.bitsTail)
  unfold readIntI; fun_prop
def rStep (x : Bits) (s : Option (List ℤ × Bits)) : Option (List ℤ × Bits) :=
  s.elim none fun q =>
    if q.2 = [] then some q else
      if x.length < q.2.length then none else
        (readIntI q.2).elim none fun zr => some (zr.1 :: q.1, zr.2)
def rFin (s : Option (List ℤ × Bits)) : Option (List ℤ) :=
  s.elim none fun q => if q.2 = [] then some q.1.reverse else none
theorem rStep_none (x : Bits) (k : ℕ) : (rStep x)^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih
theorem rStep_done (x : Bits) (acc : List ℤ) (k : ℕ) : (rStep x)^[k] (some (acc, [])) = some (acc, []) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; simpa [rStep] using ih
theorem readNatI_some {w : Bits} {n : ℕ} {r : Bits} (h : readNatI w = some (n, r)) :
    r.length ≤ w.length ∧ 2 * n.bits.length + 1 ≤ w.length := by
  unfold readNatI at h
  split_ifs at h with h1 h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨by simp, ?_⟩
  have := congrArg List.length h2
  simp [zNat] at this
  omega
theorem readIntI_some {w : Bits} {z : ℤ} {r : Bits} (h : readIntI w = some (z, r)) :
    r.length ≤ w.length ∧ (encIntBin z).length ≤ w.length := by
  unfold readIntI at h
  rcases hn : readNatI w.tail with _ | ⟨n, r'⟩
  · rw [hn] at h; simp at h
  rw [hn] at h
  simp only [Option.elim] at h
  obtain ⟨h1, h2⟩ := readNatI_some hn
  simp only [List.length_tail] at h1 h2
  split_ifs at h <;>
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by omega, ?_⟩
    simp only [Turing.MultiTapeTM.encIntBin_apply, List.length_cons]
    try simp only [Int.natAbs_neg, Int.natAbs_natCast]
    omega
theorem rStep_iter (w : Bits) : ∀ (k : ℕ) (acc : List ℤ) (rem : Bits), rem.length ≤ w.length →
    rFin ((rStep w)^[k] (some (acc, rem))) = (readIntsAux k rem).map (acc.reverse ++ ·) := by
  intro k
  induction k with
  | zero =>
    intro acc rem _
    by_cases h : rem = [] <;> simp [rFin, readIntsAux, h]
  | succ k ih =>
    intro acc rem hrem
    rw [Function.iterate_succ_apply]
    by_cases h : rem = []
    · subst h
      simp only [rStep, Option.elim, if_true]
      rw [rStep_done]; simp [rFin, readIntsAux]
    · have hn : ¬ w.length < rem.length := by omega
      simp only [rStep, Option.elim, h, hn, if_false]
      unfold readIntsAux
      simp only [h, if_false]
      rw [← readInt_eq]
      rcases hz : readInt rem with _ | ⟨z, r⟩
      · simp [rStep_none, rFin]
      · simp only [Option.elim]
        have hr := (readIntI_some (by rw [← readInt_eq]; exact hz)).1
        rw [ih (z :: acc) r (by omega)]
        simp [Option.bind]
        rcases readIntsAux k r with _ | zs <;> simp
theorem readInts_eq (w : Bits) : readInts w = rFin ((rStep w)^[w.length] (some ([], w))) := by
  rw [rStep_iter w w.length [] w le_rfl]
  unfold readInts
  rcases readIntsAux w.length w with _ | zs <;> simp
theorem rStep_poly : ComputableInPolyTime (fun p : Bits × Option (List ℤ × Bits) => rStep p.1 p.2)
    (encPair encBits (encOption (encPair (encList encIntBin) encBits)))
    (encOption (encPair (encList encIntBin) encBits)) := by
  have := readIntI_poly
  unfold rStep; fun_prop
theorem rStep_growth (x : Bits) (s : Option (List ℤ × Bits)) :
    (encOption (encPair (encList encIntBin) encBits) (rStep x s)).length ≤
      (encOption (encPair (encList encIntBin) encBits) s).length + (4 * x.length + 6) := by
  rcases s with _ | ⟨acc, rem⟩
  · simp [rStep]
  simp only [rStep, Option.elim]
  by_cases h1 : rem = []
  · simp [h1]
  by_cases h2 : x.length < rem.length
  · simp [h1, h2, Turing.MultiTapeTM.encOption_none]
  simp only [h1, h2, if_false]
  rcases hz : readIntI rem with _ | ⟨z, r⟩
  · simp [Turing.MultiTapeTM.encOption_none]
  obtain ⟨hr, hzl⟩ := readIntI_some hz
  simp only [Option.elim, Turing.MultiTapeTM.encOption_some, Turing.MultiTapeTM.encPair_apply,
    List.length_cons, List.length_append, Turing.MultiTapeTM.length_frame]
  simp only [Turing.MultiTapeTM.encList_cons, Turing.MultiTapeTM.encBits_apply,
    List.length_append, Turing.MultiTapeTM.length_frame]
  omega
theorem readInts_poly : ComputableInPolyTime readInts encBits (encOption (encList encIntBin)) := by
  have hit : ComputableInPolyTime (fun w : Bits => (rStep w)^[w.length] (some ([], w))) encBits
      (encOption (encPair (encList encIntBin) encBits)) :=
    Turing.MultiTapeTM.ComputableInPolyTime.iterateWithInput_of_bounded_growth
      (by fun_prop) (by fun_prop) rStep_poly
      ⟨Turing.MultiTapeTM.PolyBounded.of_forall_le 10 1 (fun x => by simp; omega),
        rStep_growth⟩
  have hfin : ComputableInPolyTime rFin (encOption (encPair (encList encIntBin) encBits))
      (encOption (encList encIntBin)) := by unfold rFin; fun_prop
  have e : readInts = fun w => rFin ((rStep w)^[w.length] (some ([], w))) := funext readInts_eq
  rw [e]; exact hfin.comp hit
end ZLIPPadding.Padding.ZL.PT
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL.PT
open ZLIPPadding.Padding ZLIPPadding.Padding.ZL
open Turing.MultiTapeTM (ComputableInPolyTime encPair encList encBits encUnary encIntBin encOption encBool)
theorem readNat_poly : ComputableInPolyTime readNat encBits
    (encOption (encPair Turing.MultiTapeTM.encNat encBits)) := by
  have e : readNat = readNatI := funext readNat_eq
  rw [e]; exact readNatI_poly
theorem encInt_poly : ComputableInPolyTime encInt encIntBin encBits := by
  have e : encInt = fun z => decide (z < 0) :: zNat z.natAbs := rfl
  rw [e]
  have := zNat_poly
  fun_prop
theorem encInts_poly : ComputableInPolyTime encInts (encList encIntBin) encBits := by
  have e : encInts = fun zs => (zs.map encInt).flatten := funext fun zs => by
    simp [encInts, List.flatMap]
  rw [e]
  exact Turing.MultiTapeTM.ComputableInPolyTime.bitsFlatten
    (Turing.MultiTapeTM.ComputableInPolyTime.map encInt_poly)
theorem frame_poly : ComputableInPolyTime frame encBits encBits :=
  Turing.MultiTapeTM.ComputableInPolyTime.frame
theorem encBlobs_eq (l : List Bits) : encBlobs l = encList encBits l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Turing.MultiTapeTM.encList_cons, ← ih]
    simp [encBlobs, frame, Turing.MultiTapeTM.frame, Turing.MultiTapeTM.encBits_apply]
theorem encBlobs_poly : ComputableInPolyTime encBlobs (encList encBits) encBits := by
  have e : encBlobs = fun l => encList encBits l := funext encBlobs_eq
  rw [e]
  exact .of_tidy (Turing.MultiTapeTM.ComputableTidilyInPolyTime.encode _)
theorem binVal_eq (p : Bits) : binVal p = Turing.MultiTapeTM.ofBits p := foldr_eq_ofBits p
def parseReqI (w : Bits) : Option (ℕ × ℕ × ℕ × List ℤ) :=
  (readNat w).elim none fun p1 =>
  (readNat p1.2).elim none fun p2 =>
  (readNat p2.2).elim none fun p3 =>
  (readInts p3.2).elim none fun z =>
  if (z.length == p1.1 * p1.1) then some (p1.1, p2.1, p3.1, z) else none
theorem parseReq_eq (w : Bits) : parseReq w = parseReqI w := by
  unfold parseReq parseReqI
  rcases readNat w with _ | ⟨n, r1⟩
  · rfl
  simp only [Option.elim]
  rcases readNat r1 with _ | ⟨b, r2⟩
  · rfl
  simp only [Option.elim]
  rcases readNat r2 with _ | ⟨u, r3⟩
  · rfl
  simp only [Option.elim]
  rcases readInts r3 with _ | z
  · rfl
  simp only [Option.elim, beq_iff_eq]
abbrev EN := Turing.MultiTapeTM.encNat
def pr4 (q : (ℕ × ℕ × ℕ) × Bits) : Option (ℕ × ℕ × ℕ × List ℤ) :=
  (readInts q.2).elim none fun z =>
    if (z.length == q.1.1 * q.1.1) then some (q.1.1, q.1.2.1, q.1.2.2, z) else none
def pr3 (q : (ℕ × ℕ) × Bits) : Option (ℕ × ℕ × ℕ × List ℤ) :=
  (readNat q.2).elim none fun p3 => pr4 ((q.1.1, q.1.2, p3.1), p3.2)
def pr2 (q : ℕ × Bits) : Option (ℕ × ℕ × ℕ × List ℤ) :=
  (readNat q.2).elim none fun p2 => pr3 ((q.1, p2.1), p2.2)
theorem parseReqI_eq (w : Bits) : parseReqI w = (readNat w).elim none pr2 := rfl
abbrev EReq := encOption (encPair EN (encPair EN (encPair EN (encList encIntBin))))
theorem pr4_poly : ComputableInPolyTime pr4 (encPair (encPair EN (encPair EN EN)) encBits) EReq := by
  unfold pr4
  have h1 : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × Bits => readInts q.2)
      (encPair (encPair EN (encPair EN EN)) encBits) (encOption (encList encIntBin)) := by
    have := readInts_poly; fun_prop
  refine Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput h1 (by fun_prop) ?_
  have hlen : ComputableInPolyTime (fun p : ((ℕ × ℕ × ℕ) × Bits) × List ℤ => p.2.length)
      (encPair (encPair (encPair EN (encPair EN EN)) encBits) (encList encIntBin)) EN :=
    Turing.MultiTapeTM.ComputableInPolyTime.length_list_binary' (by fun_prop)
  have hmul : ComputableInPolyTime (fun p : ((ℕ × ℕ × ℕ) × Bits) × List ℤ => p.1.1.1 * p.1.1.1)
      (encPair (encPair (encPair EN (encPair EN EN)) encBits) (encList encIntBin)) EN := by
    fun_prop
  have hc := Turing.MultiTapeTM.ComputableInPolyTime.beq hlen hmul
  exact Turing.MultiTapeTM.ComputableInPolyTime.ite' hc (by fun_prop) (by fun_prop)
theorem pr3_poly : ComputableInPolyTime pr3 (encPair (encPair EN EN) encBits) EReq := by
  have := readNat_poly; have := pr4_poly
  unfold pr3
  refine Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput (encB := encPair EN encBits) ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · fun_prop
theorem pr2_poly : ComputableInPolyTime pr2 (encPair EN encBits) EReq := by
  have := readNat_poly; have := pr3_poly
  unfold pr2
  refine Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput (encB := encPair EN encBits) ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · fun_prop
theorem parseReq_poly : ComputableInPolyTime parseReq encBits EReq := by
  have e : parseReq = fun w => (readNat w).elim none pr2 := funext fun w => by
    rw [parseReq_eq, parseReqI_eq]
  rw [e]
  have := readNat_poly; have := pr2_poly
  exact Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput (encB := encPair EN encBits)
    readNat_poly (by fun_prop) (by fun_prop)
end ZLIPPadding.Padding.ZL.PT
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL.PT
open ZLIPPadding.Padding ZLIPPadding.Padding.ZL
open Turing.MultiTapeTM (ComputableInPolyTime encPair encList encBits encUnary encIntBin encOption encBool)
abbrev ELI := encList encIntBin
abbrev EU := encUnary
theorem mem_len_le {α : Type} (enc : α ↪ List Bool) {l : List α} {a : α} (h : a ∈ l) :
    (enc a).length ≤ (encList enc l).length := by
  refine le_trans ?_ (Turing.MultiTapeTM.sum_length_le_length_encList enc l)
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨a, h, rfl⟩)
theorem toBin {α : Type} {input : α ↪ List Bool} {f : α → ℕ} (h : ComputableInPolyTime f input EU) :
    ComputableInPolyTime f input EN :=
  Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp h
theorem toInt {α : Type} {input : α ↪ List Bool} {f : α → ℕ} (h : ComputableInPolyTime f input EU) :
    ComputableInPolyTime (fun a => (f a : ℤ)) input encIntBin :=
  Turing.MultiTapeTM.ComputableInPolyTime.intBin_natCast.comp (toBin h)
theorem parseReq_some {w : Bits} {n b u : ℕ} {z : List ℤ} (h : parseReq w = some (n, b, u, z)) :
    z.length = n * n := by
  unfold parseReq at h
  rcases h1 : readNat w with _ | ⟨n1, r1⟩ <;> simp only [h1] at h
  · cases h
  rcases h2 : readNat r1 with _ | ⟨b1, r2⟩ <;> simp only [h2] at h
  · cases h
  rcases h3 : readNat r2 with _ | ⟨u1, r3⟩ <;> simp only [h3] at h
  · cases h
  rcases h4 : readInts r3 with _ | z1 <;> simp only [h4] at h
  · cases h
  split_ifs at h with h5
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact h5
abbrev EReqU := encOption (encPair EU (encPair EN (encPair EN ELI)))
theorem parseReqU_poly : ComputableInPolyTime parseReq encBits EReqU := by
  have e : parseReq = fun w => (parseReq w).elim none
      (fun q => some (min q.2.2.2.length q.1, q.2)) := by
    funext w
    rcases h : parseReq w with _ | ⟨n, b, u, z⟩
    · rfl
    · have := parseReq_some h
      simp only [Option.elim, this]
      congr
      rcases n with _ | n
      · simp
      · exact (min_eq_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).symm
  rw [e]
  refine Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput parseReq_poly (by fun_prop) ?_
  have hm : ComputableInPolyTime (fun p : Bits × (ℕ × ℕ × ℕ × List ℤ) => min p.2.2.2.2.length p.2.1)
      (encPair encBits (encPair EN (encPair EN (encPair EN ELI)))) EU :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' (by fun_prop) (by fun_prop)
  fun_prop
theorem zNatU_poly : ComputableInPolyTime zNat EU encBits := zNat_poly.comp
  Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary
theorem reqL_poly : ComputableInPolyTime (fun p : ℕ × ℕ × List ℤ => reqL p.1 p.2.1 p.2.2)
    (encPair EU (encPair EU ELI)) encBits := by
  unfold reqL
  simp only [encNat_eq]
  have := zNatU_poly; have := zNat_poly; have := encInts_poly
  fun_prop
@[fun_prop] theorem reqL_poly' {α : Type} {input : α ↪ List Bool} {N m : α → ℕ} {K : α → List ℤ}
    (hN : ComputableInPolyTime N input EU) (hm : ComputableInPolyTime m input EU)
    (hK : ComputableInPolyTime K input ELI) :
    ComputableInPolyTime (fun x => reqL (N x) (m x) (K x)) input encBits := by
  have h := reqL_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hN (Turing.MultiTapeTM.ComputableInPolyTime.prod hm hK))
  exact h
def padLB (n N : ℕ) (z : List ℤ) : List ℤ :=
  (List.range N).flatMap fun i => (List.range N).map fun j =>
    if (decide (i < n) && decide (j < n)) then z.getD (n * i + j) 0
    else if (i == j) then 1 else 0
theorem padL_eq (n N : ℕ) (z : List ℤ) : padL n N z = padLB n N z := by
  unfold padL padLB
  congr 1; funext i; congr 1; funext j
  by_cases h1 : i < n <;> by_cases h2 : j < n <;> simp [h1, h2]
theorem padL_poly : ComputableInPolyTime (fun p : ℕ × ℕ × List ℤ => padL p.1 p.2.1 p.2.2)
    (encPair EU (encPair EU ELI)) ELI := by
  simp only [padL_eq]
  unfold padLB
  fun_prop
@[fun_prop] theorem padL_poly' {α : Type} {input : α ↪ List Bool} {n N : α → ℕ} {z : α → List ℤ}
    (hn : ComputableInPolyTime n input EU) (hN : ComputableInPolyTime N input EU)
    (hz : ComputableInPolyTime z input ELI) :
    ComputableInPolyTime (fun x => padL (n x) (N x) (z x)) input ELI := by
  have h := padL_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hn (Turing.MultiTapeTM.ComputableInPolyTime.prod hN hz))
  exact h
theorem mulVecL_poly : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ => mulVecL p.1 p.2.1 p.2.2)
    (encPair EU (encPair ELI ELI)) ELI := by
  unfold mulVecL
  fun_prop
@[fun_prop] theorem mulVecL_poly' {α : Type} {input : α ↪ List Bool} {N : α → ℕ} {U q : α → List ℤ}
    (hN : ComputableInPolyTime N input EU) (hU : ComputableInPolyTime U input ELI)
    (hq : ComputableInPolyTime q input ELI) :
    ComputableInPolyTime (fun x => mulVecL (N x) (U x) (q x)) input ELI := by
  have h := mulVecL_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hN (Turing.MultiTapeTM.ComputableInPolyTime.prod hU hq))
  exact h
theorem projectL_poly : ComputableInPolyTime (fun p : ℕ × List ℤ => projectL p.1 p.2)
    (encPair EU ELI) ELI := by
  unfold projectL
  fun_prop
@[fun_prop] theorem projectL_poly' {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {c : α → List ℤ}
    (hn : ComputableInPolyTime n input EU) (hc : ComputableInPolyTime c input ELI) :
    ComputableInPolyTime (fun x => projectL (n x) (c x)) input ELI := by
  have h := projectL_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hn hc)
  exact h
theorem innerL_poly : ComputableInPolyTime
    (fun p : ℕ × List ℤ × List ℤ × List ℤ => innerL p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair EU (encPair ELI (encPair ELI ELI))) encIntBin := by
  unfold innerL
  fun_prop
@[fun_prop] theorem innerL_poly' {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {G a c : α → List ℤ}
    (hn : ComputableInPolyTime n input EU) (hG : ComputableInPolyTime G input ELI)
    (ha : ComputableInPolyTime a input ELI) (hc : ComputableInPolyTime c input ELI) :
    ComputableInPolyTime (fun x => innerL (n x) (G x) (a x) (c x)) input encIntBin := by
  have h := innerL_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hn (Turing.MultiTapeTM.ComputableInPolyTime.prod hG (Turing.MultiTapeTM.ComputableInPolyTime.prod ha hc)))
  exact h
theorem qnormL_poly : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ => qnormL p.1 p.2.1 p.2.2)
    (encPair EU (encPair ELI ELI)) encIntBin := by
  unfold qnormL
  have := innerL_poly
  fun_prop
@[fun_prop] theorem qnormL_poly' {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {G a : α → List ℤ}
    (hn : ComputableInPolyTime n input EU) (hG : ComputableInPolyTime G input ELI)
    (ha : ComputableInPolyTime a input ELI) :
    ComputableInPolyTime (fun x => qnormL (n x) (G x) (a x)) input encIntBin := by
  have h := qnormL_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hn (Turing.MultiTapeTM.ComputableInPolyTime.prod hG ha))
  exact h
def gcdL (a : List ℤ) : ℕ := (a.map Int.natAbs).foldl Nat.gcd 0
theorem gcdL_poly : ComputableInPolyTime gcdL ELI EN := by
  unfold gcdL
  refine Turing.MultiTapeTM.ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (list := fun a : List ℤ => a.map Int.natAbs) (step := fun _ g v => Nat.gcd g v)
    (encA := EN) (encL := encList EN) (growth := fun a => (ELI a).length)
    (by fun_prop) ⟨by fun_prop, by fun_prop, inferInstance, inferInstance⟩ ⟨?_, ?_⟩
  · exact Turing.MultiTapeTM.PolyBounded.of_forall_le 1 1 (fun x => by simp)
  · intro a g v hv
    simp only [EN, ELI] at *
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
    have hzl := mem_len_le encIntBin hz
    rcases Nat.eq_zero_or_pos z.natAbs with h0 | hpos
    · rw [h0, Nat.gcd_zero_right]; omega
    · have h1 : Nat.gcd g z.natAbs ≤ z.natAbs := Nat.gcd_le_right _ hpos
      have h2 : (Turing.MultiTapeTM.encNat (Nat.gcd g z.natAbs)).length ≤
          (Turing.MultiTapeTM.encNat z.natAbs).length := by
        simp only [Turing.MultiTapeTM.encNat_apply]
        rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
        exact Nat.size_le_size h1
      have h3 : (Turing.MultiTapeTM.encNat z.natAbs).length ≤ (encIntBin z).length := by
        simp [Turing.MultiTapeTM.encIntBin_apply, Turing.MultiTapeTM.encNat_apply]
      omega
@[fun_prop] theorem gcdL_poly' {α : Type} {input : α ↪ List Bool} {a : α → List ℤ}
    (ha : ComputableInPolyTime a input ELI) :
    ComputableInPolyTime (fun x => gcdL (a x)) input EN := by
  have h := gcdL_poly.comp' ha
  exact h
def screenLB (n : ℕ) (Gl a : List ℤ) : Option (List ℤ) :=
  if a.all (fun x => x == 0) then none else
    if qnormL n Gl (a.map fun x => x / (gcdL a : ℤ)) == 1 then
      some (a.map fun x => x / (gcdL a : ℤ)) else none
theorem screenL_eq (n : ℕ) (Gl a : List ℤ) : screenL n Gl a = screenLB n Gl a := by
  unfold screenL screenLB gcdL
  simp only [beq_iff_eq]
  rfl
theorem screenL_poly : ComputableInPolyTime (fun p : ℕ × List ℤ × List ℤ => screenL p.1 p.2.1 p.2.2)
    (encPair EU (encPair ELI ELI)) (encOption ELI) := by
  simp only [screenL_eq]
  unfold screenLB
  fun_prop
@[fun_prop] theorem screenL_poly' {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {G a : α → List ℤ}
    (hn : ComputableInPolyTime n input EU) (hG : ComputableInPolyTime G input ELI)
    (ha : ComputableInPolyTime a input ELI) :
    ComputableInPolyTime (fun x => screenL (n x) (G x) (a x)) input (encOption ELI) := by
  have h := screenL_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hn (Turing.MultiTapeTM.ComputableInPolyTime.prod hG ha))
  exact h
attribute [fun_prop] readNat_poly readInts_poly encInts_poly encInt_poly zNat_poly zNatU_poly
  encBlobs_poly parseReqU_poly
def colStep (n : ℕ) (Gl : List ℤ) (ys : List (List ℤ)) (o : Option (List ℤ)) : List (List ℤ) :=
  o.elim ys fun a =>
    if (qnormL n Gl a == 1 && ys.all fun c => innerL n Gl a c == 0) then a :: ys else ys
theorem collectL_eq_foldr (n : ℕ) (Gl : List ℤ) (xs : List (Option (List ℤ))) :
    collectL n Gl xs = xs.foldr (fun o ys => colStep n Gl ys o) [] := by
  induction xs with
  | nil => rfl
  | cons o xs ih =>
    rcases o with _ | a
    · simp [collectL, ih, colStep]
    · rw [List.foldr_cons, ← ih]
      simp only [collectL, colStep, Option.elim]
      by_cases h1 : qnormL n Gl a = 1 <;>
      by_cases h2 : ∀ c ∈ collectL n Gl xs, innerL n Gl a c = 0 <;>
      simp [h1, h2]
theorem collectL_eq (n : ℕ) (Gl : List ℤ) (xs : List (Option (List ℤ))) :
    collectL n Gl xs = xs.reverse.foldl (colStep n Gl) [] := by
  rw [collectL_eq_foldr, List.foldl_reverse]
abbrev EOL := encOption ELI
theorem colStep_poly : ComputableInPolyTime
    (fun p : ((ℕ × List ℤ × List (Option (List ℤ))) × List (List ℤ)) × Option (List ℤ) =>
      colStep p.1.1.1 p.1.1.2.1 p.1.2 p.2)
    (encPair (encPair (encPair EU (encPair ELI (encList EOL))) (encList ELI)) EOL) (encList ELI) := by
  unfold colStep
  fun_prop
theorem collectL_poly : ComputableInPolyTime
    (fun p : ℕ × List ℤ × List (Option (List ℤ)) => collectL p.1 p.2.1 p.2.2)
    (encPair EU (encPair ELI (encList EOL))) (encList ELI) := by
  simp only [collectL_eq]
  refine Turing.MultiTapeTM.ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (list := fun p : ℕ × List ℤ × List (Option (List ℤ)) => p.2.2.reverse)
    (step := fun p ys o => colStep p.1 p.2.1 ys o)
    (encA := EOL) (encL := encList EOL)
    (growth := fun p => 2 * (encPair EU (encPair ELI (encList EOL)) p).length + 1)
    (by fun_prop) ⟨by fun_prop, colStep_poly, inferInstance, inferInstance⟩ ⟨?_, ?_⟩
  · exact Turing.MultiTapeTM.PolyBounded.of_forall_le 3 1 (fun x => by simp; omega)
  · intro p ys o ho
    have hl := mem_len_le EOL (List.mem_reverse.mp ho)
    have h2 : (encList EOL p.2.2).length ≤ (encPair EU (encPair ELI (encList EOL)) p).length := by
      simp [Turing.MultiTapeTM.encPair_apply]; omega
    rcases o with _ | a
    · simp [colStep]
    · simp only [colStep, Option.elim]
      split_ifs
      · simp only [Turing.MultiTapeTM.encList_cons, List.length_append,
          Turing.MultiTapeTM.length_frame]
        simp only [EOL, Turing.MultiTapeTM.encOption_some, List.length_cons] at hl
        simp only [EOL, ELI, EU] at *
        omega
      · omega
@[fun_prop] theorem collectL_poly' {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {G : α → List ℤ}
    {xs : α → List (Option (List ℤ))}
    (hn : ComputableInPolyTime n input EU) (hG : ComputableInPolyTime G input ELI)
    (hx : ComputableInPolyTime xs input (encList EOL)) :
    ComputableInPolyTime (fun x => collectL (n x) (G x) (xs x)) input (encList ELI) := by
  have h := collectL_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hn (Turing.MultiTapeTM.ComputableInPolyTime.prod hG hx))
  exact h
def finishLB (n : ℕ) (Gl : List ℤ) (xs : List (Option (List ℤ))) : Option (List ℤ) :=
  if (collectL n Gl xs).length == n then
    some ((List.range n).flatMap fun i => (List.range n).map fun j =>
      ((collectL n Gl xs).getD j []).getD i 0)
  else none
theorem finishL_eq (n : ℕ) (Gl : List ℤ) (xs : List (Option (List ℤ))) :
    finishL n Gl xs = finishLB n Gl xs := by
  unfold finishL finishLB; simp only [beq_iff_eq]
theorem finishL_poly : ComputableInPolyTime
    (fun p : ℕ × List ℤ × List (Option (List ℤ)) => finishL p.1 p.2.1 p.2.2)
    (encPair EU (encPair ELI (encList EOL))) EOL := by
  simp only [finishL_eq]
  unfold finishLB
  fun_prop
@[fun_prop] theorem finishL_poly' {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {G : α → List ℤ}
    {xs : α → List (Option (List ℤ))}
    (hn : ComputableInPolyTime n input EU) (hG : ComputableInPolyTime G input ELI)
    (hx : ComputableInPolyTime xs input (encList EOL)) :
    ComputableInPolyTime (fun x => finishL (n x) (G x) (xs x)) input EOL := by
  have h := finishL_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hn (Turing.MultiTapeTM.ComputableInPolyTime.prod hG hx))
  exact h
def basisUnitLB (n : ℕ) (Al : List ℤ) (j : ℕ) : List ℤ :=
  (List.range n).map fun i =>
    (if (j % 2 == 0) then 1 else -1) * (if (decide (j / 2 < n)) then Al.getD (n * i + j / 2) 0 else 0)
theorem basisUnitL_eq (n : ℕ) (Al : List ℤ) (j : ℕ) : basisUnitL n Al j = basisUnitLB n Al j := by
  unfold basisUnitL basisUnitLB; simp only [beq_iff_eq, decide_eq_true_eq]
theorem basisUnitL_poly : ComputableInPolyTime
    (fun p : ℕ × List ℤ × ℕ => basisUnitL p.1 p.2.1 p.2.2) (encPair EU (encPair ELI EU)) ELI := by
  simp only [basisUnitL_eq]
  unfold basisUnitLB
  have h2 : ComputableInPolyTime (fun j : ℕ => j / 2) EU EU :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_div_const 2
  fun_prop
@[fun_prop] theorem basisUnitL_poly' {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {A : α → List ℤ}
    {j : α → ℕ}
    (hn : ComputableInPolyTime n input EU) (hA : ComputableInPolyTime A input ELI)
    (hj : ComputableInPolyTime j input EU) :
    ComputableInPolyTime (fun x => basisUnitL (n x) (A x) (j x)) input ELI := by
  have h := basisUnitL_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hn (Turing.MultiTapeTM.ComputableInPolyTime.prod hA hj))
  exact h
end ZLIPPadding.Padding.ZL.PT
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL.PT
open ZLIPPadding.Padding ZLIPPadding.Padding.ZL
open Turing.MultiTapeTM (ComputableInPolyTime encPair encList encBits encUnary encIntBin encOption encBool)
attribute [fun_prop] toInt
theorem trialsZ_poly : ComputableInPolyTime
    (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => trialsZ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (encPair EU (encPair EU (encPair EN (encPair EN EU)))) EU := by
  unfold trialsZ
  fun_prop
@[fun_prop] theorem trialsZ_poly' {α : Type} {input : α ↪ List Bool} {n N num den limit : α → ℕ}
    (hn : ComputableInPolyTime n input EU) (hN : ComputableInPolyTime N input EU)
    (hnum : ComputableInPolyTime num input EN) (hden : ComputableInPolyTime den input EN)
    (hl : ComputableInPolyTime limit input EU) :
    ComputableInPolyTime (fun x => trialsZ (n x) (N x) (num x) (den x) (limit x)) input EU := by
  have h := trialsZ_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hn
    (Turing.MultiTapeTM.ComputableInPolyTime.prod hN (Turing.MultiTapeTM.ComputableInPolyTime.prod hnum
      (Turing.MultiTapeTM.ComputableInPolyTime.prod hden hl))))
  exact h
attribute [fun_prop] toBin
theorem pow2U : ComputableInPolyTime (fun k : ℕ => 2 ^ k) EU EN :=
  Turing.MultiTapeTM.ComputableInPolyTime.binary_two_pow
theorem trialsV_poly : ComputableInPolyTime
    (fun p : ℕ × ℕ × ℕ × ℕ => trialsV p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair EU (encPair EU (encPair EU EU))) EU := by
  unfold trialsV
  have := pow2U
  fun_prop
theorem trialsB_poly : ComputableInPolyTime
    (fun p : ℕ × ℕ × ℕ × ℕ => trialsB p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair EU (encPair EU (encPair EU EU))) EU := by
  unfold trialsB basisRounds
  have := pow2U
  fun_prop
@[fun_prop] theorem trialsV_poly' {α : Type} {input : α ↪ List Bool} {n N b u : α → ℕ}
    (hn : ComputableInPolyTime n input EU) (hN : ComputableInPolyTime N input EU)
    (hb : ComputableInPolyTime b input EU) (hu : ComputableInPolyTime u input EU) :
    ComputableInPolyTime (fun x => trialsV (n x) (N x) (b x) (u x)) input EU := by
  have h := trialsV_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hn (Turing.MultiTapeTM.ComputableInPolyTime.prod hN (Turing.MultiTapeTM.ComputableInPolyTime.prod hb hu)))
  exact h
@[fun_prop] theorem trialsB_poly' {α : Type} {input : α ↪ List Bool} {n N b u : α → ℕ}
    (hn : ComputableInPolyTime n input EU) (hN : ComputableInPolyTime N input EU)
    (hb : ComputableInPolyTime b input EU) (hu : ComputableInPolyTime u input EU) :
    ComputableInPolyTime (fun x => trialsB (n x) (N x) (b x) (u x)) input EU := by
  have h := trialsB_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hn (Turing.MultiTapeTM.ComputableInPolyTime.prod hN (Turing.MultiTapeTM.ComputableInPolyTime.prod hb hu)))
  exact h
theorem basisRounds_poly : ComputableInPolyTime
    (fun p : ℕ × ℕ × ℕ => basisRounds p.1 p.2.1 p.2.2) (encPair EU (encPair EU EU)) EU := by
  unfold basisRounds; fun_prop
@[fun_prop] theorem basisRounds_poly' {α : Type} {input : α ↪ List Bool} {n b u : α → ℕ}
    (hn : ComputableInPolyTime n input EU)
    (hb : ComputableInPolyTime b input EU) (hu : ComputableInPolyTime u input EU) :
    ComputableInPolyTime (fun x => basisRounds (n x) (b x) (u x)) input EU := by
  have h := basisRounds_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hn (Turing.MultiTapeTM.ComputableInPolyTime.prod hb hu))
  exact h
def decRandomLB (N : ℕ) (w : Bits) : Option (List ℤ × List ℤ) :=
  (readInts w).elim none fun z =>
    if (z.length == 2 * N * N) then some (z.take (N * N), z.drop (N * N)) else none
theorem decRandomL_eq (N : ℕ) (w : Bits) : decRandomL N w = decRandomLB N w := by
  unfold decRandomL decRandomLB
  rcases readInts w with _ | z
  · rfl
  · simp only [Option.elim, beq_iff_eq]
theorem decRandomL_poly : ComputableInPolyTime (fun p : ℕ × Bits => decRandomL p.1 p.2)
    (encPair EU encBits) (encOption (encPair ELI ELI)) := by
  simp only [decRandomL_eq]
  unfold decRandomLB
  fun_prop
@[fun_prop] theorem decRandomL_poly' {α : Type} {input : α ↪ List Bool} {N : α → ℕ} {w : α → Bits}
    (hN : ComputableInPolyTime N input EU) (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun x => decRandomL (N x) (w x)) input (encOption (encPair ELI ELI)) := by
  have h := decRandomL_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hN hw)
  exact h
def decVecLB (N : ℕ) (w : Bits) : Option (List ℤ) :=
  (readInts w).elim none fun z => if (z.length == N) then some z else none
theorem decVecL_eq (N : ℕ) (w : Bits) : decVecL N w = decVecLB N w := by
  unfold decVecL decVecLB
  rcases readInts w with _ | z
  · rfl
  · simp only [Option.elim, beq_iff_eq]
theorem decVecL_poly : ComputableInPolyTime (fun p : ℕ × Bits => decVecL p.1 p.2)
    (encPair EU encBits) (encOption ELI) := by
  simp only [decVecL_eq]
  unfold decVecLB
  fun_prop
@[fun_prop] theorem decVecL_poly' {α : Type} {input : α ↪ List Bool} {N : α → ℕ} {w : α → Bits}
    (hN : ComputableInPolyTime N input EU) (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun x => decVecL (N x) (w x)) input (encOption ELI) := by
  have h := decVecL_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hN hw)
  exact h
theorem encOptL_eq (o : Option (List ℤ)) : encOptL o = o.elim [false] (fun v => true :: encInts v) := by
  rcases o with _ | v <;> rfl
@[fun_prop] theorem encOptL_poly : ComputableInPolyTime encOptL EOL encBits := by
  have e : encOptL = fun o => o.elim [false] (fun v => true :: encInts v) := funext encOptL_eq
  rw [e]; fun_prop
theorem decOptL_eq (w : Bits) : decOptL w = if w.headD false then readInts w.tail else none := by
  rcases w with _ | ⟨b, r⟩
  · rfl
  · cases b <;> rfl
@[fun_prop] theorem decOptL_poly : ComputableInPolyTime decOptL encBits EOL := by
  have e : decOptL = fun w => if w.headD false then readInts w.tail else none := funext decOptL_eq
  rw [e]; fun_prop
@[fun_prop] theorem gB_poly' {α : Type} {input : α ↪ List Bool} {st : α → List Bits} (i : ℕ)
    (hst : ComputableInPolyTime st input (encList encBits)) :
    ComputableInPolyTime (fun x => gB (st x) i) input encBits := by
  unfold gB; fun_prop
@[fun_prop] theorem unaryB_poly' {α : Type} {input : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k input EU) :
    ComputableInPolyTime (fun x => unaryB (k x)) input encBits := by
  unfold unaryB; fun_prop
@[fun_prop] theorem emit_poly' {α : Type} {input : α ↪ List Bool} (ev : Ev) {st : α → List Bits}
    {p : α → Bits}
    (hst : ComputableInPolyTime st input (encList encBits)) (hp : ComputableInPolyTime p input encBits) :
    ComputableInPolyTime (fun x => emit ev (st x) (p x)) input encBits := by
  have e : (fun x => emit ev (st x) (p x)) =
      fun x => tagOf ev ++ Turing.MultiTapeTM.frame (encBlobs (st x)) ++ p x := rfl
  rw [e]
  have h1 : ComputableInPolyTime (fun x => Turing.MultiTapeTM.frame (encBlobs (st x))) input encBits := by
    have h := Turing.MultiTapeTM.ComputableInPolyTime.frame.comp' (encBlobs_poly.comp' hst)
    exact h
  have h0 : ComputableInPolyTime (fun _ : α => tagOf ev) input encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.const _
  fun_prop
@[fun_prop] theorem haltWith_poly' {α : Type} {input : α ↪ List Bool} {p : α → Bits}
    (hp : ComputableInPolyTime p input encBits) :
    ComputableInPolyTime (fun x => haltWith (p x)) input encBits := by
  unfold haltWith; fun_prop
end ZLIPPadding.Padding.ZL.PT
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL.PT
open ZLIPPadding.Padding ZLIPPadding.Padding.ZL
open Turing.MultiTapeTM (ComputableInPolyTime encPair encList encBits encUnary encIntBin encOption encBool)
abbrev EB := encList encBits
abbrev EIn := encPair EB encBits
@[fun_prop] theorem decBlobs_poly : ComputableInPolyTime decBlobs encBits EB :=
  Turing.MultiTapeTM.ComputableInDegree.computableInPolyTime
    Turing.MultiTapeTM.computableInDegree_frames
theorem mkCtrl_poly {stepF : List Bits → Bits → Bits}
    (h : ComputableInPolyTime (fun p : List Bits × Bits => stepF p.1 p.2) EIn encBits) :
    ComputableInPolyTime (mkCtrl stepF) encBits encBits := by
  have h2 := h.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod
    (decBlobs_poly.comp' Turing.MultiTapeTM.ComputableInPolyTime.unframe)
    Turing.MultiTapeTM.ComputableInPolyTime.dropFrame)
  exact h2
theorem natBits_poly : ComputableInPolyTime Nat.bits EN encBits := by fun_prop
def nextTrialVB (st : List Bits) : Bits :=
  (parseReq (gB st 1)).elim (haltWith []) fun q =>
    if decide (trialsV q.1 (gB st 2).length (gB st 3).length (gB st 4).length ≤ (gB st 5).length + 1)
    then haltWith [] else
      emit .callR [unaryB 5, gB st 1, gB st 2, gB st 3, gB st 4, unaryB ((gB st 5).length + 1)]
        (reqL (gB st 2).length (8 * (gB st 2).length) (padL q.1 (gB st 2).length q.2.2.2))
theorem nextTrialV_eq (st : List Bits) : nextTrialV st = nextTrialVB st := by
  unfold nextTrialV nextTrialVB
  rcases parseReq (gB st 1) with _ | ⟨n, b, u, z⟩
  · rfl
  · simp only [Option.elim, decide_eq_true_eq]
theorem nextTrialV_poly : ComputableInPolyTime nextTrialV EB encBits := by
  have e : nextTrialV = nextTrialVB := funext nextTrialV_eq
  rw [e]; unfold nextTrialVB
  fun_prop
attribute [fun_prop] nextTrialV_poly natBits_poly
def v0 (p : List Bits × Bits) : Bits :=
  (parseReq p.2).elim (haltWith []) fun q => emit .callD [unaryB 1, p.2] (zNat q.1)
def v1 (p : List Bits × Bits) : Bits :=
  (readNat p.2).elim (haltWith []) fun q =>
    if q.2.isEmpty then emit .unary [unaryB 2, gB p.1 1] q.1.bits else haltWith []
def v2 (p : List Bits × Bits) : Bits :=
  (parseReq (gB p.1 1)).elim (haltWith []) fun q => emit .unary [unaryB 3, gB p.1 1, p.2] q.2.1.bits
def v3 (p : List Bits × Bits) : Bits :=
  (parseReq (gB p.1 1)).elim (haltWith []) fun q =>
    emit .unary [unaryB 4, gB p.1 1, gB p.1 2, p.2] q.2.2.1.bits
def v4 (p : List Bits × Bits) : Bits :=
  (parseReq (gB p.1 1)).elim (haltWith []) fun q =>
    if trialsV q.1 (gB p.1 2).length (gB p.1 3).length p.2.length == 0 then haltWith [] else
      emit .callR [unaryB 5, gB p.1 1, gB p.1 2, gB p.1 3, p.2, []]
        (reqL (gB p.1 2).length (8 * (gB p.1 2).length) (padL q.1 (gB p.1 2).length q.2.2.2))
def v5 (p : List Bits × Bits) : Bits :=
  (decRandomL (gB p.1 2).length p.2).elim (nextTrialV p.1) fun hu =>
    emit .query ((if p.1.isEmpty then [] else unaryB 6 :: (p.1.take 6).drop 1) ++ [encInts hu.2])
      (zNat (gB p.1 2).length ++ encInts hu.1)
def v6c (r : (List Bits × ℕ × List ℤ) × List ℤ × List ℤ) : Bits :=
  (screenL r.1.2.1 r.1.2.2 (projectL r.1.2.1 (mulVecL (gB r.1.1 2).length r.2.2 r.2.1))).elim
    (nextTrialV r.1.1) fun a => haltWith (encInts a)
def v6b (r : (List Bits × ℕ × List ℤ) × Bits) : Bits :=
  (decVecL (gB r.1.1 2).length r.2).elim (nextTrialV r.1.1) fun q' =>
    (readInts (gB r.1.1 6)).elim (nextTrialV r.1.1) fun Ul => v6c (r.1, q', Ul)
def v6 (p : List Bits × Bits) : Bits :=
  (parseReq (gB p.1 1)).elim (haltWith []) fun q => v6b ((p.1, q.1, q.2.2.2), p.2)
theorem v0_poly : ComputableInPolyTime v0 EIn encBits := by unfold v0; fun_prop
theorem v1_poly : ComputableInPolyTime v1 EIn encBits := by unfold v1; fun_prop
theorem v2_poly : ComputableInPolyTime v2 EIn encBits := by unfold v2; fun_prop
theorem v3_poly : ComputableInPolyTime v3 EIn encBits := by unfold v3; fun_prop
theorem v4_poly : ComputableInPolyTime v4 EIn encBits := by unfold v4; fun_prop
theorem v5_poly : ComputableInPolyTime v5 EIn encBits := by unfold v5; fun_prop
theorem v6c_poly : ComputableInPolyTime v6c
    (encPair (encPair EB (encPair EU ELI)) (encPair ELI ELI)) encBits := by unfold v6c; fun_prop
theorem v6b_poly : ComputableInPolyTime v6b (encPair (encPair EB (encPair EU ELI)) encBits) encBits := by
  have := v6c_poly
  unfold v6b; fun_prop
theorem v6_poly : ComputableInPolyTime v6 EIn encBits := by
  have := v6b_poly
  unfold v6; fun_prop
def stepVB (p : List Bits × Bits) : Bits :=
  if (gB p.1 0).length == 0 then v0 p else
  if (gB p.1 0).length == 1 then v1 p else
  if (gB p.1 0).length == 2 then v2 p else
  if (gB p.1 0).length == 3 then v3 p else
  if (gB p.1 0).length == 4 then v4 p else
  if (gB p.1 0).length == 5 then v5 p else
  if (gB p.1 0).length == 6 then v6 p else haltWith []
def stepVM (p : List Bits × Bits) : Bits :=
  match (gB p.1 0).length with
  | 0 => v0 p | 1 => v1 p | 2 => v2 p | 3 => v3 p | 4 => v4 p | 5 => v5 p | 6 => v6 p
  | _ => haltWith []
theorem stepVB_eq_M (p : List Bits × Bits) : stepVB p = stepVM p := by
  unfold stepVB stepVM
  generalize (gB p.1 0).length = k
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> rfl
theorem stepV_eq (st : List Bits) (res : Bits) : stepV st res = stepVB (st, res) := by
  rw [stepVB_eq_M]
  unfold stepV stepVM
  generalize (gB st 0).length = k
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · show _ = v0 (st, res)
    simp only [v0]
    rcases parseReq res with _ | ⟨n, b, u, z⟩ <;> rfl
  · show _ = v1 (st, res)
    simp only [v1]
    rcases readNat res with _ | ⟨N, _ | ⟨c, r⟩⟩ <;> rfl
  · show _ = v2 (st, res)
    simp only [v2]
    rcases parseReq (gB st 1) with _ | ⟨n, b, u, z⟩ <;> rfl
  · show _ = v3 (st, res)
    simp only [v3]
    rcases parseReq (gB st 1) with _ | ⟨n, b, u, z⟩ <;> rfl
  · show _ = v4 (st, res)
    simp only [v4]
    rcases parseReq (gB st 1) with _ | ⟨n, b, u, z⟩
    · rfl
    · simp only [Option.elim, beq_iff_eq]
  · show _ = v5 (st, res)
    simp only [v5]
    rcases decRandomL (gB st 2).length res with _ | ⟨Hl, Ul⟩
    · rfl
    · simp only [Option.elim]
      rcases st with _ | ⟨a, st⟩
      · rfl
      · simp [List.concat_eq_append, List.take_succ_cons, encNat_eq]
  · show _ = v6 (st, res)
    simp only [v6, v6b, v6c]
    rcases parseReq (gB st 1) with _ | ⟨n, b, u, z⟩
    · rfl
    simp only [Option.elim]
    rcases decVecL (gB st 2).length res with _ | q <;>
    rcases readInts (gB st 6) with _ | Ul
    · rfl
    · rfl
    · rfl
    simp only [Option.elim]
    rcases screenL n z (projectL n (mulVecL (gB st 2).length Ul q)) with _ | a <;> rfl
  · rfl
theorem stepVB_poly : ComputableInPolyTime stepVB EIn encBits := by
  have := v0_poly; have := v1_poly; have := v2_poly; have := v3_poly; have := v4_poly
  have := v5_poly; have := v6_poly
  unfold stepVB
  fun_prop
theorem ctrlV_poly' : ComputableInPolyTime ctrlV encBits encBits := by
  unfold ctrlV
  apply mkCtrl_poly
  have e : (fun p : List Bits × Bits => stepV p.1 p.2) = stepVB := funext fun p => stepV_eq p.1 p.2
  rw [e]; exact stepVB_poly
end ZLIPPadding.Padding.ZL.PT
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL.PT
open ZLIPPadding.Padding ZLIPPadding.Padding.ZL
open Turing.MultiTapeTM (ComputableInPolyTime encPair encList encBits encUnary encIntBin encOption encBool)
abbrev EUpd := encList (encPair EU encBits)
def selU (upd : List (ℕ × Bits)) (i : ℕ) (d : Bits) : Bits :=
  (upd.find? fun e => decide (e.1 = i)).elim d Prod.snd
def setBSB (st : List Bits) (ph : ℕ) (upd : List (ℕ × Bits)) : List Bits :=
  (List.range 11).map fun i => if decide (i = 0) then unaryB ph else selU upd i (gB st i)
theorem setBS_eq (st : List Bits) (ph : ℕ) (upd : List (ℕ × Bits)) :
    setBS st ph upd = setBSB st ph upd := by
  have hmg : ∀ (o : Option (ℕ × Bits)) (d : Bits), (o.map Prod.snd).getD d = o.elim d Prod.snd := by
    intro o d; cases o <;> rfl
  unfold setBS setBSB selU
  simp only [hmg, decide_eq_true_eq]
theorem setBS_poly : ComputableInPolyTime
    (fun p : List Bits × ℕ × List (ℕ × Bits) => setBS p.1 p.2.1 p.2.2)
    (encPair EB (encPair EU EUpd)) EB := by
  simp only [setBS_eq]
  unfold setBSB selU
  fun_prop
@[fun_prop] theorem setBS_poly' {α : Type} {input : α ↪ List Bool} {st : α → List Bits} {ph : α → ℕ}
    {upd : α → List (ℕ × Bits)}
    (hst : ComputableInPolyTime st input EB) (hph : ComputableInPolyTime ph input EU)
    (hupd : ComputableInPolyTime upd input EUpd) :
    ComputableInPolyTime (fun x => setBS (st x) (ph x) (upd x)) input EB := by
  have h := setBS_poly.comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hst
    (Turing.MultiTapeTM.ComputableInPolyTime.prod hph hupd))
  exact h
section
variable (sampler : Bool)
def startAttemptB (p : List Bits × List ℤ × ℕ) : Bits :=
  (parseReq (gB p.1 1)).elim (haltWith []) fun q =>
    if decide ((gB p.1 3).length - 3 ≤ p.2.2) then haltWith [] else
      if sampler then emit .coin (setBS p.1 8 [] ++ [encInts p.2.1, unaryB p.2.2, []]) []
      else haltWith []
theorem startAttempt_eq (st : List Bits) (Al : List ℤ) (k : ℕ) :
    startAttempt sampler st Al k = startAttemptB sampler (st, Al, k) := by
  unfold startAttempt startAttemptB
  rcases parseReq (gB st 1) with _ | ⟨n, b, u, z⟩
  · rfl
  · simp only [Option.elim, decide_eq_true_eq]
theorem startAttempt_poly : ComputableInPolyTime
    (fun p : List Bits × List ℤ × ℕ => startAttempt sampler p.1 p.2.1 p.2.2)
    (encPair EB (encPair ELI EU)) encBits := by
  simp only [startAttempt_eq]
  unfold startAttemptB
  fun_prop
@[fun_prop] theorem startAttempt_poly' {α : Type} {input : α ↪ List Bool} {st : α → List Bits}
    {Al : α → List ℤ} {k : α → ℕ}
    (hst : ComputableInPolyTime st input EB) (hA : ComputableInPolyTime Al input ELI)
    (hk : ComputableInPolyTime k input EU) :
    ComputableInPolyTime (fun x => startAttempt sampler (st x) (Al x) (k x)) input encBits := by
  have h := (startAttempt_poly sampler).comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hst
    (Turing.MultiTapeTM.ComputableInPolyTime.prod hA hk))
  exact h
def finishBSB (st : List Bits) : Bits :=
  (parseReq (gB st 1)).elim (haltWith []) fun q =>
    (finishL q.1 q.2.2.2 ((decBlobs (gB st 6)).map decOptL)).elim (haltWith []) fun Al =>
      if sampler then startAttempt sampler st Al 0 else haltWith (encInts Al)
theorem finishBS_eq (st : List Bits) : finishBS sampler st = finishBSB sampler st := by
  unfold finishBS finishBSB
  rcases parseReq (gB st 1) with _ | ⟨n, b, u, z⟩
  · rfl
  · simp only [Option.elim]
    rcases finishL n z ((decBlobs (gB st 6)).map decOptL) with _ | Al <;> rfl
theorem finishBS_poly : ComputableInPolyTime (finishBS sampler) EB encBits := by
  have e : finishBS sampler = finishBSB sampler := funext (finishBS_eq sampler)
  rw [e]; unfold finishBSB
  fun_prop
attribute [fun_prop] finishBS_poly
def startRoundB (p : List Bits × ℕ) : Bits :=
  (parseReq (gB p.1 1)).elim (haltWith []) fun q =>
    if decide (basisRounds q.1 (gB p.1 3).length (gB p.1 4).length ≤ p.2) then
      finishBS sampler (setBS p.1 5 [(5, unaryB p.2)])
    else emit .callR (setBS p.1 5 [(5, unaryB p.2)]) (reqL q.1 (32 * q.1) q.2.2.2)
theorem startRound_eq (st : List Bits) (j : ℕ) :
    startRound sampler st j = startRoundB sampler (st, j) := by
  unfold startRound startRoundB
  rcases parseReq (gB st 1) with _ | ⟨n, b, u, z⟩
  · rfl
  · simp only [Option.elim, decide_eq_true_eq]
theorem startRound_poly : ComputableInPolyTime
    (fun p : List Bits × ℕ => startRound sampler p.1 p.2) (encPair EB EU) encBits := by
  simp only [startRound_eq]
  unfold startRoundB
  fun_prop
@[fun_prop] theorem startRound_poly' {α : Type} {input : α ↪ List Bool} {st : α → List Bits}
    {j : α → ℕ}
    (hst : ComputableInPolyTime st input EB) (hj : ComputableInPolyTime j input EU) :
    ComputableInPolyTime (fun x => startRound sampler (st x) (j x)) input encBits := by
  have h := (startRound_poly sampler).comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hst hj)
  exact h
theorem recordRound_poly : ComputableInPolyTime
    (fun p : List Bits × Option (List ℤ) => recordRound sampler p.1 p.2) (encPair EB EOL) encBits := by
  unfold recordRound
  have e : ∀ w : Bits, frame w = Turing.MultiTapeTM.frame w := fun _ => rfl
  simp only [e]
  have := Turing.MultiTapeTM.ComputableInPolyTime.frame
  fun_prop
@[fun_prop] theorem recordRound_poly' {α : Type} {input : α ↪ List Bool} {st : α → List Bits}
    {o : α → Option (List ℤ)}
    (hst : ComputableInPolyTime st input EB) (ho : ComputableInPolyTime o input EOL) :
    ComputableInPolyTime (fun x => recordRound sampler (st x) (o x)) input encBits := by
  have h := (recordRound_poly sampler).comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hst ho)
  exact h
def startInnerB (p : List Bits × ℕ) : Bits :=
  (parseReq (gB p.1 1)).elim (haltWith []) fun q =>
    if decide (trialsB q.1 (gB p.1 2).length (gB p.1 3).length (gB p.1 4).length ≤ p.2) then
      recordRound sampler p.1 none
    else (readInts (gB p.1 7)).elim (haltWith []) fun H'l =>
      emit .callR (setBS p.1 6 [(9, unaryB p.2)])
        (reqL (gB p.1 2).length (8 * (gB p.1 2).length) (padL q.1 (gB p.1 2).length H'l))
theorem startInner_eq (st : List Bits) (t : ℕ) :
    startInner sampler st t = startInnerB sampler (st, t) := by
  unfold startInner startInnerB
  rcases parseReq (gB st 1) with _ | ⟨n, b, u, z⟩
  · rfl
  · simp only [Option.elim, decide_eq_true_eq]
    split_ifs
    · rfl
    · rcases readInts (gB st 7) with _ | H <;> rfl
theorem startInner_poly : ComputableInPolyTime
    (fun p : List Bits × ℕ => startInner sampler p.1 p.2) (encPair EB EU) encBits := by
  simp only [startInner_eq]
  unfold startInnerB
  fun_prop
@[fun_prop] theorem startInner_poly' {α : Type} {input : α ↪ List Bool} {st : α → List Bits}
    {t : α → ℕ}
    (hst : ComputableInPolyTime st input EB) (ht : ComputableInPolyTime t input EU) :
    ComputableInPolyTime (fun x => startInner sampler (st x) (t x)) input encBits := by
  have h := (startInner_poly sampler).comp' (Turing.MultiTapeTM.ComputableInPolyTime.prod hst ht)
  exact h
end
end ZLIPPadding.Padding.ZL.PT
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ZLIPPadding.Padding.ZL.PT
open ZLIPPadding.Padding ZLIPPadding.Padding.ZL
open Turing.MultiTapeTM (ComputableInPolyTime encPair encList encBits encUnary encIntBin encOption encBool)
section
variable (sampler : Bool)
def b4 (p : List Bits × Bits) : Bits :=
  startRound sampler [unaryB 4, gB p.1 1, gB p.1 2, gB p.1 3, p.2, [], []] 0
def b5 (p : List Bits × Bits) : Bits :=
  (parseReq (gB p.1 1)).elim (haltWith []) fun q =>
    (decRandomL q.1 p.2).elim (recordRound sampler p.1 none) fun hu =>
      startInner sampler (setBS p.1 6 [(7, encInts hu.1), (8, encInts hu.2)]) 0
def b6 (p : List Bits × Bits) : Bits :=
  (decRandomL (gB p.1 2).length p.2).elim (startInner sampler p.1 ((gB p.1 9).length + 1)) fun hu =>
    emit .query (setBS p.1 7 [(10, encInts hu.2)]) (zNat (gB p.1 2).length ++ encInts hu.1)
def SI (st : List Bits) : Bits := startInner sampler st ((gB st 9).length + 1)
def b7e (r : (List Bits × ℕ) × List ℤ × List ℤ × List ℤ × List ℤ) : Bits :=
  (screenL r.1.2 r.2.2.2.1 (projectL r.1.2 (mulVecL (gB r.1.1 2).length r.2.2.1 r.2.1))).elim
    (SI sampler r.1.1) fun a => recordRound sampler r.1.1 (some (mulVecL r.1.2 r.2.2.2.2 a))
def b7d (r : (List Bits × ℕ) × List ℤ × List ℤ × List ℤ) : Bits :=
  (readInts (gB r.1.1 8)).elim (SI sampler r.1.1) fun U'l =>
    b7e sampler (r.1, r.2.1, r.2.2.1, r.2.2.2, U'l)
def b7c (r : (List Bits × ℕ) × List ℤ × List ℤ) : Bits :=
  (readInts (gB r.1.1 7)).elim (SI sampler r.1.1) fun H'l => b7d sampler (r.1, r.2.1, r.2.2, H'l)
def b7b (r : (List Bits × ℕ) × List ℤ) : Bits :=
  (readInts (gB r.1.1 10)).elim (SI sampler r.1.1) fun Ul => b7c sampler (r.1, r.2, Ul)
def b7a (r : (List Bits × ℕ) × Bits) : Bits :=
  (decVecL (gB r.1.1 2).length r.2).elim (SI sampler r.1.1) fun q' => b7b sampler (r.1, q')
def b7 (p : List Bits × Bits) : Bits :=
  (parseReq (gB p.1 1)).elim (haltWith []) fun q => b7a sampler ((p.1, q.1), p.2)
def b8b (r : ((List Bits × Bits) × ℕ) × List ℤ) : Bits :=
    if decide ((gB r.1.1.1 13 ++ r.1.1.2).length < Nat.log 2 (2 * r.1.2 - 1) + 1) then
      emit .coin (r.1.1.1.take 13 ++ [gB r.1.1.1 13 ++ r.1.1.2]) []
    else if decide (Turing.MultiTapeTM.ofBits (gB r.1.1.1 13 ++ r.1.1.2) < 2 * r.1.2) then
      haltWith (encInts (basisUnitL r.1.2 r.2
        (min (2 * r.1.2) (Turing.MultiTapeTM.ofBits (gB r.1.1.1 13 ++ r.1.1.2)))))
    else startAttempt sampler r.1.1.1 r.2 ((gB r.1.1.1 12).length + 1)
def b8a (r : (List Bits × Bits) × ℕ) : Bits :=
  (readInts (gB r.1.1 11)).elim (haltWith []) fun Al => b8b sampler (r, Al)
def b8 (p : List Bits × Bits) : Bits :=
  (parseReq (gB p.1 1)).elim (haltWith []) fun q => b8a sampler (p, q.1)
theorem b4_poly : ComputableInPolyTime (b4 sampler) EIn encBits := by unfold b4; fun_prop
theorem b5_poly : ComputableInPolyTime (b5 sampler) EIn encBits := by unfold b5; fun_prop
theorem b6_poly : ComputableInPolyTime (b6 sampler) EIn encBits := by unfold b6; fun_prop
theorem SI_poly : ComputableInPolyTime (SI sampler) EB encBits := by unfold SI; fun_prop
attribute [fun_prop] SI_poly
theorem b7e_poly : ComputableInPolyTime (b7e sampler)
    (encPair (encPair EB EU) (encPair ELI (encPair ELI (encPair ELI ELI)))) encBits := by
  unfold b7e; fun_prop
theorem b7d_poly : ComputableInPolyTime (b7d sampler)
    (encPair (encPair EB EU) (encPair ELI (encPair ELI ELI))) encBits := by
  have := b7e_poly sampler; unfold b7d; fun_prop
theorem b7c_poly : ComputableInPolyTime (b7c sampler)
    (encPair (encPair EB EU) (encPair ELI ELI)) encBits := by
  have := b7d_poly sampler; unfold b7c; fun_prop
theorem b7b_poly : ComputableInPolyTime (b7b sampler) (encPair (encPair EB EU) ELI) encBits := by
  have := b7c_poly sampler; unfold b7b; fun_prop
theorem b7a_poly : ComputableInPolyTime (b7a sampler) (encPair (encPair EB EU) encBits) encBits := by
  have := b7b_poly sampler; unfold b7a; fun_prop
theorem b7_poly : ComputableInPolyTime (b7 sampler) EIn encBits := by
  have := b7a_poly sampler; unfold b7; fun_prop
theorem b8b_poly : ComputableInPolyTime (b8b sampler) (encPair (encPair EIn EU) ELI) encBits := by
  unfold b8b
  have hlog : ComputableInPolyTime (fun n : ℕ => Nat.log 2 n) EN EU :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_log_two
  have := Turing.MultiTapeTM.ComputableInPolyTime.bitsToNat
  fun_prop
theorem b8a_poly : ComputableInPolyTime (b8a sampler) (encPair EIn EU) encBits := by
  have := b8b_poly sampler; unfold b8a; fun_prop
theorem b8_poly : ComputableInPolyTime (b8 sampler) EIn encBits := by
  have := b8a_poly sampler; unfold b8; fun_prop
def stepBSB (p : List Bits × Bits) : Bits :=
  if (gB p.1 0).length == 0 then v0 p else
  if (gB p.1 0).length == 1 then v1 p else
  if (gB p.1 0).length == 2 then v2 p else
  if (gB p.1 0).length == 3 then v3 p else
  if (gB p.1 0).length == 4 then b4 sampler p else
  if (gB p.1 0).length == 5 then b5 sampler p else
  if (gB p.1 0).length == 6 then b6 sampler p else
  if (gB p.1 0).length == 7 then b7 sampler p else
  if (gB p.1 0).length == 8 then b8 sampler p else haltWith []
def stepBSM (p : List Bits × Bits) : Bits :=
  match (gB p.1 0).length with
  | 0 => v0 p | 1 => v1 p | 2 => v2 p | 3 => v3 p | 4 => b4 sampler p | 5 => b5 sampler p
  | 6 => b6 sampler p | 7 => b7 sampler p | 8 => b8 sampler p
  | _ => haltWith []
theorem stepBSB_eq_M (p : List Bits × Bits) : stepBSB sampler p = stepBSM sampler p := by
  unfold stepBSB stepBSM
  generalize (gB p.1 0).length = k
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> rfl
theorem stepBS_eq (st : List Bits) (res : Bits) : stepBS sampler st res = stepBSB sampler (st, res) := by
  rw [stepBSB_eq_M]
  unfold stepBS stepBSM
  generalize (gB st 0).length = k
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · show _ = v0 (st, res)
    simp only [v0]
    rcases parseReq res with _ | ⟨n, b, u, z⟩ <;> rfl
  · show _ = v1 (st, res)
    simp only [v1]
    rcases readNat res with _ | ⟨N, _ | ⟨c, r⟩⟩ <;> rfl
  · show _ = v2 (st, res)
    simp only [v2]
    rcases parseReq (gB st 1) with _ | ⟨n, b, u, z⟩ <;> rfl
  · show _ = v3 (st, res)
    simp only [v3]
    rcases parseReq (gB st 1) with _ | ⟨n, b, u, z⟩ <;> rfl
  · rfl
  · show _ = b5 sampler (st, res)
    simp only [b5]
    rcases parseReq (gB st 1) with _ | ⟨n, b, u, z⟩
    · rfl
    simp only [Option.elim]
    rcases decRandomL n res with _ | ⟨H, U⟩ <;> rfl
  · show _ = b6 sampler (st, res)
    simp only [b6]
    rcases decRandomL (gB st 2).length res with _ | ⟨H, U⟩ <;> rfl
  · show _ = b7 sampler (st, res)
    simp only [b7, b7a, b7b, b7c, b7d, b7e, SI]
    rcases parseReq (gB st 1) with _ | ⟨n, b, u, z⟩
    · rfl
    simp only [Option.elim]
    rcases decVecL (gB st 2).length res with _ | q <;>
    rcases readInts (gB st 10) with _ | Ul <;>
    rcases readInts (gB st 7) with _ | H <;>
    rcases readInts (gB st 8) with _ | U' <;> try rfl
    simp only [Option.elim]
    rcases screenL n H (projectL n (mulVecL (gB st 2).length Ul q)) with _ | a <;> rfl
  · show _ = b8 sampler (st, res)
    simp only [b8, b8a, b8b]
    rcases parseReq (gB st 1) with _ | ⟨n, b, u, z⟩ <;>
    rcases readInts (gB st 11) with _ | Al <;> try rfl
    simp only [Option.elim, decide_eq_true_eq, binVal_eq, Nat.log2_eq_log_two]
    split_ifs with h1 h2 <;> try rfl
    rw [min_eq_right (le_of_lt h2)]
  · rfl
theorem stepBSB_poly : ComputableInPolyTime (stepBSB sampler) EIn encBits := by
  have := v0_poly; have := v1_poly; have := v2_poly; have := v3_poly
  have := b4_poly sampler; have := b5_poly sampler; have := b6_poly sampler
  have := b7_poly sampler; have := b8_poly sampler
  unfold stepBSB
  fun_prop
end
theorem ctrlB_poly' : ComputableInPolyTime ctrlB encBits encBits := by
  unfold ctrlB
  apply mkCtrl_poly
  have e : (fun p : List Bits × Bits => stepBS false p.1 p.2) = stepBSB false :=
    funext fun p => stepBS_eq false p.1 p.2
  rw [e]; exact stepBSB_poly false
theorem ctrlS_poly' : ComputableInPolyTime ctrlS encBits encBits := by
  unfold ctrlS
  apply mkCtrl_poly
  have e : (fun p : List Bits × Bits => stepBS true p.1 p.2) = stepBSB true :=
    funext fun p => stepBS_eq true p.1 p.2
  rw [e]; exact stepBSB_poly true
end ZLIPPadding.Padding.ZL.PT
end
section
namespace ZLIPPadding.Padding.ZL
theorem ctrlV_poly : Turing.MultiTapeTM.ComputableInPolyTime ctrlV
    Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := PT.ctrlV_poly'
theorem ctrlB_poly : Turing.MultiTapeTM.ComputableInPolyTime ctrlB
    Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := PT.ctrlB_poly'
theorem ctrlS_poly : Turing.MultiTapeTM.ComputableInPolyTime ctrlS
    Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := PT.ctrlS_poly'
end ZLIPPadding.Padding.ZL
end


