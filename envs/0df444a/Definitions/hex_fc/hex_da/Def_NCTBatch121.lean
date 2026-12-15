-- Prove2me | Definitions.hex_fc.hex_da.Def_NCTBatch121
-- name    : NCTBatch121
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:28:04.943823+00:00
-- url     : https://prove2.me/theorems/fcda5518-2b6d-57b7-ba0f-f3b61cd818f3
-- title:
--   Evaluation of a routed gate over a finite field
-- statement:
--   The evaluation map reads the field inputs of the selected gate and applies its operation. Padding makes the circuit size exact while preserving the computed output.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/SAT/GatePaddingExact.lean
--   Companion modules in the same revision include MIPRE.Foundations.CL.DetypingCompleteSupport, MIPRE.Foundations.CL.DetypingProgCall, MIPRE.Foundations.CL.DetypingProgParse, MIPRE.Foundations.SAT.GateFieldEval.

import Definitions.hex_05.hex_85.Def_NCTBatch106
import Definitions.hex_7b.hex_30.Def_NCTSof12
import Definitions.hex_13.hex_38.Def_NCTSof03
import Definitions.hex_7b.hex_65.Def_NCTBatch086
import Definitions.hex_f3.hex_79.Def_NCTBatch054
import Definitions.hex_15.hex_2e.Def_NCTBatch080
import Definitions.hex_6e.hex_54.Def_NCTBatch083
import Definitions.hex_38.hex_95.Def_NCTBatch091

/- MIPRE.Foundations.CL.DetypingCompleteSupport -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The common measurement rule and support of detyping

Both players use one decoder of graph views. It agrees with their own type
selector on sampled questions, and otherwise selects a deterministic fallback.
This is the player-independent rule in `types.tex`, `lem:detyping-verifiers`.
-/

noncomputable section

namespace MIPRE.CL.Detyping

open Finset Classical

variable {T ι : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false

/-- The common decoder recognizes either player's full valid graph view. -/
def decodeView (E : T → T → Prop) [DecidableRel E]
    (g : Graph.Coord T → ZMod 2) : Option (Bool × T) :=
  if h : ∃ u, g = view E false u then some (false, h.choose)
  else if h : ∃ u, g = view E true u then some (true, h.choose)
  else none

/-- Graph views uniquely determine the type within either pattern family. -/
theorem view_injective (E : T → T → Prop) [DecidableRel E] (w : Bool) :
    Function.Injective (view E w) := by
  intro u v h
  have hs := congrArg (select E w) h
  simpa only [select_view, Option.some.injEq] using hs

/-- The common decoder recognizes every valid question with its original tag. -/
theorem decodeView_view (E : T → T → Prop) [DecidableRel E] (w : Bool) (u : T) :
    decodeView E (view E w u) = some (w, u) := by
  cases w
  · have h : ∃ v, view E false u = view E false v := ⟨u, rfl⟩
    simp only [decodeView, dif_pos h]
    rw [← view_injective E false h.choose_spec]
  · have h : ¬∃ v, view E true u = view E false v := by
      rintro ⟨v, hv⟩
      exact view_disjoint E v u hv.symm
    have h' : ∃ v, view E true u = view E true v := ⟨u, rfl⟩
    simp only [decodeView, dif_neg h, dif_pos h']
    rw [← view_injective E true h'.choose_spec]

/-- The graph sampler always erases the other player's vertex block. -/
theorem graph_output_opposite_vertex (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (g : Graph.Coord T → ZMod 2) (u : T) :
    (Graph.presentation E w).eval g (!w, (false, u)) = 0 := by
  rw [Graph.presentation_eval]
  simp only [Pi.add_apply, proj_apply, Graph.mem_own, Bool.not_eq_self, if_false, zero_add]
  unfold Graph.mask
  cases Graph.decode E (fun p => g (w, p)) <;> simp

/-- A sampled graph view cannot be a valid view of the opposite player. -/
theorem graph_output_ne_opposite_view (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (g : Graph.Coord T → ZMod 2) (u : T) :
    (Graph.presentation E w).eval g ≠ view E (!w) u := by
  intro h
  have hh := congrFun h (!w, (false, u))
  rw [graph_output_opposite_vertex] at hh
  simp [view, Graph.encode] at hh

/-- On a sampled graph view, the common decoder is exactly the local selector. -/
theorem decodeView_output (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (g : Graph.Coord T → ZMod 2) :
    decodeView E ((Graph.presentation E w).eval g) = (select E w g).map (w, ·) := by
  cases hs : select E w g with
  | some u => rw [graph_output_of_select E w g hs, decodeView_view]; rfl
  | none =>
    have hown : ¬∃ u, (Graph.presentation E w).eval g = view E w u := by
      rintro ⟨u, hu⟩
      have hh := congrArg (select E w) hu
      rw [select_output, select_view, hs] at hh
      cases hh
    have hopp : ¬∃ u, (Graph.presentation E w).eval g = view E (!w) u := by
      rintro ⟨u, hu⟩
      exact graph_output_ne_opposite_view E w g u hu
    cases w <;> simp only [Bool.not_false, Bool.not_true] at hopp <;>
      simp [decodeView, hown, hopp]

/-- Decode a full question, retaining its content register. -/
def decodeQuestion (E : T → T → Prop) [DecidableRel E] (q : Coord T ι → ZMod 2) :
    Option (Bool × Question T ι) :=
  (decodeView E (pull .inl q)).map fun wu => (wu.1, wu.2, pull .inr q)

/-- A fixed embedded typed question is decoded exactly. -/
theorem decodeQuestion_question (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (q : Question T ι) : decodeQuestion E (question E w q) = some (w, q) := by
  change (decodeView E (view E w q.1)).map _ = _
  rw [decodeView_view]
  rfl

/-- On samples the decoder selects the original typed content, or the trivial branch. -/
theorem decodeQuestion_output {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (P : T → CLFun (ZMod 2) ι ℓ) (hP : ∀ t, (P t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (g : Graph.Coord T → ZMod 2) (v : ι → ZMod 2) :
    decodeQuestion E ((presentation E w P).eval (Sum.elim g v)) =
      (select E w g).map (fun u => (w, u, (P u).eval v)) := by
  cases hs : select E w g with
  | some u =>
    rw [presentation_eval_valid E w P hP hℓ g v hs]
    exact decodeQuestion_question E w (u, (P u).eval v)
  | none =>
    rw [presentation_eval E w P hP hℓ]
    change (decodeView E ((Graph.presentation E w).eval g)).map _ = _
    rw [decodeView_output, hs]
    rfl

/-- Successful selection by both players identifies the common edge seed. -/
theorem selects_pairSeed (E : T → T → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → E v u) (g : Graph.Coord T → ZMod 2) {u v : T}
    (hu : select E false g = some u) (hv : select E true g = some v) :
    E u v ∧ g = Graph.pairSeed E (u, v) := by
  have hgu : Graph.localValid E false g := ⟨u, (select_eq_some_iff E false g u).mp hu⟩
  have hgv : Graph.localValid E true g := ⟨v, (select_eq_some_iff E true g v).mp hv⟩
  obtain ⟨uv, he, rfl⟩ := (Graph.localValid_both_iff E hE g).mp ⟨hgu, hgv⟩
  have hu' := (select_pairSeed E hE false uv he).symm.trans hu
  have hv' := (select_pairSeed E hE true uv he).symm.trans hv
  simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hu' hv'
  cases uv
  simp_all

end MIPRE.CL.Detyping

end
end

/- MIPRE.Foundations.CL.DetypingProgCall -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # A total query router with at most one sampler call

The preprocessing program either supplies a direct result, or an argument and
continuation context. Only the latter branch calls the supplied sampler. The
postprocessor is total on raw data, so malformed inputs preserve termination
whenever routing preserves the sampler index.
-/

namespace MIPRE.Cost

open PolyTimeFun

namespace Prog

def callWithContext (p : Prog) (post : PolyTimeFun (Data × Data) Data) : Prog :=
  .let_ fstProg (.let_ p
    (.let_ (.cons (callVar 2 sndProg) (.var 0)) post.code))

theorem callWithContext_closed {p : Prog} (hp : p.WellScoped 1)
    (post : PolyTimeFun (Data × Data) Data) : (callWithContext p post).WellScoped 1 := by
  refine ⟨fstProg_wellScoped, hp.mono (by omega) _, ?_⟩
  exact ⟨⟨callVar_wellScoped (by decide) sndProg_wellScoped, by simp [WellScoped]⟩,
    post.closed.mono (by omega) _⟩

theorem callWithContext_runs {p : Prog} (hp : p.WellScoped 1)
    (post : PolyTimeFun (Data × Data) Data) (a ctx r : Data) (time : ℕ)
    (hr : p.Runs a r time) :
    ∃ t, (callWithContext p post).Runs (.cons a ctx) (post (ctx, r)) t := by
  obtain ⟨tp, _, hpRun⟩ := post.computes (ctx, r)
  have ectx := callVar_eval (env := [r, a, Data.cons a ctx]) (i := 2)
    sndProg_wellScoped (by simp) (sndProg_runs a ctx)
  exact ⟨_, Eval.let_ (fstProg_runs a ctx)
    (Eval.let_ (Eval.append_of_wellScoped hr hp _)
      (Eval.let_ (Eval.cons ectx (Eval.var_of_get (i := 0) (by simp)))
        (Eval.append_of_wellScoped hpRun post.closed _)))⟩

def routeOneCall (route : PolyTimeFun Data (Bool × Data))
    (p : Prog) (post : PolyTimeFun (Data × Data) Data) : Prog :=
  .let_ route.code (.elim 0 .nil (.elim 0 (.var 1)
    (callVar 3 (callWithContext p post))))

theorem routeOneCall_closed (route : PolyTimeFun Data (Bool × Data))
    {p : Prog} (hp : p.WellScoped 1) (post : PolyTimeFun (Data × Data) Data) :
    (routeOneCall route p post).WellScoped 1 := by
  exact ⟨route.closed, by decide, trivial, by decide, by simp [WellScoped],
    callVar_wellScoped (by decide) (callWithContext_closed hp post)⟩

theorem routeOneCall_direct (route : PolyTimeFun Data (Bool × Data))
    (p : Prog) (post : PolyTimeFun (Data × Data) Data) (x r : Data)
    (h : route x = (false, r)) : ∃ t, (routeOneCall route p post).Runs x r t := by
  obtain ⟨t, _, hr⟩ := route.computes x
  rw [h] at hr
  exact ⟨_, Eval.let_ hr
    (Eval.elim_cons (i := 0) (a := Data.nil) (b := r) (by simp [encode, Data.ofBool])
      (Eval.elim_nil (i := 0) (by simp) (Eval.var_of_get (i := 1) (by simp))))⟩

theorem routeOneCall_indirect (route : PolyTimeFun Data (Bool × Data))
    {p : Prog} (hp : p.WellScoped 1) (post : PolyTimeFun (Data × Data) Data)
    (x a ctx r : Data) (time : ℕ) (h : route x = (true, .cons a ctx))
    (hr : p.Runs a r time) :
    ∃ t, (routeOneCall route p post).Runs x (post (ctx, r)) t := by
  obtain ⟨t, _, hroute⟩ := route.computes x
  rw [h] at hroute
  obtain ⟨tc, hc⟩ := callWithContext_runs hp post a ctx r time hr
  exact ⟨_, Eval.let_ hroute
    (Eval.elim_cons (i := 0) (a := Data.cons .nil .nil) (b := .cons a ctx)
      (by simp [encode, Data.ofBool])
      (Eval.elim_cons (i := 0) (a := Data.nil) (b := .nil) (by simp)
        (callVar_eval (i := 3) (callWithContext_closed hp post) (by simp) hc)))⟩

/-- Halting is preserved if each routed call retains the original index. -/
theorem routeOneCall_halts (route : PolyTimeFun Data (Bool × Data))
    {p : Prog} (hp : p.WellScoped 1) (post : PolyTimeFun (Data × Data) Data)
    (n : ℕ) (q : Data)
    (halts : ∀ d, Halts p (.cons (encode n) d))
    (preserves : ∀ a, route (.cons (encode n) q) = (true, a) →
      ∃ d ctx, a = .cons (.cons (encode n) d) ctx) :
    Halts (routeOneCall route p post) (.cons (encode n) q) := by
  cases h : route (.cons (encode n) q) with
  | mk call payload =>
    cases call with
    | false =>
      obtain ⟨t, hr⟩ := routeOneCall_direct route p post _ payload h
      exact ⟨payload, t, hr⟩
    | true =>
      obtain ⟨d, ctx, rfl⟩ := preserves payload h
      obtain ⟨r, time, hr⟩ := halts d
      obtain ⟨t, hout⟩ := routeOneCall_indirect route hp post _ _ ctx r time h hr
      exact ⟨_, t, hout⟩

end Prog
end MIPRE.Cost

end

/- MIPRE.Foundations.CL.DetypingProgParse -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Total parsing for the detyping sampler

Raw trees are converted to canonical bit strings and binary naturals before
the fixed finite graph computation. Every parser is an actual polynomial-time
ambient program, including on malformed encodings.
-/

namespace MIPRE.CL.Detyping.Program

open Cost Cost.PolyTimeFun Polynomial

def rawList : Data → List Data
  | .nil => []
  | .cons a b => a :: rawList b

theorem encode_rawList (d : Data) : encode (rawList d) = d := by
  induction d with
  | nil => rfl
  | cons a b iha ihb => simpa only [rawList, encode_list_cons, encode_data] using congrArg (Data.cons a) ihb

def rawTruth : Data → Bool
  | .nil => false
  | .cons _ _ => true

noncomputable def rawTruthProg : PolyTimeFun Data Bool where
  toFun := rawTruth
  code := .elim 0 .nil (.const (encode true))
  closed := by simp [Prog.WellScoped]
  timeBound := C 4
  computes d := by
    cases d with
    | nil => exact ⟨2, by simp, Eval.elim_nil (by simp) (Eval.nil _)⟩
    | cons a b => exact ⟨4, by simp, Eval.elim_cons (a := a) (b := b) (by simp) (Eval.const _ _)⟩

noncomputable def readBits : PolyTimeFun Data BitStr :=
  (map rawTruthProg).comp (ofEncodeEq rawList encode_rawList)

theorem readBits_encode (l : BitStr) : readBits (encode l) = l := by
  change (rawList (encode l)).map rawTruth = l
  induction l with
  | nil => rfl
  | cons b l ih =>
    change rawTruth (Data.ofBool b) :: (rawList (encode l)).map rawTruth = b :: l
    rw [ih]
    cases b <;> rfl

noncomputable def readNat : PolyTimeFun Data ℕ := bitsValue.comp readBits

theorem readNat_encode (n : ℕ) : readNat (encode n) = n := by
  change bitsVal (readBits (encode n.bits)) = n
  rw [readBits_encode, bitsVal_bits]

theorem rawTruthProg_encode_bool (b : Bool) : rawTruthProg (encode b) = b := by cases b <;> rfl

noncomputable def encoded {α : Type*} [SizedEncoding α] : PolyTimeFun α Data :=
  ofEncodeEq encode (fun _ => rfl)

@[simp] theorem encoded_apply {α : Type*} [SizedEncoding α] (a : α) : encoded a = encode a := rfl

abbrev Parsed := Data × ℕ × Bool × ℕ × BitStr × BitStr

noncomputable def parse : PolyTimeFun Data Parsed :=
  let q := treeTail
  let q1 := treeTail.comp q
  let q2 := treeTail.comp q1
  let q3 := treeTail.comp q2
  treeHead.pair ((readNat.comp (treeHead.comp q)).pair
    ((rawTruthProg.comp (treeHead.comp q1)).pair
      ((readNat.comp (treeHead.comp q2)).pair
        ((readBits.comp (treeHead.comp q3)).pair (readBits.comp (treeTail.comp q3))))))

theorem parse_query (n : ℕ) (q : Sampler.Query) :
    parse (encode (n, q)) =
      (encode n, q.toTuple.1, q.toTuple.2.1.toBool, q.toTuple.2.2.1,
        q.toTuple.2.2.2.1, q.toTuple.2.2.2.2) := by
  change parse (.cons (encode n) (encode q.toTuple)) = _
  rcases q.toTuple with ⟨k, w, j, u, y⟩
  simp only [parse, pair_apply, comp_apply,
    encode_prod, treeHead_cons, treeTail_cons,
    readNat_encode, readBits_encode]
  cases w <;> rfl

instance vectorEncoding (d : ℕ) : SizedEncoding (Fin d → 𝔽₂) where
  encode v := encode (toBits v)
  decode d' := (decode d' : Option BitStr).map (ofBits d)
  decode_encode v := by simp [SizedEncoding.decode_encode]

/-- Reading a fixed number of graph bits is a finite collection of array reads. -/
noncomputable def readVector (d : ℕ) : PolyTimeFun BitStr (Fin d → 𝔽₂) :=
  PolyTimeFun.cast (listOf ((List.finRange d).map fun i => nthD false i.val)) (ofBits d) (by
    intro l
    change encode (toBits (ofBits d l)) =
      encode (listOf ((List.finRange d).map fun i => nthD false i.val) l)
    apply congrArg (encode : BitStr → Data)
    simp only [listOf_apply, List.map_map]
    change List.ofFn (fun i => decide (ofBits d l i = 1)) = _
    rw [List.ofFn_eq_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply, nthD_apply]
    change decide ((if l.getD i.val false then (1 : 𝔽₂) else 0) = 1) = _
    cases l.getD i.val false <;> decide)

@[simp] theorem readVector_apply (d : ℕ) (l : BitStr) : readVector d l = ofBits d l := rfl

end MIPRE.CL.Detyping.Program

end

/- MIPRE.Foundations.SAT.GateFieldEval -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-!
# Uniform field evaluation of a routed gate

Field elements are coefficient vectors modulo a supplied binary monic
polynomial. Gate indices stay binary, including on malformed inputs.
-/

namespace MIPRE.SAT.Circuit

open Cost LowDegree LowDegree.BinaryPolynomial

-- Retain concrete circuit-facing declarations for downstream compiled consumers.
/-- Circuit-facing zero coefficients, implemented by generic quotient arithmetic. -/
abbrev zeroBits := BinaryPolynomial.zeroBits
/-- Circuit-facing one coefficients, implemented by generic quotient arithmetic. -/
abbrev oneBits := BinaryPolynomial.oneBits
@[simp] theorem length_zeroBits (p : BitStr) : (zeroBits p).length = p.length :=
  BinaryPolynomial.length_zeroBits p
@[simp] theorem length_oneBits (p : BitStr) : (oneBits p).length = p.length :=
  BinaryPolynomial.length_oneBits p
@[simp] theorem evalBits_zeroBits {R : Type*} [CommRing R] (z : R) (p : BitStr) :
    BinaryPolynomial.evalBits z (zeroBits p) = 0 := BinaryPolynomial.evalBits_zeroBits z p
theorem evalBits_oneBits {R : Type*} [CommRing R] (z : R) (p : BitStr) (hp : p ≠ []) :
    BinaryPolynomial.evalBits z (oneBits p) = 1 := BinaryPolynomial.evalBits_oneBits z p hp
noncomputable abbrev zeroBitsProg : PolyTimeFun BitStr BitStr := BinaryPolynomial.zeroBitsProg
noncomputable abbrev oneBitsProg : PolyTimeFun BitStr BitStr := BinaryPolynomial.oneBitsProg
@[simp] theorem zeroBitsProg_apply (p : BitStr) : zeroBitsProg p = zeroBits p := rfl
@[simp] theorem oneBitsProg_apply (p : BitStr) : oneBitsProg p = oneBits p := rfl

variable {R : Type*} [CommRing R]

/-- Gate arithmetic on coefficient vectors. The input reader is supplied
separately so that the same arithmetic supports the routed copy links. -/
def gateBits (p : BitStr) (x : ℕ → BitStr) (w : List BitStr) : Gate → BitStr
  | .input i => x i
  | .const b => if b then oneBits p else zeroBits p
  | .and u v => mulReduce p (w.getD u []) (w.getD v [])
  | .or u v => xorBits (oneBits p)
      (mulReduce p (xorBits (oneBits p) (w.getD u []))
        (xorBits (oneBits p) (w.getD v [])))
  | .not u => xorBits (oneBits p) (w.getD u [])

/-- The corresponding field expression in characteristic two. -/
def gateValue (x w : ℕ → R) : Gate → R
  | .input i => x i
  | .const b => ofBool b
  | .and u v => w u * w v
  | .or u v => 1 + (1 + w u) * (1 + w v)
  | .not u => 1 + w u

theorem length_gateBits (p : BitStr) (x : ℕ → BitStr) (w : List BitStr) (g : Gate)
    (hx : ∀ i, g = .input i → (x i).length = p.length)
    (hw : ∀ j ∈ g.refs, (w.getD j []).length = p.length) :
    (gateBits p x w g).length = p.length := by
  cases g with
  | input i => exact hx i rfl
  | const b => cases b <;> simp [gateBits]
  | and u v => exact length_mulReduce p _ _ (hw u (by simp [Gate.refs]))
  | or u v =>
    have hu := hw u (by simp [Gate.refs])
    have ha : (xorBits (oneBits p) (w.getD u [])).length = p.length := by
      simp only [length_xorBits, length_oneBits, hu, min_self]
    simp only [gateBits, length_xorBits, length_oneBits, length_mulReduce p _ _ ha, min_self]
  | not u =>
    simp only [gateBits, length_xorBits, length_oneBits, hw u (by simp [Gate.refs]), min_self]

/-- Correctness of all five gate operations over every characteristic-two ring
containing a root of the supplied modulus. -/
theorem evalBits_gateBits [CharP R 2] (z : R) (p : BitStr) (hp : p ≠ [])
    (hroot : z ^ p.length = BinaryPolynomial.evalBits z p) (x : ℕ → BitStr) (w : List BitStr) (g : Gate)
    (hw : ∀ j ∈ g.refs, (w.getD j []).length = p.length) :
    BinaryPolynomial.evalBits z (gateBits p x w g) =
      gateValue (fun i => BinaryPolynomial.evalBits z (x i)) (fun j => BinaryPolynomial.evalBits z (w.getD j [])) g := by
  have h1 := evalBits_oneBits z p hp
  cases g with
  | input i => rfl
  | const b => cases b <;> simp [gateBits, gateValue, ofBool, h1]
  | and u v => exact evalBits_mulReduce z p _ _ (hw u (by simp [Gate.refs])) hroot
  | or u v =>
    have hu := hw u (by simp [Gate.refs])
    have hv := hw v (by simp [Gate.refs])
    have hlu : (xorBits (oneBits p) (w.getD u [])).length = p.length := by
      simp only [length_xorBits, length_oneBits, hu, min_self]
    have hlm := length_mulReduce p (xorBits (oneBits p) (w.getD u []))
      (xorBits (oneBits p) (w.getD v [])) hlu
    simp only [gateBits, gateValue]
    rw [evalBits_xor z _ _ (by simpa using hlm.symm),
      evalBits_mulReduce z p _ _ hlu hroot,
      evalBits_xor z _ _ (by simpa using hu.symm),
      evalBits_xor z _ _ (by simpa using hv.symm), h1]
  | not u =>
    simp only [gateBits, gateValue]
    rw [evalBits_xor z _ _ (by simpa using (hw u (by simp [Gate.refs])).symm), h1]

theorem gateValue_eq_eval_gateArith {F : Type*} [Field F] [CharP F 2]
    (C : Circuit) (k : ℕ) (g : Gate) (x w : ℕ → F) :
    gateValue (fun i => Sum.elim x w (C.inputRef k i)) w g =
      MvPolynomial.eval (Sum.elim x w) (C.gateArith k g) := by
  cases g <;> simp [gateValue, gateArith, CharTwo.sub_eq_add]

section Programs

open Cost.PolyTimeFun

/-- Modulus, external coordinates, gate coordinates, and preceding gate/value pairs. -/
abbrev FieldEnv := BitStr × List BitStr × List BitStr × List (Gate × BitStr)

def readInput (e : FieldEnv) (i : ℕ) : BitStr :=
  lastInputValue e.2.2.2 i (e.2.1.getD i [])

noncomputable def readInputProg : PolyTimeFun (FieldEnv × ℕ) BitStr :=
  lastInputValueProg.comp
    ((snd.pair ((ArrayProg.getD []).comp (snd.pair (fst.comp (snd.comp fst))))).pair
      ((snd.comp snd).comp (snd.comp fst)))

@[simp] theorem readInputProg_apply (e : FieldEnv) (i : ℕ) :
    readInputProg (e, i) = readInput e i := rfl

/-- Uniform polynomial-time field evaluation of one routed gate. -/
noncomputable def gateBitsProg : PolyTimeFun (FieldEnv × Gate) BitStr :=
  let p : PolyTimeFun FieldEnv BitStr := fst
  let w : PolyTimeFun FieldEnv (List BitStr) := fst.comp (snd.comp snd)
  let one := oneBitsProg.comp p
  let readW : PolyTimeFun (FieldEnv × ℕ) BitStr :=
    (ArrayProg.getD []).comp (snd.pair (w.comp fst))
  let a : PolyTimeFun (FieldEnv × (ℕ × ℕ)) BitStr := readW.comp (fst.pair (fst.comp snd))
  let b : PolyTimeFun (FieldEnv × (ℕ × ℕ)) BitStr := readW.comp (fst.pair (snd.comp snd))
  let both := mulReduceProg.comp ((p.comp fst).pair (a.pair b))
  let either := xorBitsProg.comp ((one.comp fst).pair
    (mulReduceProg.comp ((p.comp fst).pair
      ((xorBitsProg.comp ((one.comp fst).pair a)).pair
        (xorBitsProg.comp ((one.comp fst).pair b))))))
  congr (MIPRE.SAT.PolyTimeFun.casesGate readInputProg
    (ite snd (one.comp fst) (zeroBitsProg.comp (p.comp fst))) both either
    (xorBitsProg.comp ((one.comp fst).pair readW)))
    (fun eg => gateBits eg.1.1 (readInput eg.1) eg.1.2.2.1 eg.2) (by
      rintro ⟨e, g⟩
      cases g <;> rfl)

@[simp] theorem gateBitsProg_apply (e : FieldEnv) (g : Gate) :
    gateBitsProg (e, g) = gateBits e.1 (readInput e) e.2.2.1 g := rfl

end Programs

end MIPRE.SAT.Circuit

end

/- MIPRE.Foundations.SAT.GatePaddingExact -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Padding a circuit to an exact gate count

A circuit with at most `s` gates is padded to exactly `s` gates by copying gates
(`Circuit.padGates`); a larger one is replaced by a trivial circuit of `s` gates with the same
inputs, so that the gate count is `s` on every input (`Circuit.padTo`). On the circuits that fit,
padding preserves well-formedness, the function computed, the formula the circuit describes, and
the succinct description of a decider through three windows (`describesWindows_padTo`); the
padding is computed in polynomial time from the circuit and `s` in unary (`padToProg`). The
answer reduction's circuit function pads the window describer's circuits to its gate bound
(slice P4i).
-/

namespace MIPRE.SAT.Circuit

open Cost Cost.PolyTimeFun

/-- The trivial circuit on `i` inputs: one constant gate. -/
def trivial (i : ℕ) : Circuit := ⟨i, [Gate.const false]⟩

theorem wellFormed_trivial (i : ℕ) : (trivial i).WellFormed where
  refs_lt k h u hu := by
    simp only [trivial, List.length_singleton, Nat.lt_one_iff] at h
    subst h
    simp [trivial, Gate.refs] at hu
  inputs_lt j hj := by simp [trivial] at hj
  fanout_le u := by simp [fanout, trivial, Gate.refs]
  output_terminal := by simp [fanout, trivial, Gate.refs]
  nonempty := by simp [trivial]

/-- **A circuit padded to exactly `s` gates**: copying gates when it has at most `s`, else the
trivial circuit padded. -/
def padTo (C : Circuit) (s : ℕ) : Circuit :=
  if C.size ≤ s then padGates C (s - C.size) else padGates (trivial C.inputs) (s - 1)

@[simp] theorem padTo_inputs (C : Circuit) (s : ℕ) : (padTo C s).inputs = C.inputs := by
  unfold padTo; split_ifs <;> rfl

theorem padTo_size (C : Circuit) {s : ℕ} (hs : 1 ≤ s) : (padTo C s).size = s := by
  unfold padTo
  split_ifs with h
  · rw [padGates_size]; omega
  · rw [padGates_size]; simp [trivial, size]; omega

theorem wellFormed_padTo {C : Circuit} (hC : C.WellFormed) (s : ℕ) : (padTo C s).WellFormed := by
  unfold padTo
  split_ifs
  · exact wellFormed_padGates hC _
  · exact wellFormed_padGates (wellFormed_trivial _) _

theorem padTo_of_le (C : Circuit) {s : ℕ} (h : C.size ≤ s) : padTo C s = padGates C (s - C.size) :=
  ite_eq_left_iff.mpr fun h' => absurd h h'

theorem evalBits_padTo {C : Circuit} (hC : C.WellFormed) {s : ℕ} (h : C.size ≤ s)
    (l : List Bool) : (padTo C s).evalBits l = C.evalBits l := by
  rw [padTo_of_le C h, evalBits, evalBits, eval_padGates hC]

theorem formula6_padTo {C : Circuit} (hC : C.WellFormed) {s : ℕ} (h : C.size ≤ s)
    (ℓa ℓb ℓc r : ℕ) : (padTo C s).formula6 ℓa ℓb ℓc r = C.formula6 ℓa ℓb ℓc r := by
  ext c
  simp only [formula6, Set.mem_ofPred_eq, evalBits_padTo hC h]

/-- **Padding preserves a description through three windows.** -/
theorem describesWindows_padTo {C : Circuit} (hC : C.WellFormed) {s : ℕ} (h : C.size ≤ s)
    {ℓa ℓb ℓc r : ℕ} {D : Decider} {n : ℕ} {x y : Cost.BitStr} {T : ℕ}
    (hD : C.DescribesWindows ℓa ℓb ℓc r D n x y T) :
    (padTo C s).DescribesWindows ℓa ℓb ℓc r D n x y T := by
  unfold DescribesWindows at hD ⊢
  rw [formula6_padTo hC h]
  exact hD

/-- The trivial circuit, from the input count. -/
noncomputable def trivialProg : PolyTimeFun ℕ Circuit :=
  PolyTimeFun.cast ((PolyTimeFun.id ℕ).pair (const [Gate.const false])) trivial (fun _ => rfl)

@[simp] theorem trivialProg_apply (i : ℕ) : trivialProg i = trivial i := rfl

/-- **Exact padding in polynomial time**, from the circuit and `s` in unary. -/
noncomputable def padToProg : PolyTimeFun (Circuit × Unary) Circuit :=
  let gs : PolyTimeFun (Circuit × Unary) (List Gate) := snd.comp (partsProg.comp fst)
  ite (LowDegree.DegreeArithmetic.leUnaryProg.comp ((length.comp gs).pair snd))
    (padGatesProg.comp (fst.pair (drop.comp (snd.pair (length.comp gs)))))
    (padGatesProg.comp ((trivialProg.comp (fst.comp (partsProg.comp fst))).pair
      (tail.comp snd)))

@[simp] theorem padToProg_apply (C : Circuit) (u : Unary) : padToProg (C, u) = padTo C u.length := by
  by_cases h : C.gates.length ≤ u.length
  · have e : padToProg (C, u) = padGates C (u.length - C.gates.length) := by
      simp [padToProg, h, partsProg, ofEncodeEq_apply]
    rw [e, padTo_of_le C (by simpa [size] using h)]
    rfl
  · have e : padToProg (C, u) = padGates (trivial C.inputs) (u.length - 1) := by
      simp [padToProg, h, partsProg, ofEncodeEq_apply]
    rw [e, padTo, ite_eq_right_iff.mpr fun h' => absurd (by simpa [size] using h') h]

end MIPRE.SAT.Circuit

end


