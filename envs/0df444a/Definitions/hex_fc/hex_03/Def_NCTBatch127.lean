-- Prove2me | Definitions.hex_fc.hex_03.Def_NCTBatch127
-- name    : NCTBatch127
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:29:35.144665+00:00
-- url     : https://prove2.me/theorems/fc03a174-e860-502e-b18e-13ee8c1622b0
-- title:
--   Polynomial time program construction and oracularization
-- statement:
--   Bounded program constructors assemble the verifier routines from finite descriptions. In the value model, the oracularized game compares the joint answer and the answers obtained by separate queries.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/OracularValue.lean
--   Companion modules in the same revision include MIPRE.Foundations.CL.DetypingProgRoute, MIPRE.Foundations.CL.DetypingComplete, MIPRE.Foundations.CL.ProgBuild, MIPRE.Foundations.CL.DetypingProgBranches, MIPRE.Foundations.CL.DetypingDeciderRoute.

import Definitions.hex_fc.hex_da.Def_NCTBatch121
import Definitions.hex_f3.hex_79.Def_NCTBatch054
import Definitions.hex_7b.hex_65.Def_NCTBatch086
import Definitions.hex_3f.hex_38.Def_NCTBatch047
import Definitions.hex_05.hex_85.Def_NCTBatch106
import Definitions.hex_13.hex_38.Def_NCTSof03
import Definitions.hex_13.hex_79.Def_NCTSof13
import Definitions.hex_94.hex_2d.Def_NCTBatch125

/- MIPRE.Foundations.CL.DetypingProgRoute -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Executable routing of detyped queries

The fixed finite graph is compiled into a table. The variable content is
processed by list operations and at most one call to the original typed
sampler. Padding follows the supplied content vector, so malformed queries
never cause an unbounded dimension allocation.
-/

noncomputable section

namespace MIPRE.CL.Detyping.Program

open Cost Cost.PolyTimeFun

variable {T : Type*} [Fintype T] [DecidableEq T] [SizedEncoding T]

abbrev GraphArgs (T : Type*) [Fintype T] :=
  Bool × Bool × (Fin (graphDim T) → 𝔽₂) × (Fin (graphDim T) → 𝔽₂)
abbrev GraphResult := BitStr × BitStr × BitStr × Data

def graphResult (E : T → T → Prop) [DecidableRel E] (a : GraphArgs T) : GraphResult :=
  let g := pull graphEquiv.toEmbedding a.2.2.1
  let y := pull graphEquiv.toEmbedding a.2.2.2
  let L := Graph.presentation E a.1
  ((if a.2.1 then graphBits ((L.truncate 1).eval g) else graphBits (L.eval g)),
   graphBits (L.mapOfPrefix (if a.2.1 then 0 else 1) g y),
   indicatorBits ((L.factorOfPrefix (if a.2.1 then 0 else 1) g).map graphEquiv.toEmbedding),
   match select E a.1 g with
   | none => .nil
   | some t => .cons (encode t) .nil)

def graphAction (E : T → T → Prop) [DecidableRel E] : PolyTimeFun (GraphArgs T) GraphResult :=
  finiteFunction (graphResult E)

def pIndex : PolyTimeFun Parsed Data := fst
def pKind : PolyTimeFun Parsed ℕ := fst.comp snd
def pPlayer : PolyTimeFun Parsed Bool := fst.comp (snd.comp snd)
def pLevel : PolyTimeFun Parsed ℕ := fst.comp (snd.comp (snd.comp snd))
def pU : PolyTimeFun Parsed BitStr := fst.comp (snd.comp (snd.comp (snd.comp snd)))
def pY : PolyTimeFun Parsed BitStr := snd.comp (snd.comp (snd.comp (snd.comp snd)))

def graphArgs : PolyTimeFun Parsed (GraphArgs T) :=
  pPlayer.pair ((ap₂ SAT.ArrayProg.eqNat pLevel (const 1)).pair
    ((readVector (graphDim T)).comp pU |>.pair ((readVector (graphDim T)).comp pY)))

abbrev Context := Parsed × GraphResult

def content (g : ℕ) (u : BitStr) : BitStr := u.drop g
def pad (b : Bool) (u : BitStr) : BitStr := u.map (fun _ => b)
def directResult (u : BitStr) : Bool × Data := (false, encode u)
def withPrefix (preBits : BitStr) : Data := .cons .nil (encode preBits)
def callResult (arg ctx : Data) : Bool × Data := (true, .cons arg ctx)

def typedRequest (n typ : Data) (kind : ℕ) (w : Bool) (j : ℕ) (u y : BitStr) : Data :=
  .cons n (.cons typ (encode (kind, w, j, u, y)))

def routeResult (g : ℕ) (p : Parsed) (a : GraphResult) : Bool × Data :=
  let n := p.1
  let k := p.2.1
  let w := p.2.2.1
  let j := p.2.2.2.1
  let u := content g p.2.2.2.2.1
  let y := content g p.2.2.2.2.2
  let zeros := List.replicate g false
  let typ := treeHead a.2.2.2
  if k = 0 then callResult (.cons n .nil) .nil
  else if k = 1 then
    if j ≤ 2 then directResult (a.1 ++ pad false u)
    else if rawTruth a.2.2.2 then
      callResult (typedRequest n typ 1 w (j - 2) u []) (withPrefix a.1)
    else directResult (a.1 ++ pad false u)
  else if k = 2 then
    if j ≤ 2 then directResult (a.2.1 ++ pad false y)
    else if rawTruth a.2.2.2 then
      callResult (typedRequest n typ 2 w (j - 2) u y) (withPrefix zeros)
    else directResult (zeros ++ pad false y)
  else if k = 3 then
    if j ≤ 2 then directResult (a.2.2.1 ++ pad false u)
    else if rawTruth a.2.2.2 then
      callResult (typedRequest n typ 3 w (j - 2) u []) (withPrefix zeros)
    else directResult (zeros ++ pad (decide (j = 3)) u)
  else (false, .nil)

def directP (u : PolyTimeFun Context BitStr) : PolyTimeFun Context (Bool × Data) :=
  (const false).pair (encoded.comp u)

def callP (arg ctx : PolyTimeFun Context Data) : PolyTimeFun Context (Bool × Data) :=
  (const true).pair (ap₂ treePair arg ctx)

def prefixP (u : PolyTimeFun Context BitStr) : PolyTimeFun Context Data :=
  ap₂ treePair (const Data.nil) (encoded.comp u)

def routeParsed (g : ℕ) : PolyTimeFun Context (Bool × Data) :=
  let n := pIndex.comp fst
  let k := pKind.comp fst
  let w := pPlayer.comp fst
  let j := pLevel.comp fst
  let u := ap₂ drop (pU.comp fst) (const (unary g))
  let y := ap₂ drop (pY.comp fst) (const (unary g))
  let zeros := const (List.replicate g false)
  let zu := (map (const false)).comp u
  let zy := (map (const false)).comp y
  let marg := fst.comp snd
  let lin := fst.comp (snd.comp snd)
  let fac := fst.comp (snd.comp (snd.comp snd))
  let sel := snd.comp (snd.comp (snd.comp snd))
  let typ := treeHead.comp sel
  let chosen := rawTruthProg.comp sel
  let early := ap₂ leNat j (const 2)
  let r := ap₂ subUnary j (const (unary 2))
  let req := fun (kind : ℕ) (v : PolyTimeFun Context BitStr) =>
    ap₂ treePair n (ap₂ treePair typ
      (encoded.comp ((const kind).pair (w.pair (r.pair (u.pair v))))))
  ite (ap₂ SAT.ArrayProg.eqNat k (const 0))
    (callP (ap₂ treePair n (const Data.nil)) (const Data.nil))
    (ite (ap₂ SAT.ArrayProg.eqNat k (const 1))
      (ite early (directP (ap₂ append marg zu))
        (ite chosen (callP (req 1 (const [])) (prefixP marg)) (directP (ap₂ append marg zu))))
      (ite (ap₂ SAT.ArrayProg.eqNat k (const 2))
        (ite early (directP (ap₂ append lin zy))
          (ite chosen (callP (req 2 y) (prefixP zeros)) (directP (ap₂ append zeros zy))))
        (ite (ap₂ SAT.ArrayProg.eqNat k (const 3))
          (ite early (directP (ap₂ append fac zu))
            (ite chosen (callP (req 3 (const [])) (prefixP zeros))
              (directP (ap₂ append zeros
                (ite (ap₂ SAT.ArrayProg.eqNat j (const 3)) ((map (const true)).comp u) zu)))))
          (const (false, Data.nil)))))

theorem routeParsed_apply (g : ℕ) (p : Parsed) (a : GraphResult) :
    routeParsed g (p, a) = routeResult g p a := by
  have hf : (const false : PolyTimeFun Bool Bool).toFun = fun _ => false := rfl
  have ht : (const true : PolyTimeFun Bool Bool).toFun = fun _ => true := rfl
  simp only [routeParsed, routeResult, pIndex, pKind, pPlayer, pLevel, pU, pY,
    directP, callP, prefixP, directResult, callResult, typedRequest, withPrefix,
    ap₂_apply, PolyTimeFun.ite_apply, pair_apply, comp_apply, fst_apply, snd_apply, const_apply,
    treePair_apply, encoded_apply, SAT.ArrayProg.eqNat_apply, leNat_apply,
    subUnary_apply, drop_apply, length_unary, map_apply, append_apply,
    rawTruthProg, decide_eq_true_eq, content, pad, hf, ht]
  split_ifs <;> simp_all

def route (E : T → T → Prop) [DecidableRel E] : PolyTimeFun Data (Bool × Data) :=
  (routeParsed (graphDim T)).comp
    ((PolyTimeFun.id Parsed).pair ((graphAction E).comp graphArgs) |>.comp parse)

def post (g : ℕ) : PolyTimeFun (Data × Data) Data :=
  ite (rawTruthProg.comp fst)
    (encoded.comp (ap₂ append (readBits.comp (treeTail.comp fst)) (readBits.comp snd)))
    (encoded.comp (ap₂ addUnary (readNat.comp snd) (const (unary g))))

theorem post_dimension (g s : ℕ) : post g (.nil, encode s) = encode (s + g) := by
  change encode (readNat (encode s) + (unary g).length) = _
  rw [readNat_encode, length_unary]

theorem post_prefix (g : ℕ) (preBits result : BitStr) :
    post g (withPrefix preBits, encode result) = encode (preBits ++ result) := by
  change encode (readBits (encode preBits) ++ readBits (encode result)) = _
  rw [readBits_encode, readBits_encode]

theorem routeResult_preserves (g : ℕ) (p : Parsed) (a : GraphResult) (payload : Data)
    (h : routeResult g p a = (true, payload)) :
    ∃ d ctx, payload = .cons (.cons p.1 d) ctx := by
  dsimp only [routeResult] at h
  split_ifs at h <;> simp only [callResult, directResult, typedRequest, Prod.mk.injEq,
    Bool.false_eq_true, false_and, true_and] at h
  all_goals first | contradiction | (subst payload; exact ⟨_, _, rfl⟩)

theorem route_preserves (E : T → T → Prop) [DecidableRel E] (n : ℕ) (q payload : Data)
    (h : route E (.cons (encode n) q) = (true, payload)) :
    ∃ d ctx, payload = .cons (.cons (encode n) d) ctx := by
  simp only [route, comp_apply, pair_apply, id_apply, routeParsed_apply] at h
  exact routeResult_preserves _ _ _ _ h

end MIPRE.CL.Detyping.Program

end
end

/- MIPRE.Foundations.CL.DetypingComplete -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # PCC completeness of finite-game detyping

The complete strategy uses the input strategy's dimension and one common
measurement rule for both players. Invalid local graph views select a constant
measurement. On jointly valid views, the original strategy is played on the
same ordered edge and common content seed.
-/

noncomputable section

namespace MIPRE.CL.Detyping

open Finset Classical Matrix Kronecker

theorem sample_dist_pos_iff {S X Y : Type*} [Fintype S] [Nonempty S]
    [Fintype X] [Fintype Y] (qA : S → X) (qB : S → Y) (x : X) (y : Y) :
    0 < SampledGame.dist qA qB x y ↔ ∃ s, qA s = x ∧ qB s = y := by
  rw [SampledGame.dist_eq_card, div_pos_iff_of_pos_right (by exact_mod_cast Fintype.card_pos)]
  simp only [Nat.cast_pos, Finset.card_pos, Finset.nonempty_def, Finset.mem_filter,
    Finset.mem_univ, true_and]

theorem sample_failAt_zero {U X Y A B : Type*} [Fintype U] [Nonempty U]
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (qA : U → X) (qB : U → Y) (D : X → Y → A → B → Bool)
    (S : TensorProductStrategy (SampledGame.game qA qB D)) (hS : S.value = 1) (u : U) :
    S.failAt (qA u) (qB u) = 0 := by
  have h := SampledGame.one_sub_value qA qB D S
  rw [hS, sub_self, eq_comm, div_eq_zero_iff] at h
  have hz : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => S.failAt_nonneg (qA v) (qB v))).mp
    (h.resolve_right hz) u (Finset.mem_univ u)

theorem failAt_zero_of_accepts {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] {G : Game X Y A B} (S : TensorProductStrategy G)
    (x : X) (y : Y) (h : ∀ a b, G.D x y a b = true) : S.failAt x y = 0 := by
  simp only [TensorProductStrategy.failAt, TensorProductStrategy.succAt, h,
    ↓reduceIte, one_mul, S.sum_born, sub_self]

variable {T ι A : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]
  [Fintype A] [DecidableEq A]

set_option linter.unusedSectionVars false

/-- The input measurements on decoded questions, with a deterministic fallback.
The outer doubling tag is ignored, so both players use literally the same rule. -/
def complete {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E] (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ)
    (D : Question T ι → Question T ι → A → A → Bool)
    (S : SyncStrategy (typedGame E hne P D).doubled) (a₀ : A) :
    SyncStrategy (game E P D).doubled where
  d := S.d
  d_pos := S.d_pos
  P :=
    { M := fun p a => match decodeQuestion E p.2 with
        | some q => S.P.M q a
        | none => if a = a₀ then 1 else 0
      selfAdjoint := fun p a => by
        cases decodeQuestion E p.2
        · split_ifs <;> simp
        · exact S.P.selfAdjoint _ _
      projective := fun p a => by
        cases decodeQuestion E p.2
        · split_ifs <;> simp
        · exact S.P.projective _ _
      normalized := fun p => by
        cases decodeQuestion E p.2
        · simp
        · exact S.P.normalized _ }

/-- The canonical tensor realizations use literally the same shared state. -/
theorem complete_state {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
    (hne : (Graph.edges E).Nonempty) (P : Bool → T → CLFun (ZMod 2) ι ℓ)
    (D : Question T ι → Question T ι → A → A → Bool)
    (S : SyncStrategy (typedGame E hne P D).doubled) (a₀ : A) :
    (complete E hne P D S a₀).toTensorProductStrategy.undouble.ψ =
      S.toTensorProductStrategy.undouble.ψ := rfl

/-- Both tagged players use the same measurement on every question, including invalid ones. -/
theorem complete_player_independent {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
    (hne : (Graph.edges E).Nonempty) (P : Bool → T → CLFun (ZMod 2) ι ℓ)
    (D : Question T ι → Question T ι → A → A → Bool)
    (S : SyncStrategy (typedGame E hne P D).doubled) (a₀ : A)
    (q : Coord T ι → ZMod 2) (a : A) :
    (complete E hne P D S a₀).P.M (false, q) a =
      (complete E hne P D S a₀).P.M (true, q) a := rfl

/-- On every valid view the common measurement rule is the original typed rule. -/
theorem complete_M_question {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
    (hne : (Graph.edges E).Nonempty) (P : Bool → T → CLFun (ZMod 2) ι ℓ)
    (D : Question T ι → Question T ι → A → A → Bool)
    (S : SyncStrategy (typedGame E hne P D).doubled) (a₀ : A)
    (tag w : Bool) (q : Question T ι) (a : A) :
    (complete E hne P D S a₀).P.M (tag, question E w q) a = S.P.M (w, q) a := by
  change (match decodeQuestion E (question E w q) with
    | some q' => S.P.M q' a | none => if a = a₀ then 1 else 0) = _
  rw [decodeQuestion_question]

/-- The typed distribution gives positive mass to every edge and content seed. -/
theorem typed_mu_pos {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
    (hne : (Graph.edges E).Nonempty) (P : Bool → T → CLFun (ZMod 2) ι ℓ)
    (D : Question T ι → Question T ι → A → A → Bool)
    {u v : T} (huv : E u v) (z : ι → ZMod 2) :
    0 < (typedGame E hne P D).μ (u, (P false u).eval z) (v, (P true v).eval z) := by
  let _ : Nonempty (Edge E) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  apply (sample_dist_pos_iff _ _ _ _).mpr
  refine ⟨(⟨(u, v), by simp [Graph.edges, huv]⟩, z), ?_, ?_⟩ <;> rfl

/-- At each detyped seed, the two measurements commute if the original strategy is PCC. -/
theorem complete_commutes_sample {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → E v u) (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (D : Question T ι → Question T ι → A → A → Bool)
    (S : SyncStrategy (typedGame E hne P D).doubled) (hS : S.IsPCC) (a₀ : A)
    (g : Graph.Coord T → ZMod 2) (z : ι → ZMod 2) (a b : A) :
    let R := complete E hne P D S a₀
    let x := (presentation E false (P false)).eval (Sum.elim g z)
    let y := (presentation E true (P true)).eval (Sum.elim g z)
    R.P.M (false, x) a * R.P.M (true, y) b = R.P.M (true, y) b * R.P.M (false, x) a := by
  dsimp only
  let M : Bool → A → Matrix (Fin S.d) (Fin S.d) ℂ := fun w a =>
    match decodeQuestion E ((presentation E w (P w)).eval (Sum.elim g z)) with
    | some q => S.P.M q a | none => if a = a₀ then 1 else 0
  change M false a * M true b = M true b * M false a
  dsimp only [M]
  simp only [decodeQuestion_output E false (P false) (hP false) hℓ,
    decodeQuestion_output E true (P true) (hP true) hℓ]
  cases hu : select E false g with
  | none => simp only [Option.map_none]; split_ifs <;> simp only [one_mul, mul_one, zero_mul, mul_zero]
  | some u =>
    cases hv : select E true g with
    | none => simp only [Option.map_some, Option.map_none]; split_ifs <;> simp only [one_mul, mul_one, zero_mul, mul_zero]
    | some v =>
      simp only [Option.map_some]
      apply hS
      simp only [Game.doubled_μ, and_self, ↓reduceIte]
      exact typed_mu_pos E hne P D (selects_pairSeed E hE g hu hv).1 z

/-- The completed strategy is PCC on the entire support of the detyped game. -/
theorem complete_isPCC {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → E v u) (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (D : Question T ι → Question T ι → A → A → Bool)
    (S : SyncStrategy (typedGame E hne P D).doubled) (hS : S.IsPCC) (a₀ : A) :
    (complete E hne P D S a₀).IsPCC := by
  rintro ⟨w, x⟩ ⟨w', y⟩ hxy a b
  rw [Game.doubled_μ] at hxy
  split_ifs at hxy with hw
  · rcases hw with ⟨rfl, rfl⟩
    obtain ⟨s, rfl, rfl⟩ := (sample_dist_pos_iff _ _ _ _).mp hxy
    have hs : s = Sum.elim (pull .inl s) (pull .inr s) := by ext p; cases p <;> rfl
    rw [hs]
    exact complete_commutes_sample E hE hne P hP hℓ D S hS a₀ _ _ a b
  · exact False.elim (lt_irrefl 0 hxy)

/-- If a player has an invalid local sample, the detyped predicate always accepts. -/
theorem accepts_sample_of_none {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (D : Question T ι → Question T ι → A → A → Bool)
    (g : Graph.Coord T → ZMod 2) (z : ι → ZMod 2)
    (h : select E false g = none ∨ select E true g = none) (a b : A) :
    accepts E D ((presentation E false (P false)).eval (Sum.elim g z))
      ((presentation E true (P true)).eval (Sum.elim g z)) a b = true := by
  rw [presentation_eval E false (P false) (hP false) hℓ,
    presentation_eval E true (P true) (hP true) hℓ]
  unfold accepts
  change (match select E false ((Graph.presentation E false).eval g),
    select E true ((Graph.presentation E true).eval g) with
    | some u, some v => _ | _, _ => true) = _
  rw [select_output, select_output]
  rcases h with h | h
  · rw [h]
  · rw [h]; cases select E false g <;> rfl

/-- On valid views the completed strategy has exactly the original conditional failure. -/
theorem complete_failAt_question {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
    (hne : (Graph.edges E).Nonempty) (P : Bool → T → CLFun (ZMod 2) ι ℓ)
    (D : Question T ι → Question T ι → A → A → Bool)
    (S : SyncStrategy (typedGame E hne P D).doubled) (a₀ : A)
    (x y : Question T ι) (hxy : E x.1 y.1) :
    (complete E hne P D S a₀).toTensorProductStrategy.undouble.failAt
      (question E false x) (question E true y) =
      S.toTensorProductStrategy.undouble.failAt x y := by
  unfold TensorProductStrategy.failAt TensorProductStrategy.succAt
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change (if accepts E D (question E false x) (question E true y) a b then 1 else 0) *
      (star (maxEntangled S.d) ⬝ᵥ
        (((complete E hne P D S a₀).P.M (false, question E false x) a ⊗ₖ
          ((complete E hne P D S a₀).P.M (true, question E true y) b)ᵀ) *ᵥ maxEntangled S.d)).re = _
  rw [accepts_question E D x y hxy, complete_M_question, complete_M_question]
  rfl

/-- Every actual sample is won with certainty by completion of a perfect typed strategy. -/
theorem complete_failAt_sample {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → E v u) (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (D : Question T ι → Question T ι → A → A → Bool)
    (S : SyncStrategy (typedGame E hne P D).doubled) (hval : S.value = 1) (a₀ : A)
    (g : Graph.Coord T → ZMod 2) (z : ι → ZMod 2) :
    (complete E hne P D S a₀).toTensorProductStrategy.undouble.failAt
      ((presentation E false (P false)).eval (Sum.elim g z))
      ((presentation E true (P true)).eval (Sum.elim g z)) = 0 := by
  by_cases h : select E false g = none ∨ select E true g = none
  · exact failAt_zero_of_accepts _ _ _ (accepts_sample_of_none E P hP hℓ D g z h)
  · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (fun hu => h (Or.inl hu))
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (fun hv => h (Or.inr hv))
    have he : E u v := (selects_pairSeed E hE g hu hv).1
    rw [presentation_eval_valid E false (P false) (hP false) hℓ g z hu,
      presentation_eval_valid E true (P true) (hP true) hℓ g z hv]
    change (complete E hne P D S a₀).toTensorProductStrategy.undouble.failAt
      (question E false (u, (P false u).eval z)) (question E true (v, (P true v).eval z)) = 0
    rw [complete_failAt_question E hne P D S a₀ _ _ he]
    let _ : Nonempty (Edge E) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    have hs : S.toTensorProductStrategy.undouble.value = 1 := by
      rw [TensorProductStrategy.value_undouble, SyncStrategy.value_toTensorProductStrategy, hval]
    exact sample_failAt_zero (typedQuestion (E := E) P false) (typedQuestion P true) D
      S.toTensorProductStrategy.undouble hs (⟨(u, v), by simp [Graph.edges, he]⟩, z)

/-- Completion preserves perfect value. -/
theorem complete_value {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → E v u) (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (D : Question T ι → Question T ι → A → A → Bool)
    (S : SyncStrategy (typedGame E hne P D).doubled) (hval : S.value = 1) (a₀ : A) :
    (complete E hne P D S a₀).value = 1 := by
  have h := SampledGame.one_sub_value (presentation E false (P false)).eval
    (presentation E true (P true)).eval (accepts E D)
    (complete E hne P D S a₀).toTensorProductStrategy.undouble
  have hz : ∀ s : Coord T ι → ZMod 2,
      (complete E hne P D S a₀).toTensorProductStrategy.undouble.failAt
        ((presentation E false (P false)).eval s) ((presentation E true (P true)).eval s) = 0 := by
    intro s
    have hs : s = Sum.elim (pull .inl s) (pull .inr s) := by ext p; cases p <;> rfl
    rw [hs]
    exact complete_failAt_sample E hE hne P hP hℓ D S hval a₀ _ _
  change 1 - (complete E hne P D S a₀).toTensorProductStrategy.undouble.value =
    (∑ s : Coord T ι → ZMod 2,
      (complete E hne P D S a₀).toTensorProductStrategy.undouble.failAt
        ((presentation E false (P false)).eval s) ((presentation E true (P true)).eval s)) /
      Fintype.card (Coord T ι → ZMod 2) at h
  rw [TensorProductStrategy.value_undouble, SyncStrategy.value_toTensorProductStrategy] at h
  simp only [hz, Finset.sum_const_zero, zero_div] at h
  linarith

/-- Finite-game detyping preserves a perfect PCC witness and its dimension. -/
theorem exists_perfectPCC {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → E v u) (hne : (Graph.edges E).Nonempty)
    (P : Bool → T → CLFun (ZMod 2) ι ℓ) (hP : ∀ w t, (P w t).ExactlyOn univ) (hℓ : 0 < ℓ)
    (D : Question T ι → Question T ι → A → A → Bool)
    (S : SyncStrategy (typedGame E hne P D).doubled) (hS : S.IsPCC) (hval : S.value = 1)
    (a₀ : A) :
    ∃ R : SyncStrategy (game E P D).doubled, R.IsPCC ∧ R.value = 1 ∧ R.d = S.d :=
  ⟨complete E hne P D S a₀, complete_isPCC E hE hne P hP hℓ D S hS a₀,
    complete_value E hE hne P hP hℓ D S hval a₀, rfl⟩

end MIPRE.CL.Detyping

end
end

/- MIPRE.Foundations.CL.ProgBuild -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Building programs in polynomial time

A program is data (`Prog.toData`), so placing variable subprograms in a fixed context is a
polynomial-time function of the subprograms: `letF` for `let e in b`, `elimF` for
`elim i n c`, and from them `routeOneCallF` for a router with one call to a variable program.
These are how a verifier's programs are computed from its input programs when the input programs
enter as code rather than as data (the detyping compiler's).
-/

namespace MIPRE.CL.ProgBuild

open Cost Cost.PolyTimeFun Detyping.Program

/-- `(e, b) ↦ let e in b`, in polynomial time. -/
noncomputable def letF : PolyTimeFun (Prog × Prog) Prog :=
  PolyTimeFun.cast (ap₂ treePair (const (Data.ofNat 4)) (encoded : PolyTimeFun (Prog × Prog) Data))
    (fun p => Prog.let_ p.1 p.2) (fun _ => rfl)

@[simp] theorem letF_apply (e b : Prog) : letF (e, b) = Prog.let_ e b := rfl

/-- `c ↦ elim i n c`, in polynomial time. -/
noncomputable def elimF (i : ℕ) (n : Prog) : PolyTimeFun Prog Prog :=
  PolyTimeFun.cast (ap₂ treePair (const (Data.ofNat 3)) (ap₂ treePair (const (Data.ofNat i))
    (ap₂ treePair (const n.toData) (encoded : PolyTimeFun Prog Data))))
    (fun c => Prog.elim i n c) (fun _ => rfl)

@[simp] theorem elimF_apply (i : ℕ) (n c : Prog) : elimF i n c = Prog.elim i n c := rfl

/-- `p ↦ callWithContext p post`, in polynomial time. -/
noncomputable def callWithContextF (post : PolyTimeFun (Data × Data) Data) : PolyTimeFun Prog Prog :=
  letF.comp ((const Prog.fstProg).pair (letF.comp ((PolyTimeFun.id Prog).pair
    (const (Prog.let_ (.cons (Prog.callVar 2 Prog.sndProg) (.var 0)) post.code)))))

@[simp] theorem callWithContextF_apply (post : PolyTimeFun (Data × Data) Data) (p : Prog) :
    callWithContextF post p = Prog.callWithContext p post := rfl

/-- `p ↦ routeOneCall route p post`, in polynomial time. -/
noncomputable def routeOneCallF (route : PolyTimeFun Data (Bool × Data))
    (post : PolyTimeFun (Data × Data) Data) : PolyTimeFun Prog Prog :=
  letF.comp ((const route.code).pair ((elimF 0 .nil).comp ((elimF 0 (.var 1)).comp
    (letF.comp ((const (.var 3)).pair (callWithContextF post))))))

@[simp] theorem routeOneCallF_apply (route : PolyTimeFun Data (Bool × Data))
    (post : PolyTimeFun (Data × Data) Data) (p : Prog) :
    routeOneCallF route post p = Prog.routeOneCall route p post := rfl

end MIPRE.CL.ProgBuild

end

/- MIPRE.Foundations.CL.DetypingProgBranches -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Correct query branches of the executable detyping router -/

noncomputable section

namespace MIPRE.CL.Detyping.Program

open Cost Cost.PolyTimeFun

variable {T : Type*} [Fintype T] [DecidableEq T] [SizedEncoding T]
variable (E : T → T → Prop) [DecidableRel E]

theorem route_query (n : ℕ) (q : Sampler.Query) :
    route E (encode (n, q)) =
      routeResult (graphDim T)
        (encode n, q.toTuple.1, q.toTuple.2.1.toBool, q.toTuple.2.2.1,
          q.toTuple.2.2.2.1, q.toTuple.2.2.2.2)
        (graphResult E (q.toTuple.2.1.toBool, decide (q.toTuple.2.2.1 = 1),
          ofBits (graphDim T) q.toTuple.2.2.2.1, ofBits (graphDim T) q.toTuple.2.2.2.2)) := by
  simp only [route, comp_apply, pair_apply, id_apply, parse_query, routeParsed_apply]
  rfl

theorem route_dimension (n : ℕ) :
    route E (encode (n, Sampler.Query.dimension)) =
      callResult (encode (n, (TypedSampler.Query.dimension : TypedSampler.Query T))) .nil := by
  rw [route_query]
  rfl

theorem route_marginal_early (n : ℕ) (w : Player) (j : ℕ) (z : BitStr)
    (hj : 1 ≤ j) (hj' : j ≤ 2) :
    route E (encode (n, Sampler.Query.marginal w j z)) =
      directResult (graphBits (((Graph.presentation E w.toBool).truncate j).eval (graphOfBits z)) ++
        pad false (content (graphDim T) z)) := by
  rw [route_query]
  rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> rfl

theorem route_linear_early (n : ℕ) (w : Player) (j : ℕ) (u y : BitStr)
    (hj : 1 ≤ j) (hj' : j ≤ 2) :
    route E (encode (n, Sampler.Query.linear w j u y)) =
      directResult (graphBits ((Graph.presentation E w.toBool).mapOfPrefix (j - 1)
        (graphOfBits u) (graphOfBits y)) ++ pad false (content (graphDim T) y)) := by
  rw [route_query]
  rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> rfl

theorem route_factor_early (n : ℕ) (w : Player) (j : ℕ) (u : BitStr)
    (hj : 1 ≤ j) (hj' : j ≤ 2) :
    route E (encode (n, Sampler.Query.factor w j u)) =
      directResult (indicatorBits (((Graph.presentation E w.toBool).factorOfPrefix (j - 1)
        (graphOfBits u)).map graphEquiv.toEmbedding) ++ pad false (content (graphDim T) u)) := by
  rw [route_query]
  rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> rfl

theorem route_marginal_late (n : ℕ) (w : Player) (j : ℕ) (z : BitStr) (hj : 2 < j) :
    route E (encode (n, Sampler.Query.marginal w j z)) =
      match select E w.toBool (graphOfBits z) with
      | none => directResult (graphBits ((Graph.presentation E w.toBool).eval (graphOfBits z)) ++
          pad false (content (graphDim T) z))
      | some t => callResult
          (encode (n, TypedSampler.Query.atType t
            (Sampler.Query.marginal w (j - 2) (content (graphDim T) z))))
          (withPrefix (graphBits ((Graph.presentation E w.toBool).eval (graphOfBits z)))) := by
  rw [route_query]
  have hj1 : j ≠ 1 := by omega
  have hj2 : ¬j ≤ 2 := by omega
  simp only [routeResult, graphResult, Sampler.Query.toTuple, hj1, decide_false,
    Bool.false_eq_true, ↓reduceIte, hj2]
  change (if rawTruth (match select E w.toBool (graphOfBits z) with
      | none => Data.nil | some t => .cons (encode t) .nil) then _ else _) = _
  cases ht : select E w.toBool (graphOfBits z)
  all_goals simp only [graphOfBits] at ht
  all_goals simp only [ht, rawTruth, ↓reduceIte, Bool.false_eq_true,
    treeHead_cons]
  all_goals rfl

theorem route_linear_late (n : ℕ) (w : Player) (j : ℕ) (u y : BitStr) (hj : 2 < j) :
    route E (encode (n, Sampler.Query.linear w j u y)) =
      match select E w.toBool (graphOfBits u) with
      | none => directResult (List.replicate (graphDim T) false ++ pad false (content (graphDim T) y))
      | some t => callResult
          (encode (n, TypedSampler.Query.atType t
            (Sampler.Query.linear w (j - 2) (content (graphDim T) u) (content (graphDim T) y))))
          (withPrefix (List.replicate (graphDim T) false)) := by
  rw [route_query]
  have hj1 : j ≠ 1 := by omega
  have hj2 : ¬j ≤ 2 := by omega
  simp only [routeResult, graphResult, Sampler.Query.toTuple, hj1, decide_false,
    Bool.false_eq_true, ↓reduceIte, hj2]
  change (if rawTruth (match select E w.toBool (graphOfBits u) with
      | none => Data.nil | some t => .cons (encode t) .nil) then _ else _) = _
  cases ht : select E w.toBool (graphOfBits u)
  all_goals simp only [graphOfBits] at ht
  all_goals simp only [ht, rawTruth, ↓reduceIte, Bool.false_eq_true, treeHead_cons]
  all_goals rfl

theorem route_factor_late (n : ℕ) (w : Player) (j : ℕ) (u : BitStr) (hj : 2 < j) :
    route E (encode (n, Sampler.Query.factor w j u)) =
      match select E w.toBool (graphOfBits u) with
      | none => directResult
          (List.replicate (graphDim T) false ++ pad (decide (j = 3)) (content (graphDim T) u))
      | some t => callResult
          (encode (n, TypedSampler.Query.atType t
            (Sampler.Query.factor w (j - 2) (content (graphDim T) u))))
          (withPrefix (List.replicate (graphDim T) false)) := by
  rw [route_query]
  have hj1 : j ≠ 1 := by omega
  have hj2 : ¬j ≤ 2 := by omega
  simp only [routeResult, graphResult, Sampler.Query.toTuple, hj1, decide_false,
    Bool.false_eq_true, ↓reduceIte, hj2]
  change (if rawTruth (match select E w.toBool (graphOfBits u) with
      | none => Data.nil | some t => .cons (encode t) .nil) then _ else _) = _
  cases ht : select E w.toBool (graphOfBits u)
  all_goals simp only [graphOfBits] at ht
  all_goals simp only [ht, rawTruth, ↓reduceIte, Bool.false_eq_true, treeHead_cons]
  all_goals rfl

theorem content_length {g s : ℕ} (z : BitStr) (hz : z.length = g + s) :
    (content g z).length = s := by simp [content, hz]

theorem pad_content {g s : ℕ} (b : Bool) (z : BitStr) (hz : z.length = g + s) :
    pad b (content g z) = List.replicate s b := by
  simp [pad, content_length z hz]

end MIPRE.CL.Detyping.Program

end
end

/- MIPRE.Foundations.CL.DetypingDeciderRoute -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The executable detyping decision router

This is an explicit ambient adaptation of `types.tex`'s detyped decider.
Canonical field encodings and question dimensions are checked first. An outer answer cutoff is
enforced globally, as required by the ambient verifier budget. Within that
cutoff nonedge views accept, and edge views use the source typed answer
cutoff before invoking the typed decider. No uniform graph compilation or
absolute source-model timeout bound is claimed here.

Thus malformed graph patterns in binary questions accept within the outer
cutoff, while noncanonical raw data encodings reject. The latter convention
has no effect on the finite games, whose fields are binary strings.
-/

noncomputable section

namespace MIPRE.CL.Detyping.DeciderProgram

set_option linter.unusedSectionVars false

open Cost Cost.PolyTimeFun Detyping.Program

variable {T : Type*} [Fintype T] [DecidableEq T] [SizedEncoding T]

/-- Recognize a genuine ordered edge from the complete graph-view patterns. -/
def selectedEdge (E : T → T → Prop) [DecidableRel E]
    (x y : Graph.Coord T → 𝔽₂) : Option (T × T) :=
  match select E false x, select E true y with
  | some u, some v => if E u v ∧ x = view E false u ∧ y = view E true v then some (u, v) else none
  | _, _ => none

def edgeData (E : T → T → Prop) [DecidableRel E]
    (x y : Graph.Coord T → 𝔽₂) : Data :=
  match selectedEdge E x y with
  | none => .nil
  | some uv => .cons (encode uv.1) (encode uv.2)

/-- The finite graph recognition table is an actual ambient program. -/
def edgeAction (E : T → T → Prop) [DecidableRel E] :
    PolyTimeFun ((Fin (graphDim T) → 𝔽₂) × (Fin (graphDim T) → 𝔽₂)) Data :=
  finiteFunction fun p => edgeData E (pull graphEquiv.toEmbedding p.1) (pull graphEquiv.toEmbedding p.2)

def lengthNat : PolyTimeFun BitStr ℕ := ap₂ addUnary (const 0) length

@[simp] theorem lengthNat_apply (x : BitStr) : lengthNat x = x.length := by simp [lengthNat]

/-- A raw input context after the dimension and cutoff routines have returned. -/
def context (input : Data) (s inner outer : ℕ) : Data :=
  .cons (.cons input (encode s)) (encode (inner, outer))

def inputReader : PolyTimeFun Data Data := treeHead.comp treeHead
def indexReader : PolyTimeFun Data ℕ := readNat.comp (treeHead.comp inputReader)
def xReader : PolyTimeFun Data BitStr := readBits.comp (treeHead.comp (treeTail.comp inputReader))
def yReader : PolyTimeFun Data BitStr := readBits.comp (treeHead.comp (treeTail.comp (treeTail.comp inputReader)))
def aReader : PolyTimeFun Data BitStr := readBits.comp (treeHead.comp (treeTail.comp (treeTail.comp (treeTail.comp inputReader))))
def bReader : PolyTimeFun Data BitStr := readBits.comp (treeTail.comp (treeTail.comp (treeTail.comp (treeTail.comp inputReader))))
def dimensionReader : PolyTimeFun Data ℕ := readNat.comp (treeTail.comp treeHead)
def innerReader : PolyTimeFun Data ℕ := readNat.comp (treeHead.comp treeTail)
def outerReader : PolyTimeFun Data ℕ := readNat.comp (treeTail.comp treeTail)

/-- The typed decider is called using the seven-field input convention from the source. -/
def typedArgument (n : ℕ) (u v : Data) (x y a b : BitStr) : Data :=
  .cons (encode n) (.cons u (.cons (encode x) (.cons v (encode (y, a, b)))))

/-- The precise routing rule, including every malformed-input branch. -/
def routeResult (E : T → T → Prop) [DecidableRel E] (c : Data) : Bool × Data :=
  let input := inputReader c
  let n := indexReader c
  let x := xReader c
  let y := yReader c
  let a := aReader c
  let b := bReader c
  let dim := graphDim T + dimensionReader c
  let inner := innerReader c
  let outer := outerReader c
  let edge := edgeData E (graphOfBits x) (graphOfBits y)
  if input = encode (n, x, y, a, b) ∧ x.length = dim ∧ y.length = dim ∧
      a.length ≤ outer ∧ b.length ≤ outer then
    if rawTruth edge then
      if a.length ≤ inner ∧ b.length ≤ inner then
        (true, .cons (typedArgument n (treeHead edge) (treeTail edge)
          (x.drop (graphDim T)) (y.drop (graphDim T)) a b) .nil)
      else (false, encode false)
    else (false, encode true)
  else (false, encode false)

/-- All routing and format checks are concrete polynomial-time ambient computations. -/
def route (E : T → T → Prop) [DecidableRel E] : PolyTimeFun Data (Bool × Data) :=
  let n := indexReader
  let x := xReader
  let y := yReader
  let a := aReader
  let b := bReader
  let canonical := encoded.comp (n.pair (x.pair (y.pair (a.pair b))))
  let dim := ap₂ addUnary dimensionReader (const (unary (graphDim T)))
  let edge := (edgeAction E).comp (((readVector (graphDim T)).comp x).pair ((readVector (graphDim T)).comp y))
  let x' := ap₂ drop x (const (unary (graphDim T)))
  let y' := ap₂ drop y (const (unary (graphDim T)))
  let request := ap₂ treePair (encoded.comp n) (ap₂ treePair (treeHead.comp edge)
    (ap₂ treePair (encoded.comp x') (ap₂ treePair (treeTail.comp edge)
      (encoded.comp (y'.pair (a.pair b))))))
  let call := (const true).pair (ap₂ treePair request (const Data.nil))
  let reject := const (false, encode false)
  ite (ap₂ treeEq inputReader canonical)
    (ite (ap₂ SAT.ArrayProg.eqNat (lengthNat.comp x) dim)
      (ite (ap₂ SAT.ArrayProg.eqNat (lengthNat.comp y) dim)
        (ite (ap₂ leNat (lengthNat.comp a) outerReader)
          (ite (ap₂ leNat (lengthNat.comp b) outerReader)
            (ite (rawTruthProg.comp edge)
              (ite (ap₂ leNat (lengthNat.comp a) innerReader)
                (ite (ap₂ leNat (lengthNat.comp b) innerReader) call reject) reject)
              (const (false, encode true))) reject) reject) reject) reject) reject

theorem route_apply (E : T → T → Prop) [DecidableRel E] (c : Data) : route E c = routeResult E c := by
  simp only [route, routeResult, edgeAction, ap₂_apply, comp_apply, pair_apply,
    const_apply, encoded_apply, treePair_apply, treeEq_apply, SAT.ArrayProg.eqNat_apply,
    lengthNat_apply, leNat_apply, addUnary_apply, length_unary, drop_apply, finiteFunction_apply,
    readVector_apply, PolyTimeFun.ite_apply, graphOfBits, rawTruthProg, typedArgument,
    decide_eq_true_eq]
  simp only [Nat.add_comm]
  split_ifs <;> simp_all

theorem route_context (E : T → T → Prop) [DecidableRel E]
    (n s inner outer : ℕ) (x y a b : BitStr) :
    route E (context (encode (n, x, y, a, b)) s inner outer) =
      if x.length = graphDim T + s ∧ y.length = graphDim T + s ∧
          a.length ≤ outer ∧ b.length ≤ outer then
        match selectedEdge E (graphOfBits x) (graphOfBits y) with
        | none => (false, encode true)
        | some uv => if a.length ≤ inner ∧ b.length ≤ inner then
            (true, .cons (encode (n, uv.1, x.drop (graphDim T), uv.2, y.drop (graphDim T), a, b)) .nil)
          else (false, encode false)
      else (false, encode false) := by
  rw [route_apply]
  simp only [routeResult, context, inputReader, indexReader, xReader, yReader, aReader, bReader,
    dimensionReader, innerReader, outerReader, comp_apply, encode_prod, treeHead_cons, treeTail_cons,
    readNat_encode, readBits_encode, true_and]
  cases h : selectedEdge E (graphOfBits x) (graphOfBits y) <;>
    simp [edgeData, h, rawTruth, typedArgument, encode_prod]

/-- Successful routing preserves the normalized original index on all raw input trees. -/
theorem route_preserves (E : T → T → Prop) [DecidableRel E] (c payload : Data)
    (h : route E c = (true, payload)) :
    ∃ d ctx, payload = .cons (.cons (encode (indexReader c)) d) ctx := by
  rw [route_apply] at h
  dsimp only [routeResult] at h
  split_ifs at h <;> simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, true_and] at h
  all_goals first | contradiction | (subst payload; exact ⟨_, _, rfl⟩)

/-- An arbitrary typed output is accepted exactly when it is the canonical Boolean true. -/
def post : PolyTimeFun (Data × Data) Data :=
  encoded.comp (ap₂ treeEq snd (const (encode true)))

theorem post_apply (ctx out : Data) : post (ctx, out) = encode (decide (out = encode true)) := rfl

end MIPRE.CL.Detyping.DeciderProgram

end
end

/- MIPRE.Foundations.CL.DetypingProgSampler -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The actual detyping sampler

A fixed finite graph and an arbitrary typed sampler compile to an ordinary
sampler with two additional levels. The construction includes a closed ambient
program, all query correctness clauses and halting on every malformed query.
-/

noncomputable section

namespace MIPRE.CL.Detyping

open Cost Program

variable {T : Type*} [Fintype T] [DecidableEq T] [SizedEncoding T] {ℓ : ℕ}
variable (E : T → T → Prop) [DecidableRel E] (S : TypedSampler ℓ T)

def samplerProg : Prog := Prog.routeOneCall (route E) S.prog (post (graphDim T))

theorem samplerProg_closed : (samplerProg E S).WellScoped 1 :=
  Prog.routeOneCall_closed _ S.closed _

theorem samplerProg_halts (n : ℕ) (q : Data) :
    Halts (samplerProg E S) (.cons (encode n) q) :=
  Prog.routeOneCall_halts _ S.closed _ n q (S.halts n) (route_preserves E n q)

theorem run_direct (n : ℕ) (q : Sampler.Query) (out : BitStr)
    (h : route E (encode (n, q)) = directResult out) :
    ∃ time, (samplerProg E S).Runs (encode (n, q)) (encode out) time :=
  Prog.routeOneCall_direct _ _ _ _ _ h

theorem run_call (n : ℕ) (q : Sampler.Query) (sub : TypedSampler.Query T)
    (preBits out : BitStr) (time : ℕ)
    (h : route E (encode (n, q)) = callResult (encode (n, sub)) (withPrefix preBits))
    (hr : S.prog.Runs (encode (n, sub)) (encode out) time) :
    ∃ t, (samplerProg E S).Runs (encode (n, q)) (encode (preBits ++ out)) t := by
  obtain ⟨t, ht⟩ := Prog.routeOneCall_indirect (route E) S.closed (post (graphDim T))
    _ _ _ _ time h hr
  exact ⟨t, by simpa only [post_prefix, samplerProg] using ht⟩

theorem samplerProg_dimension (n : ℕ) :
    ∃ time, (samplerProg E S).Runs (encode (n, Sampler.Query.dimension))
      (encode (graphDim T + S.dim n)) time := by
  obtain ⟨time, hr⟩ := S.runs_dimension n
  obtain ⟨t, ht⟩ := Prog.routeOneCall_indirect (route E) S.closed (post (graphDim T))
    _ _ _ _ time (route_dimension E n) hr
  exact ⟨t, by simpa only [post_dimension, Nat.add_comm, samplerProg] using ht⟩

theorem samplerProg_marginal (hℓ : 0 < ℓ) (n : ℕ) (w : Player) (j : ℕ) (z : BitStr)
    (hj : 1 ≤ j) (hj' : j ≤ ℓ + 2) (hz : z.length = graphDim T + S.dim n) :
    ∃ time, (samplerProg E S).Runs (encode (n, Sampler.Query.marginal w j z))
      (encode (toBits (((numbered E w (S.cl n w)).truncate j).eval
        (ofBits (graphDim T + S.dim n) z)))) time := by
  by_cases he : j ≤ 2
  · rw [numbered_marginal_graph E w _ j he z hz, graphOfBits_take_eq]
    apply run_direct E S
    rw [route_marginal_early E n w j z hj he, pad_content false z hz]
  · obtain ⟨r, rfl⟩ : ∃ r, j = r + 2 := ⟨j - 2, by omega⟩
    rw [numbered_marginal_content E w _ (S.cl_exactlyOn n w) hℓ r z hz, graphOfBits_take_eq]
    have hroute := route_marginal_late E n w (r + 2) z (by omega)
    cases ht : select E w.toBool (graphOfBits z) with
    | none =>
      simp only [selected, CLFun.eval_truncate_zeroOn, toBits_zero]
      apply run_direct E S
      simpa only [ht, pad_content false z hz] using hroute
    | some t =>
      simp only [selected]
      obtain ⟨time, hr⟩ := S.runs_marginal n w t r (content (graphDim T) z)
        (by omega) (by omega) (content_length z hz)
      exact run_call E S n _ _ _ _ time (by simpa only [ht, Nat.add_sub_cancel] using hroute) hr

theorem samplerProg_linear (hℓ : 0 < ℓ) (n : ℕ) (w : Player) (j : ℕ) (u y : BitStr)
    (hj : 1 ≤ j) (hj' : j ≤ ℓ + 2)
    (hu : ∃ x, u = toBits (((numbered E w (S.cl n w)).truncate (j - 1)).eval x))
    (hy : y.length = graphDim T + S.dim n) :
    ∃ time, (samplerProg E S).Runs (encode (n, Sampler.Query.linear w j u y))
      (encode (toBits ((numbered E w (S.cl n w)).mapOfPrefix (j - 1)
        (ofBits (graphDim T + S.dim n) u) (ofBits (graphDim T + S.dim n) y)))) time := by
  have huLen : u.length = graphDim T + S.dim n := by
    obtain ⟨x, rfl⟩ := hu
    exact length_toBits _
  by_cases he : j ≤ 2
  · rw [numbered_linear_graph E w _ (j - 1) (by omega) u y huLen hy,
      graphOfBits_take_eq, graphOfBits_take_eq]
    apply run_direct E S
    rw [route_linear_early E n w j u y hj he, pad_content false y hy]
  · obtain ⟨r, rfl⟩ : ∃ r, j = r + 3 := ⟨j - 3, by omega⟩
    have hi : r + 3 - 1 = r + 2 := by omega
    have hi' : r + 3 - 2 = r + 1 := by omega
    rw [hi, numbered_linear_content E w _ r u y huLen hy, graphOfBits_take_eq]
    have hroute := route_linear_late E n w (r + 3) u y (by omega)
    cases ht : select E w.toBool (graphOfBits u) with
    | none =>
      simp only [selected, CLFun.mapOfPrefix_zeroOn, LinearMap.zero_apply, toBits_zero]
      apply run_direct E S
      simpa only [ht, pad_content false y hy] using hroute
    | some t =>
      simp only [selected]
      have hp := numbered_selected_prefix E w (S.cl n w) (S.cl_exactlyOn n w) hℓ
        (r + 1) (by omega) u ((show r + 3 - 1 = r + 1 + 1 by omega) ▸ hu)
        (by simpa only [graphOfBits_take_eq] using ht)
      obtain ⟨time, hr⟩ := S.runs_linear n w t (r + 1)
        (content (graphDim T) u) (content (graphDim T) y) (by omega) (by omega)
        hp (content_length y hy)
      simpa only [Nat.add_sub_cancel, content] using
        run_call E S n _ _ _ _ time (by simpa only [ht, hi'] using hroute) hr

theorem samplerProg_factor (hℓ : 0 < ℓ) (n : ℕ) (w : Player) (j : ℕ) (u : BitStr)
    (hj : 1 ≤ j) (hj' : j ≤ ℓ + 2)
    (hu : ∃ x, u = toBits (((numbered E w (S.cl n w)).truncate (j - 1)).eval x)) :
    ∃ time, (samplerProg E S).Runs (encode (n, Sampler.Query.factor w j u))
      (encode (indicatorBits ((numbered E w (S.cl n w)).factorOfPrefix (j - 1)
        (ofBits (graphDim T + S.dim n) u)))) time := by
  have huLen : u.length = graphDim T + S.dim n := by
    obtain ⟨x, rfl⟩ := hu
    exact length_toBits _
  by_cases he : j ≤ 2
  · rw [numbered_factor_graph E w _ (j - 1) (by omega) u huLen, graphOfBits_take_eq]
    apply run_direct E S
    rw [route_factor_early E n w j u hj he, pad_content false u huLen]
  · obtain ⟨r, rfl⟩ : ∃ r, j = r + 3 := ⟨j - 3, by omega⟩
    have hi : r + 3 - 1 = r + 2 := by omega
    have hi' : r + 3 - 2 = r + 1 := by omega
    rw [hi, numbered_factor_content E w _ r u huLen, graphOfBits_take_eq]
    have hroute := route_factor_late E n w (r + 3) u (by omega)
    cases ht : select E w.toBool (graphOfBits u) with
    | none =>
      simp only [ht] at hroute
      rw [pad_content _ u huLen] at hroute
      have hℓ' : ℓ ≠ 0 := by omega
      cases r with
      | zero =>
        simpa [ht, selected, CLFun.factorOfPrefix_zeroOn, hℓ', indicatorBits] using
          run_direct E S n _ _ hroute
      | succ r =>
        simpa [ht, selected, CLFun.factorOfPrefix_zeroOn, hℓ', indicatorBits] using
          run_direct E S n _ _ hroute
    | some t =>
      simp only [selected]
      have hp := numbered_selected_prefix E w (S.cl n w) (S.cl_exactlyOn n w) hℓ
        (r + 1) (by omega) u ((show r + 3 - 1 = r + 1 + 1 by omega) ▸ hu)
        (by simpa only [graphOfBits_take_eq] using ht)
      obtain ⟨time, hr⟩ := S.runs_factor n w t (r + 1) (content (graphDim T) u)
        (by omega) (by omega) hp
      simpa only [Nat.add_sub_cancel, content] using
        run_call E S n _ _ _ _ time (by simpa only [ht, hi'] using hroute) hr

/-- Detyping as a genuine ambient sampler, with two additional CL levels. -/
def sampler (hℓ : 0 < ℓ) : Sampler (ℓ + 2) where
  prog := samplerProg E S
  closed := samplerProg_closed E S
  dim n := graphDim T + S.dim n
  cl n w := numbered E w (S.cl n w)
  cl_exactlyOn n w := numbered_exactlyOn E w _ (S.cl_exactlyOn n w) hℓ
  runs_dimension := samplerProg_dimension E S
  runs_marginal := samplerProg_marginal E S hℓ
  runs_linear := samplerProg_linear E S hℓ
  runs_factor := samplerProg_factor E S hℓ
  halts := samplerProg_halts E S

theorem sampler_dim (hℓ : 0 < ℓ) (n : ℕ) :
    (sampler E S hℓ).dim n = 4 * Fintype.card T + S.dim n := by
  change Fintype.card (Graph.Coord T) + S.dim n = _
  simp [Graph.Coord]
  omega

end MIPRE.CL.Detyping

end
end

/- MIPRE.Foundations.CL.DetypingDeciderProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Executable detyping of the decision predicate

The compiler first queries the supplied typed sampler for its dimension, then
runs the supplied cutoff routine, and finally applies the graph router. Both
the original answers and the original index are retained. The cutoff routine
is an actual program: its bounds need not be polynomial in the binary index.
-/

noncomputable section

namespace MIPRE.CL.Detyping

set_option linter.unusedSectionVars false

open Cost Cost.PolyTimeFun Program

/-- A typed decider uses the source's seven-field input convention. -/
structure TypedDecider (T : Type*) [SizedEncoding T] where
  prog : Prog
  closed : prog.WellScoped 1

namespace TypedDecider

def Accepts {T : Type*} [SizedEncoding T] (D : TypedDecider T)
    (n : ℕ) (u : T) (x : BitStr) (v : T) (y a b : BitStr) : Prop :=
  ∃ time, D.prog.Runs (encode (n, u, x, v, y, a, b)) (encode true) time

def Total {T : Type*} [SizedEncoding T] (D : TypedDecider T) : Prop :=
  ∀ (n : ℕ) (d : Data), Halts D.prog (.cons (encode n) d)

end TypedDecider

/-- An executable pair of answer bounds. The inner bound is the source typed
game's cutoff for its entire answer; the outer bound applies even on nonedge views. -/
structure CutoffProgram where
  inner : ℕ → ℕ
  outer : ℕ → ℕ
  prog : Prog
  closed : prog.WellScoped 1
  runs : ∀ n, ∃ time, prog.Runs (encode n) (encode (inner n, outer n)) time

namespace DeciderProgram

variable {T : Type*} [Fintype T] [DecidableEq T] [SizedEncoding T]
variable {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
variable (S : TypedSampler ℓ T) (D : TypedDecider T) (C : CutoffProgram)

def pairPost : PolyTimeFun (Data × Data) Data := treePair

def dimensionRoute : PolyTimeFun Data (Bool × Data) :=
  (const true).pair (ap₂ treePair
    (ap₂ treePair (encoded.comp (readNat.comp treeHead)) (const Data.nil)) (PolyTimeFun.id Data))

def cutoffRoute : PolyTimeFun Data (Bool × Data) :=
  (const true).pair (ap₂ treePair
    (encoded.comp (readNat.comp (treeHead.comp treeHead))) (PolyTimeFun.id Data))

def dimensionStage : Prog := Prog.routeOneCall dimensionRoute S.prog pairPost
def cutoffStage : Prog := Prog.routeOneCall cutoffRoute C.prog pairPost
def decisionStage : Prog := Prog.routeOneCall (route E) D.prog post

theorem dimensionStage_closed : (dimensionStage S).WellScoped 1 :=
  Prog.routeOneCall_closed _ S.closed _
theorem cutoffStage_closed : (cutoffStage C).WellScoped 1 :=
  Prog.routeOneCall_closed _ C.closed _
theorem decisionStage_closed : (decisionStage E D).WellScoped 1 :=
  Prog.routeOneCall_closed _ D.closed _

def prog : Prog := .let_ (dimensionStage S) (.let_ (cutoffStage C) (decisionStage E D))

theorem prog_closed : (prog E S D C).WellScoped 1 :=
  ⟨dimensionStage_closed S, (cutoffStage_closed C).mono (by omega) _,
    (decisionStage_closed E D).mono (by omega) _⟩

theorem dimensionStage_runs (input : Data) :
    ∃ time, (dimensionStage S).Runs input
      (.cons input (encode (S.dim (readNat (treeHead input))))) time := by
  obtain ⟨time, hr⟩ := S.runs_dimension (readNat (treeHead input))
  exact Prog.routeOneCall_indirect dimensionRoute S.closed pairPost input _ input _ time rfl hr

theorem cutoffStage_runs (input : Data) (s : ℕ) :
    ∃ time, (cutoffStage C).Runs (.cons input (encode s))
      (context input s (C.inner (readNat (treeHead input)))
        (C.outer (readNat (treeHead input)))) time := by
  obtain ⟨time, hr⟩ := C.runs (readNat (treeHead input))
  exact Prog.routeOneCall_indirect cutoffRoute C.closed pairPost _ _ _ _ time rfl hr

theorem decisionStage_direct (c r : Data) (h : route E c = (false, r)) :
    ∃ time, (decisionStage E D).Runs c r time :=
  Prog.routeOneCall_direct _ _ _ _ _ h

theorem decisionStage_indirect (c arg ctx r : Data) (time : ℕ)
    (h : route E c = (true, .cons arg ctx)) (hr : D.prog.Runs arg r time) :
    ∃ time, (decisionStage E D).Runs c (post (ctx, r)) time :=
  Prog.routeOneCall_indirect _ D.closed _ _ _ _ _ time h hr

theorem decisionStage_halts (hD : D.Total) (c : Data) : Halts (decisionStage E D) c := by
  cases h : route E c with
  | mk call payload =>
    cases call with
    | false =>
      obtain ⟨time, hr⟩ := decisionStage_direct E D c payload h
      exact ⟨_, time, hr⟩
    | true =>
      obtain ⟨d, ctx, rfl⟩ := route_preserves E c payload h
      obtain ⟨r, time, hr⟩ := hD (indexReader c) d
      obtain ⟨t, ht⟩ := decisionStage_indirect E D c _ ctx r time h hr
      exact ⟨_, t, ht⟩

/-- Prefixing the two executable index routines to any decision-stage run. -/
theorem prog_runs (input r : Data) (time : ℕ)
    (h : (decisionStage E D).Runs
      (context input (S.dim (readNat (treeHead input)))
        (C.inner (readNat (treeHead input))) (C.outer (readNat (treeHead input)))) r time) :
    ∃ t, (prog E S D C).Runs input r t := by
  obtain ⟨ts, hs⟩ := dimensionStage_runs S input
  obtain ⟨tc, hc⟩ := cutoffStage_runs C input (S.dim (readNat (treeHead input)))
  exact ⟨_, Eval.let_ hs (Eval.append_of_wellScoped
    (Eval.let_ hc (Eval.append_of_wellScoped h (decisionStage_closed E D) _))
      ⟨cutoffStage_closed C, (decisionStage_closed E D).mono (by omega) _⟩ _)⟩

/-- The compiled program halts on every raw data tree, including malformed indices. -/
theorem prog_halts (hD : D.Total) (input : Data) : Halts (prog E S D C) input := by
  obtain ⟨r, time, hr⟩ := decisionStage_halts E D hD
    (context input (S.dim (readNat (treeHead input)))
      (C.inner (readNat (treeHead input))) (C.outer (readNat (treeHead input))))
  obtain ⟨t, ht⟩ := prog_runs E S D C input r time hr
  exact ⟨r, t, ht⟩

/-- A genuine ambient decider, built from executable source programs. -/
def decider : MIPRE.Decider where
  prog := prog E S D C
  closed := prog_closed E S D C

end DeciderProgram
end MIPRE.CL.Detyping

end
end

/- MIPRE.Foundations.CL.DetypingDecider -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Acceptance and global answer bounds for the detyping compiler -/

noncomputable section

namespace MIPRE.CL.Detyping.DeciderProgram

open Cost Cost.PolyTimeFun Program

variable {T : Type*} [Fintype T] [DecidableEq T] [SizedEncoding T]
variable {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
variable (S : TypedSampler ℓ T) (D : TypedDecider T) (C : CutoffProgram)

theorem decisionStage_accepts_direct (c r : Data) (h : route E c = (false, r)) :
    (∃ time, (decisionStage E D).Runs c (encode true) time) ↔ r = encode true := by
  obtain ⟨t, ht⟩ := decisionStage_direct E D c r h
  constructor
  · rintro ⟨time, hr⟩
    exact (ht.deterministic hr).1
  · rintro rfl
    exact ⟨t, ht⟩

theorem decisionStage_accepts_indirect (c arg ctx : Data)
    (h : route E c = (true, .cons arg ctx)) (hD : Halts D.prog arg) :
    (∃ time, (decisionStage E D).Runs c (encode true) time) ↔
      ∃ time, D.prog.Runs arg (encode true) time := by
  obtain ⟨r, time, hr⟩ := hD
  obtain ⟨t, ht⟩ := decisionStage_indirect E D c arg ctx r time h hr
  constructor
  · rintro ⟨t', ht'⟩
    have he := (ht.deterministic ht').1
    have he' : r = encode true := by
      rw [post_apply] at he
      exact of_decide_eq_true (encode_injective he)
    exact ⟨time, he' ▸ hr⟩
  · rintro ⟨time', hr'⟩
    have he := (hr.deterministic hr').1
    refine ⟨t, ?_⟩
    simpa [post_apply, he] using ht

/-- A raw-input acceptance law: the executable preliminary stages merely supply
their verified dimension and cutoffs to the final router. -/
theorem prog_accepts_iff_stage (hD : D.Total) (input : Data) :
    (∃ time, (prog E S D C).Runs input (encode true) time) ↔
      ∃ time, (decisionStage E D).Runs
        (context input (S.dim (readNat (treeHead input)))
          (C.inner (readNat (treeHead input))) (C.outer (readNat (treeHead input))))
        (encode true) time := by
  obtain ⟨r, t, ht⟩ := decisionStage_halts E D hD
    (context input (S.dim (readNat (treeHead input)))
      (C.inner (readNat (treeHead input))) (C.outer (readNat (treeHead input))))
  obtain ⟨tp, hp⟩ := prog_runs E S D C input r t ht
  constructor
  · rintro ⟨time, hr⟩
    have he := (hp.deterministic hr).1
    exact ⟨t, he ▸ ht⟩
  · rintro ⟨time, hr⟩
    exact prog_runs E S D C input (encode true) time hr

/-- The decision-stage acceptance law on arbitrary trees. A routed call accepts
precisely when the supplied typed program returns canonical Boolean true. -/
theorem decisionStage_accepts_iff (hD : D.Total) (c : Data) :
    (∃ time, (decisionStage E D).Runs c (encode true) time) ↔
      match routeResult E c with
      | (false, r) => r = encode true
      | (true, payload) => ∃ time, D.prog.Runs (treeHead payload) (encode true) time := by
  rw [← route_apply]
  cases h : route E c with
  | mk call payload =>
    cases call with
    | false => exact decisionStage_accepts_direct E D c payload h
    | true =>
      obtain ⟨d, ctx, rfl⟩ := route_preserves E c payload h
      exact decisionStage_accepts_indirect E D c _ ctx h (hD (indexReader c) d)

/-- Fully explicit raw-input acceptance after the two executable index queries.
The routing function includes canonical format, dimension and cutoff checks. -/
theorem raw_accepts_iff (hD : D.Total) (input : Data) :
    (∃ time, (prog E S D C).Runs input (encode true) time) ↔
      match routeResult E
        (context input (S.dim (readNat (treeHead input)))
          (C.inner (readNat (treeHead input))) (C.outer (readNat (treeHead input)))) with
      | (false, r) => r = encode true
      | (true, payload) => ∃ time, D.prog.Runs (treeHead payload) (encode true) time := by
  rw [prog_accepts_iff_stage E S D C hD, decisionStage_accepts_iff E D hD]

/-- Exact typed-input acceptance. Nonedges accept within the global cutoff;
genuine edges retain the source's inner cutoff and the unchanged answers. -/
theorem accepts_iff (hD : D.Total) (n : ℕ) (x y a b : BitStr) :
    (decider E S D C).Accepts n x y a b ↔
      x.length = graphDim T + S.dim n ∧ y.length = graphDim T + S.dim n ∧
      a.length ≤ C.outer n ∧ b.length ≤ C.outer n ∧
      match selectedEdge E (graphOfBits x) (graphOfBits y) with
      | none => True
      | some uv => a.length ≤ C.inner n ∧ b.length ≤ C.inner n ∧
          D.Accepts n uv.1 (x.drop (graphDim T)) uv.2 (y.drop (graphDim T)) a b := by
  change (∃ time, (prog E S D C).Runs (encode (n, x, y, a, b)) (encode true) time) ↔ _
  rw [prog_accepts_iff_stage E S D C hD]
  have hn : readNat (treeHead (encode (n, x, y, a, b))) = n := by
    simp only [encode_prod, treeHead_cons, readNat_encode]
  rw [hn]
  have hroute := route_context E n (S.dim n) (C.inner n) (C.outer n) x y a b
  by_cases hlength : x.length = graphDim T + S.dim n ∧
      y.length = graphDim T + S.dim n ∧ a.length ≤ C.outer n ∧ b.length ≤ C.outer n
  · rw [if_pos hlength] at hroute
    cases he : selectedEdge E (graphOfBits x) (graphOfBits y) with
    | none =>
      simp only [he] at hroute
      rw [decisionStage_accepts_direct E D _ _ hroute]
      simp [hlength.1, hlength.2.1, hlength.2.2.1, hlength.2.2.2]
    | some uv =>
      simp only [he] at hroute
      by_cases hinner : a.length ≤ C.inner n ∧ b.length ≤ C.inner n
      · rw [if_pos hinner] at hroute
        rw [decisionStage_accepts_indirect E D _ _ _ hroute (hD n _)]
        simp [hlength.1, hlength.2.1, hlength.2.2.1, hlength.2.2.2,
          hinner.1, hinner.2, TypedDecider.Accepts]
      · rw [if_neg hinner] at hroute
        rw [decisionStage_accepts_direct E D _ _ hroute]
        simp [hlength.1, hlength.2.1, hlength.2.2.1, hlength.2.2.2]
        intro ha hb
        exact False.elim (hinner ⟨ha, hb⟩)
  · rw [if_neg hlength] at hroute
    rw [decisionStage_accepts_direct E D _ _ hroute]
    constructor
    · intro h
      have hf : false = true := encode_injective h
      cases hf
    · intro h
      exact False.elim (hlength ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)

/-- The executable sampler and decider form a normal-form ambient verifier. -/
def verifier (hℓ : 0 < ℓ) (hD : D.Total) : MIPRE.Verifier (ℓ + 2) where
  sampler := Detyping.sampler E S hℓ
  decider := decider E S D C
  accepts_length n x y a b h := by
    have h' := (accepts_iff E S D C hD n x y a b).mp h
    exact ⟨h'.1, h'.2.1⟩

/-- The outer answer cut is enforced globally, including malformed graph views. -/
theorem verifier_rejectsLong (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ) :
    (verifier E S D C hℓ hD).RejectsLong n (C.outer n) := by
  intro x y a b hlong haccept
  have h := (accepts_iff E S D C hD n x y a b).mp haccept
  rcases hlong with hlong | hlong
  · exact (Nat.not_lt_of_ge h.2.2.1) hlong
  · exact (Nat.not_lt_of_ge h.2.2.2.1) hlong

end MIPRE.CL.Detyping.DeciderProgram

end
end

/- MIPRE.Foundations.CL.DetypingDeciderGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The executable detyped predicate agrees with the finite game

The finite typed predicate retains the inner answer cutoff. On the outer
bounded answer alphabet, the extra global cutoff disappears identically.
-/

noncomputable section

namespace MIPRE.CL.Detyping.DeciderProgram

set_option linter.unusedSectionVars false

open Cost Cost.PolyTimeFun Program

variable {T : Type*} [Fintype T] [DecidableEq T] [SizedEncoding T]
variable {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
variable (S : TypedSampler ℓ T) (D : TypedDecider T) (C : CutoffProgram)

theorem accepts_selected {ι A B : Type*} [Fintype ι] [DecidableEq ι]
    (P : Question T ι → Question T ι → A → B → Bool)
    (x y : Coord T ι → 𝔽₂) (a : A) (b : B) :
    Detyping.accepts E P x y a b =
      match selectedEdge E (pull .inl x) (pull .inl y) with
      | none => true
      | some uv => P (uv.1, pull .inr x) (uv.2, pull .inr y) a b := by
  unfold Detyping.accepts selectedEdge
  cases select E false (pull .inl x) <;> cases select E true (pull .inl y) <;> simp only
  split_ifs <;> rfl

theorem graphOfBits_register (s : ℕ) (x : Coord T (Fin s) → 𝔽₂) :
    graphOfBits (toBits (push (registerEquiv s).toEmbedding x)) = pull .inl x := by
  rw [← graphOfBits_take_eq, toBits_register]
  simp only [← length_graphBits (pull .inl x), List.take_left, graphOfBits_graphBits]

theorem drop_register (s : ℕ) (x : Coord T (Fin s) → 𝔽₂) :
    (toBits (push (registerEquiv s).toEmbedding x)).drop (graphDim T) = toBits (pull .inr x) := by
  rw [toBits_register]
  simp only [← length_graphBits (pull .inl x), List.drop_left]

/-- The source typed decision predicate with its entire-answer cutoff. -/
def typedPredicate (n : ℕ) :
    Question T (Fin (S.dim n)) → Question T (Fin (S.dim n)) →
      MIPRE.Verifier.Answers (C.outer n) → MIPRE.Verifier.Answers (C.outer n) → Bool :=
  fun x y a b => @decide
    (a.val.length ≤ C.inner n ∧ b.val.length ≤ C.inner n ∧
      D.Accepts n x.1 (toBits x.2) y.1 (toBits y.2) a.val b.val) (Classical.propDecidable _)

/-- On the outer answer alphabet, the compiled predicate is exactly the
already-formalized finite detyping predicate, on every pair of questions. -/
theorem bounded_acceptance (hD : D.Total) (n : ℕ)
    (x y : Coord T (Fin (S.dim n)) → 𝔽₂)
    (a b : MIPRE.Verifier.Answers (C.outer n)) :
    @decide ((decider E S D C).Accepts n
      (toBits (push (registerEquiv (S.dim n)).toEmbedding x))
      (toBits (push (registerEquiv (S.dim n)).toEmbedding y)) a.val b.val)
      (Classical.propDecidable _) =
    Detyping.accepts E (typedPredicate S D C n) x y a b := by
  classical
  rw [accepts_selected]
  have h := accepts_iff E S D C hD n
    (toBits (push (registerEquiv (S.dim n)).toEmbedding x))
    (toBits (push (registerEquiv (S.dim n)).toEmbedding y)) a.val b.val
  simp only [length_toBits, graphOfBits_register, drop_register,
    a.property, b.property, true_and] at h
  simp only [h]
  cases selectedEdge E (pull .inl x) (pull .inl y) <;> simp [typedPredicate]

/-- In particular, a genuine edge preserves the source typed acceptance law and cutoff. -/
theorem bounded_acceptance_edge (hD : D.Total) (n : ℕ)
    (x y : Question T (Fin (S.dim n))) (hE : E x.1 y.1)
    (a b : MIPRE.Verifier.Answers (C.outer n)) :
    @decide ((decider E S D C).Accepts n
      (toBits (push (registerEquiv (S.dim n)).toEmbedding (question E false x)))
      (toBits (push (registerEquiv (S.dim n)).toEmbedding (question E true y))) a.val b.val)
      (Classical.propDecidable _) = typedPredicate S D C n x y a b := by
  rw [bounded_acceptance E S D C hD, accepts_question E _ x y hE]

/-- Predicate equality for the actual ambient verifier's finite game. -/
theorem verifier_game_D (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (x y : Coord T (Fin (S.dim n)) → 𝔽₂)
    (a b : MIPRE.Verifier.Answers (C.outer n)) :
    ((verifier E S D C hℓ hD).game n (C.outer n)).D
      (push (registerEquiv (S.dim n)).toEmbedding x)
      (push (registerEquiv (S.dim n)).toEmbedding y) a b =
      Detyping.accepts E (typedPredicate S D C n) x y a b :=
  bounded_acceptance E S D C hD n x y a b

end MIPRE.CL.Detyping.DeciderProgram

end
end

/- MIPRE.Foundations.CL.DetypingDeciderTransport -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Same-state soundness for the actual detyped verifier

The actual sampler's numbered CL presentations have precisely the finite
detyping distribution after the coordinate permutation. Together with the
proved executable predicate law, this transports the existing finite-game
restriction to strategies for the compiled ambient verifier.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): a projective strategy
(`BipartiteModel.ProjStrat`) of the compiled verifier's game in a model is read in the unnumbered
finite game by relabelling its questions along the coordinate numbering (`toFinite`, through
`ProjStrat.relabel`), and restricted to the valid typed graph views by asking its measurements at
the embedded typed questions (`restrictAmbient`, through `ProjStrat.restrict`), in the same model.
The failure bound, with the factor `16^{|T|}`, is the model form of finite-game detyping
(`CL.Detyping.restrict_failure_le_povm`). The statements that the shared state is unchanged
(`toFinite_state`, `restrictAmbient_state`) have no counterpart: the model is the state. The
completeness transport, for synchronous strategies, is unchanged.
-/

noncomputable section

namespace MIPRE.CL.Detyping.DeciderProgram

open Cost Finset
set_option linter.unusedSectionVars false

variable {T : Type*} [Fintype T] [DecidableEq T] [SizedEncoding T]
variable {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
variable (S : TypedSampler ℓ T) (D : TypedDecider T) (C : CutoffProgram)

/-- The coordinate numbering is an equivalence of the complete question spaces. -/
def vectorEquiv (s : ℕ) : (Coord T (Fin s) → 𝔽₂) ≃ (Fin (graphDim T + s) → 𝔽₂) where
  toFun := push (registerEquiv s).toEmbedding
  invFun := pull (registerEquiv s).toEmbedding
  left_inv := pull_push _
  right_inv z := by
    funext i
    obtain ⟨q, rfl⟩ := (registerEquiv (T := T) s).surjective i
    exact push_apply _ _ q

def sourceFamily (n : ℕ) (w : Bool) := S.cl n (Player.ofBool w)

/-- The exact finite distribution obtained by numbering the detyped registers. -/
theorem numbered_clDist (n : ℕ) (x y : Coord T (Fin (S.dim n)) → 𝔽₂) :
    clDist (numbered E .alice (S.cl n .alice)).eval
      (numbered E .bob (S.cl n .bob)).eval (vectorEquiv (S.dim n) x) (vectorEquiv (S.dim n) y) =
    clDist (presentation E false (sourceFamily S n false)).eval
      (presentation E true (sourceFamily S n true)).eval x y := by
  classical
  unfold clDist
  rw [Fintype.card_congr (vectorEquiv (T := T) (S.dim n)).symm]
  congr 2
  rw [← Finset.map_univ_equiv (vectorEquiv (T := T) (S.dim n)),
    Finset.filter_map, Finset.card_map]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    numbered, CLFun.eval_embed, Function.comp_apply, Equiv.toEmbedding_apply,
    vectorEquiv, Equiv.coe_fn_mk, pull_push]
  change (vectorEquiv (S.dim n) ((presentation E false (S.cl n .alice)).eval z) =
      vectorEquiv (S.dim n) x ∧
    vectorEquiv (S.dim n) ((presentation E true (S.cl n .bob)).eval z) =
      vectorEquiv (S.dim n) y) ↔ _
  simp only [(vectorEquiv (T := T) (S.dim n)).injective.eq_iff]
  rfl

/-- The actual ambient game and the finite game have identical question weights. -/
theorem verifier_game_mu (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (x y : Coord T (Fin (S.dim n)) → 𝔽₂) :
    ((verifier E S D C hℓ hD).game n (C.outer n)).μ
      (vectorEquiv (S.dim n) x) (vectorEquiv (S.dim n) y) =
    (Detyping.game E (sourceFamily S n) (typedPredicate S D C n)).μ x y := by
  rw [game_mu_eq_clDist]
  exact numbered_clDist E S n x y

section Model

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}

/-- Read the actual compiled-verifier strategy in the unnumbered finite game, in the same model:
the same measurements, asked along the coordinate numbering. -/
def toFinite (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (R : M.ProjStrat ((verifier E S D C hℓ hD).game n (C.outer n))) :
    M.ProjStrat (Detyping.game E (sourceFamily S n) (typedPredicate S D C n)) :=
  R.relabel _ (vectorEquiv (S.dim n)) (vectorEquiv (S.dim n)) (.refl _) (.refl _)

theorem toFinite_value (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (R : M.ProjStrat ((verifier E S D C hℓ hD).game n (C.outer n))) :
    (toFinite E S D C hℓ hD n R).value = R.value := by
  apply R.value_relabel _ (vectorEquiv (S.dim n)) (vectorEquiv (S.dim n)) (.refl _) (.refl _)
  · intro x y
    exact (verifier_game_mu E S D C hℓ hD n x y).symm
  · intro x y a b
    exact (verifier_game_D E S D C hℓ hD n x y a b).symm

/-- Restrict an actual compiled-verifier strategy to valid typed graph views, in the same model:
the finite-game measurements, asked at the embedded typed questions. -/
def restrictAmbient (hne : (Graph.edges E).Nonempty) (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (R : M.ProjStrat ((verifier E S D C hℓ hD).game n (C.outer n))) :
    M.ProjStrat (typedGame E hne (sourceFamily S n) (typedPredicate S D C n)) :=
  (toFinite E S D C hℓ hD n R).restrict _ (question E false) (question E true)

/-- The source detyping soundness factor now applies to the actual program-defined game. -/
theorem restrictAmbient_failure_le (hE : ∀ u v, E u v → E v u)
    (hne : (Graph.edges E).Nonempty) (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (R : M.ProjStrat ((verifier E S D C hℓ hD).game n (C.outer n))) :
    1 - (restrictAmbient E S D C hne hℓ hD n R).value ≤
      (16 : ℝ) ^ Fintype.card T * (1 - R.value) := by
  have h := restrict_failure_le_povm M R.ψ_unit E hE hne (sourceFamily S n)
    (fun w t => S.cl_exactlyOn n (Player.ofBool w) t) hℓ (typedPredicate S D C n)
    (toFinite E S D C hℓ hD n R).PA (toFinite E S D C hℓ hD n R).PB
  rw [← toFinite_value E S D C hℓ hD n R]
  exact h

theorem restrictAmbient_value_ge (hE : ∀ u v, E u v → E v u)
    (hne : (Graph.edges E).Nonempty) (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (R : M.ProjStrat ((verifier E S D C hℓ hD).game n (C.outer n)))
    {ε : ℝ} (hR : 1 - ε ≤ R.value) :
    1 - (16 : ℝ) ^ Fintype.card T * ε ≤
      (restrictAmbient E S D C hne hℓ hD n R).value := by
  have h := restrictAmbient_failure_le E S D C hE hne hℓ hD n R
  have hp : 0 ≤ (16 : ℝ) ^ Fintype.card T := pow_nonneg (by norm_num) _
  nlinarith

end Model

/-- Undo coordinate numbering while preserving the doubling tag. -/
def doubledVectorEquiv (s : ℕ) :
    (Bool × (Fin (graphDim T + s) → 𝔽₂)) ≃ (Bool × (Coord T (Fin s) → 𝔽₂)) :=
  Equiv.prodCongr (.refl Bool) (vectorEquiv s).symm

theorem doubled_game_mu (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (p q : Bool × (Fin (graphDim T + S.dim n) → 𝔽₂)) :
    ((verifier E S D C hℓ hD).game n (C.outer n)).doubled.μ p q =
      (Detyping.game E (sourceFamily S n) (typedPredicate S D C n)).doubled.μ
        (doubledVectorEquiv (S.dim n) p) (doubledVectorEquiv (S.dim n) q) := by
  change (if p.1 = false ∧ q.1 = true then
    ((verifier E S D C hℓ hD).game n (C.outer n)).μ p.2 q.2 else 0) =
    if p.1 = false ∧ q.1 = true then
      (Detyping.game E (sourceFamily S n) (typedPredicate S D C n)).μ
        ((vectorEquiv (S.dim n)).symm p.2) ((vectorEquiv (S.dim n)).symm q.2) else 0
  by_cases h : p.1 = false ∧ q.1 = true
  · rw [if_pos h, if_pos h]
    simpa only [Equiv.apply_symm_apply] using
      verifier_game_mu E S D C hℓ hD n ((vectorEquiv (S.dim n)).symm p.2)
        ((vectorEquiv (S.dim n)).symm q.2)
  · rw [if_neg h, if_neg h]

theorem doubled_game_D (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (p q : Bool × (Fin (graphDim T + S.dim n) → 𝔽₂))
    (a b : MIPRE.Verifier.Answers (C.outer n)) :
    ((verifier E S D C hℓ hD).game n (C.outer n)).doubled.D p q a b =
      (Detyping.game E (sourceFamily S n) (typedPredicate S D C n)).doubled.D
        (doubledVectorEquiv (S.dim n) p) (doubledVectorEquiv (S.dim n) q) a b := by
  change (if p.1 = false ∧ q.1 = true then
    ((verifier E S D C hℓ hD).game n (C.outer n)).D p.2 q.2 a b else false) =
    if p.1 = false ∧ q.1 = true then
      (Detyping.game E (sourceFamily S n) (typedPredicate S D C n)).D
        ((vectorEquiv (S.dim n)).symm p.2) ((vectorEquiv (S.dim n)).symm q.2) a b else false
  by_cases h : p.1 = false ∧ q.1 = true
  · rw [if_pos h, if_pos h]
    have hd : ((verifier E S D C hℓ hD).game n (C.outer n)).D
        (vectorEquiv (S.dim n) ((vectorEquiv (S.dim n)).symm p.2))
        (vectorEquiv (S.dim n) ((vectorEquiv (S.dim n)).symm q.2)) a b =
        (Detyping.game E (sourceFamily S n) (typedPredicate S D C n)).D
          ((vectorEquiv (S.dim n)).symm p.2) ((vectorEquiv (S.dim n)).symm q.2) a b :=
      verifier_game_D E S D C hℓ hD n ((vectorEquiv (S.dim n)).symm p.2)
        ((vectorEquiv (S.dim n)).symm q.2) a b
    simpa only [Equiv.apply_symm_apply] using hd
  · rw [if_neg h, if_neg h]

/-- Transport a synchronous finite-game strategy to the actual compiled verifier. -/
def fromFiniteSync (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (R : SyncStrategy (Detyping.game E (sourceFamily S n) (typedPredicate S D C n)).doubled) :
    SyncStrategy ((verifier E S D C hℓ hD).game n (C.outer n)).doubled :=
  R.relabel _ (doubledVectorEquiv (S.dim n)) (.refl _)

theorem fromFiniteSync_value (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (R : SyncStrategy (Detyping.game E (sourceFamily S n) (typedPredicate S D C n)).doubled) :
    (fromFiniteSync E S D C hℓ hD n R).value = R.value :=
  R.value_relabel _ (doubledVectorEquiv (S.dim n)) (.refl _)
    (doubled_game_mu E S D C hℓ hD n) (doubled_game_D E S D C hℓ hD n)

theorem fromFiniteSync_isPCC (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (R : SyncStrategy (Detyping.game E (sourceFamily S n) (typedPredicate S D C n)).doubled)
    (hR : R.IsPCC) : (fromFiniteSync E S D C hℓ hD n R).IsPCC :=
  SyncStrategy.isPCC_relabel hR _ (doubledVectorEquiv (S.dim n)) (.refl _)
    (doubled_game_mu E S D C hℓ hD n)

/-- Perfect PCC completeness for the actual program-defined game, on the same
outer answer alphabet with the source typed cutoff included in the premise. -/
theorem exists_ambientPerfectPCC (hE : ∀ u v, E u v → E v u)
    (hne : (Graph.edges E).Nonempty) (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (R : SyncStrategy (typedGame E hne (sourceFamily S n) (typedPredicate S D C n)).doubled)
    (hR : R.IsPCC) (hval : R.value = 1) :
    ∃ Q : SyncStrategy ((verifier E S D C hℓ hD).game n (C.outer n)).doubled,
      Q.IsPCC ∧ Q.value = 1 ∧ Q.d = R.d := by
  obtain ⟨Q, hQ, hv, hd⟩ := Detyping.exists_perfectPCC E hE hne (sourceFamily S n)
    (fun w t => S.cl_exactlyOn n (Player.ofBool w) t) hℓ (typedPredicate S D C n)
    R hR hval ⟨[], by simp⟩
  exact ⟨fromFiniteSync E S D C hℓ hD n Q,
    fromFiniteSync_isPCC E S D C hℓ hD n Q hQ,
    (fromFiniteSync_value E S D C hℓ hD n Q).trans hv, hd⟩

/-- Completeness in the ambient verifier API, with the source typed cutoff
already present in the finite typed game on the same outer alphabet. -/
theorem verifier_hasPerfectPCC (hE : ∀ u v, E u v → E v u)
    (hne : (Graph.edges E).Nonempty) (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (R : SyncStrategy (typedGame E hne (sourceFamily S n) (typedPredicate S D C n)).doubled)
    (hR : R.IsPCC) (hval : R.value = 1) :
    (verifier E S D C hℓ hD).HasPerfectPCC n (C.outer n) := by
  obtain ⟨Q, hQ, hv, _⟩ := exists_ambientPerfectPCC E S D C hE hne hℓ hD n R hR hval
  exact ⟨Q, hQ, hv⟩

end MIPRE.CL.Detyping.DeciderProgram

end
end

/- MIPRE.Foundations.OracularValue -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Oracularization in a value model

The value transfers of oracularization at a normal form verifier —
`Verifier.valStar_ge_of_typed`, and through it `Oracularization.typed_soundness` and
`Oracularization.detyped_soundness` — use three facts about `val*` beyond the fields of
`ValueModel`: the game-level soundness of oracularization, the transfer from the typed game to
the oracularization by a question-dependent reading of the answers, and the detyping restriction.
`ValueModel.OracularSound` is those three facts, for a value model; the tensor-product and the
commuting-operator model have them (`ValueModel.tensor_oracularSound`,
`ValueModel.commuting_oracularSound`), both from the model-level statements
(`SeededGame.povmValue_sound_ge`, `BipartiteModel.povmValue_le_postprocess`,
`CL.Detyping.restrict_povmValue_ge`) read in the model of each strategy. The transfers are then
written once, in `Verifier.val ω` (`Verifier.val_ge_of_typed`,
`ValueModel.OracularSound.typedGame_ge_ambient`, and in `Pipeline/Oracularization.lean`
`Oracularization.typed_soundness_val` and `Oracularization.detyped_soundness_val`).
-/

namespace MIPRE

open Finset

namespace ValueModel

/-- **Oracularization is sound in the value model** (`def:oracular-sound-in`): the three facts the
value transfers of oracularization use.

* `le_postprocess`: reading the answers through maps that may depend on the question, on the
  same questions and distribution, raises the value when every accepted tuple stays accepted;
* `oracular`: the game-level soundness of oracularization, `ω(oracular) > 1 - ε` giving
  `ω ≥ 1 - 24√ε` for the input game;
* `detype`: the finite-game detyping restriction, the typed game's value at least
  `1 - 16^{|T|}(1 - ω)` of the detyped game's. -/
structure OracularSound (ω : ValueModel) : Prop where
  le_postprocess : ∀ {X Y A B A' B' : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B'] (G : Game X Y A B)
    (G' : Game X Y A' B') (rA : X → A → A') (rB : Y → B → B'), (∀ x y, G'.μ x y = G.μ x y) →
    (∀ x y a b, G.D x y a b = true → G'.D x y (rA x a) (rB y b) = true) → ω.val G ≤ ω.val G'
  oracular : ∀ {V A : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype A] [DecidableEq A]
    [Inhabited A] (S : SeededGame V A) {ε : ℝ}, 0 < ε → 1 - ε < ω.val S.oracular.toGame →
    1 - 24 * √ε ≤ ω.val S.toGame
  detype : ∀ {T ι A B : Type} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι] [Fintype A]
    [Fintype B] {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E], (∀ u v, E u v → E v u) →
    ∀ (hne : (CL.Graph.edges E).Nonempty) (P : Bool → T → CL.CLFun (ZMod 2) ι ℓ),
    (∀ w t, (P w t).ExactlyOn univ) → 0 < ℓ →
    ∀ D : CL.Detyping.Question T ι → CL.Detyping.Question T ι → A → B → Bool,
    1 - (16 : ℝ) ^ Fintype.card T * (1 - ω.val (CL.Detyping.game E P D))
      ≤ ω.val (CL.Detyping.typedGame E hne P D)

/-- **Oracularization is sound in the tensor-product model.** -/
theorem tensor_oracularSound : tensor.OracularSound where
  le_postprocess G G' rA rB hμ hD := quantumValue_le_postprocess G G' rA rB hμ hD
  oracular S _ hε h := S.quantumValue_ge_of_oracular hε h
  detype E _ hE hne P hP hℓ D := CL.Detyping.quantumValue_typedGame_ge E hE hne P hP hℓ D

/-- **Oracularization is sound in the commuting-operator model** (`thm:oracularization-in-model`). -/
theorem commuting_oracularSound : commuting.OracularSound where
  le_postprocess G G' rA rB hμ hD := commutingOperatorValue_le_postprocess G G' rA rB hμ hD
  oracular S _ hε h := S.commutingOperatorValue_ge_of_oracular hε h
  detype E _ hE hne P hP hℓ D :=
    CL.Detyping.commutingOperatorValue_typedGame_ge E hE hne P hP hℓ D

/-- **The detyping restriction at the compiled verifier**, in a value model: the typed game's
value is at least `1 - 16^{|T|}(1 - ω)` of the compiled verifier's game at the outer cut, which
is the finite detyped game up to the numbering of its coordinates (`ValueModel.eq_of_equiv`). -/
theorem OracularSound.typedGame_ge_ambient {ω : ValueModel} (hω : ω.OracularSound) {T : Type}
    [Fintype T] [DecidableEq T] [Cost.SizedEncoding T] {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
    (S : CL.TypedSampler ℓ T) (D : CL.Detyping.TypedDecider T) (C : CL.Detyping.CutoffProgram)
    (hE : ∀ u v, E u v → E v u) (hne : (CL.Graph.edges E).Nonempty) (hℓ : 0 < ℓ)
    (hD : D.Total) (n : ℕ) :
    1 - (16 : ℝ) ^ Fintype.card T *
        (1 - ω.val ((CL.Detyping.DeciderProgram.verifier E S D C hℓ hD).game n (C.outer n)))
      ≤ ω.val (CL.Detyping.typedGame E hne (CL.Detyping.DeciderProgram.sourceFamily S n)
          (CL.Detyping.DeciderProgram.typedPredicate S D C n)) := by
  have hfin := hω.detype E hE hne (CL.Detyping.DeciderProgram.sourceFamily S n)
    (fun w t => S.cl_exactlyOn n (Player.ofBool w) t) hℓ
    (CL.Detyping.DeciderProgram.typedPredicate S D C n)
  have heq : ω.val (CL.Detyping.game E (CL.Detyping.DeciderProgram.sourceFamily S n)
      (CL.Detyping.DeciderProgram.typedPredicate S D C n))
      = ω.val ((CL.Detyping.DeciderProgram.verifier E S D C hℓ hD).game n (C.outer n)) :=
    ω.eq_of_equiv _ _ (CL.Detyping.DeciderProgram.vectorEquiv (S.dim n))
      (CL.Detyping.DeciderProgram.vectorEquiv (S.dim n)) (.refl _) (.refl _)
      (fun x y => (CL.Detyping.DeciderProgram.verifier_game_mu E S D C hℓ hD n x y).symm)
      (fun x y a b => (CL.Detyping.DeciderProgram.verifier_game_D E S D C hℓ hD n x y a b).symm)
  rwa [heq] at hfin

end ValueModel

namespace SeededGame

/-- **The typed oracularized game has no larger value than the oracularization**, in a value model
where oracularization is sound: a typed predicate whose acceptance implies the oracularized
predicate after a question-dependent reading of the answers, on the same distribution
(`typedGame_mu`). `quantumValue_typedGame_le` is its tensor-product case. -/
theorem val_typedGame_le {ω : ValueModel} (hω : ω.OracularSound) {ι : Type} [Fintype ι]
    [DecidableEq ι] {ℓ : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (L : Player → CL.CLFun CL.𝔽₂ ι (ℓ + 1)) (D : (ι → CL.𝔽₂) → (ι → CL.𝔽₂) → A → A → Bool)
    {A' : Type} [Fintype A']
    (D' : CL.Detyping.Question Role ι → CL.Detyping.Question Role ι → A' → A' → Bool)
    (rA : CL.Detyping.Question Role ι → A' → OAns A)
    (hD : ∀ p q a b, D' p q a b = true → (ofCL L D).oaccepts p q (rA p a) (rA q b) = true) :
    ω.val (CL.Detyping.typedGame roleGraph roleGraph_nonempty (fun _ => roleFamily L) D')
      ≤ ω.val (ofCL L D).oracular.toGame :=
  hω.le_postprocess _ _ rA rA (fun p q => (typedGame_mu L D D' p q).symm) hD

end SeededGame

namespace Verifier

variable {ℓ : ℕ} (V : Verifier (ℓ + 1))

/-- **Soundness of the typed oracularized game, in a value model** where oracularization is
sound: for a typed predicate whose acceptance implies the oracularized predicate after a reading
of the answers, `ω` of the typed game above `1 - ε` puts `ω(𝒱_n)` at least `1 - 24√ε`.
`valStar_ge_of_typed` is its tensor-product case. -/
theorem val_ge_of_typed {ω : ValueModel} (hω : ω.OracularSound) (n B : ℕ) {A' : Type}
    [Fintype A']
    (D' : CL.Detyping.Question Role (Fin (V.sampler.dim n)) →
      CL.Detyping.Question Role (Fin (V.sampler.dim n)) → A' → A' → Bool)
    (rA : CL.Detyping.Question Role (Fin (V.sampler.dim n)) → A' → OAns (Answers B))
    (hD : ∀ p q a b, D' p q a b = true → (V.seeded n B).oaccepts p q (rA p a) (rA q b) = true)
    {ε : ℝ} (hε : 0 < ε)
    (h : 1 - ε < ω.val (CL.Detyping.typedGame roleGraph roleGraph_nonempty
      (fun _ => roleFamily (V.sampler.cl n)) D')) :
    1 - 24 * √ε ≤ V.val ω n B :=
  hω.oracular (V.seeded n B) hε (lt_of_lt_of_le h (SeededGame.val_typedGame_le hω _ _ D' rA hD))

end Verifier

end MIPRE

end


