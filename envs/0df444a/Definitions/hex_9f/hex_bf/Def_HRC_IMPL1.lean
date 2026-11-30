-- Prove2me | Definitions.hex_9f.hex_bf.Def_HRC_IMPL1
-- name    : HRC_IMPL1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T19:32:39.877812+00:00
-- url     : https://prove2.me/theorems/9fbf21b6-a469-5ac4-8009-7760634bea8d
-- title:
--   Hypergraph recovery library, part IMPL1 (IMPL)
-- statement:
--   Part `HRC_IMPL1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.FLOW.Defs`: IMPL-FLOW: first-order versions of the FLOW algorithms and their equality with the originals
--
--   - `Solutions.IMPL.LA.Raw`: IMPL/LA/Raw — raw operation records and fold-form polynomial algorithms
--
--   - `Solutions.IMPL.LA.RawMap`: IMPL/LA/RawMap — fold forms commute with homomorphisms of operation records
--
--   - `Solutions.IMPL.GF.Field`: IMPL/GF/Field — the computable field `GF(2^{d l})` used by all IMPL certificates
--
--   - `Solutions.IMPL.FLOW.ClassDefs`: IMPL-FLOW: list-level `classesK` / `bigClassesK` and their correctness
--
--   It builds on the parts `HRC_FLOW1`, `HRC_GF1`, `HRC_LA1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_9c.hex_67.Def_HRC_FLOW1
import Definitions.hex_fd.hex_5f.Def_HRC_GF1
import Definitions.hex_b9.hex_ba.Def_HRC_LA1

section
namespace HypRecov.IMPL.FLOW
open HypRecov.FLOW
abbrev FI := ℕ × List (List ℕ × ℕ) × ℕ × ℕ × ℕ
def posRes (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) (x y : ℕ) : Bool :=
  decide (flowV fl x y < (cap arcs x y : ℤ))
theorem posRes_eq (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) (x y : ℕ) :
    posRes arcs fl x y = decide (0 < resV arcs fl x y) := by
  unfold posRes resV
  simp only [decide_eq_decide]
  omega
def reachStep (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) (rg R : List ℕ) : List ℕ :=
  R ++ rg.filter (fun y => !(R.contains y) && R.any (fun x => posRes arcs fl x y))
def reachF (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) (rg : List ℕ) (s i : ℕ) :
    List ℕ :=
  (rg.filter (fun j => decide (j < i))).foldl (fun R _ => reachStep arcs fl rg R) [s]
theorem filter_range_lt : ∀ {N i : ℕ}, i ≤ N →
    (List.range N).filter (fun j => decide (j < i)) = List.range i
  | 0, i, h => by obtain rfl : i = 0 := by omega
                  rfl
  | N + 1, i, h => by
    rcases Nat.lt_or_ge i (N + 1) with h' | h'
    · rw [List.range_succ, List.filter_append, filter_range_lt (by omega : i ≤ N)]
      have : ¬ N < i := by omega
      simp [this]
    · obtain rfl : i = N + 1 := by omega
      rw [List.filter_eq_self.2]
      intro a ha
      simp only [List.mem_range] at ha
      simpa using ha
theorem foldl_const_iterate {α σ : Type} (g : σ → σ) :
    ∀ (l : List α) (R : σ), l.foldl (fun R _ => g R) R = g^[l.length] R
  | [], _ => rfl
  | _ :: l, R => by
    rw [List.foldl_cons, foldl_const_iterate g l, List.length_cons, Function.iterate_succ_apply]
theorem reach_iterate (r : ℕ → ℕ → ℤ) (N s : ℕ) : ∀ j, reach r N s j =
    (fun R => R ++ (List.range N).filter
      (fun y => !(R.contains y) && R.any (fun x => decide (0 < r x y))))^[j] [s]
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', ← reach_iterate r N s j]
    rfl
theorem reachF_eq (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) {N : ℕ} (s : ℕ) {i : ℕ}
    (hi : i ≤ N) : reachF arcs fl (List.range N) s i = reach (resV arcs fl) N s i := by
  unfold reachF
  rw [filter_range_lt hi, foldl_const_iterate, List.length_range, reach_iterate]
  congr 1
  funext R
  simp only [reachStep, posRes_eq]
def backStep (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) (rg : List ℕ) (s : ℕ)
    (st : ℕ × List ℕ) (i : ℕ) : ℕ × List ℕ :=
  if (reachF arcs fl rg s i).contains st.1 then st
  else if ((reachF arcs fl rg s i).find? (fun x => posRes arcs fl x st.1)).isSome then
    (((reachF arcs fl rg s i).find? (fun x => posRes arcs fl x st.1)).getD 0, st.1 :: st.2)
  else st
def backPathF (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) (rg : List ℕ) (s j y : ℕ) :
    List ℕ :=
  let st := ((rg.filter (fun i => decide (i < j))).reverse).foldl (backStep arcs fl rg s) (y, [])
  st.1 :: st.2
theorem foldl_fix {α σ : Type} (f : σ → α → σ) (st : σ) :
    ∀ l : List α, (∀ a ∈ l, f st a = st) → l.foldl f st = st
  | [], _ => rfl
  | a :: l, h => by
    rw [List.foldl_cons, h a (List.mem_cons_self ..)]
    exact foldl_fix f st l (fun b hb => h b (List.mem_cons_of_mem _ hb))
theorem backPath_foldl (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) (N s : ℕ) :
    ∀ j, j ≤ N → ∀ y suf,
      (((List.range j).reverse.foldl (backStep arcs fl (List.range N) s) (y, suf)).1 ::
        ((List.range j).reverse.foldl (backStep arcs fl (List.range N) s) (y, suf)).2) =
      backPath (resV arcs fl) N s j y ++ suf
  | 0, _, y, suf => rfl
  | j + 1, hj, y, suf => by
    have hR := reachF_eq arcs fl (N := N) s (i := j) (by omega)
    have hpos : (fun x => posRes arcs fl x y) = (fun x => decide (0 < resV arcs fl x y)) := by
      funext x; exact posRes_eq arcs fl x y
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    by_cases hc : (reach (resV arcs fl) N s j).contains y
    · have hs : backStep arcs fl (List.range N) s (y, suf) j = (y, suf) := by
        simp only [backStep, hR, hc, if_true]
      rw [hs, backPath_foldl arcs fl N s j (by omega) y suf]
      simp only [backPath, hc, if_true]
    · cases hf : (reach (resV arcs fl) N s j).find? (fun x => decide (0 < resV arcs fl x y)) with
      | some x =>
        have hs : backStep arcs fl (List.range N) s (y, suf) j = (x, y :: suf) := by
          simp only [backStep, hR, hc, hpos, hf, Option.isSome_some, Option.getD_some,
            Bool.false_eq_true, if_false, if_true]
        rw [hs, backPath_foldl arcs fl N s j (by omega) x (y :: suf)]
        simp only [backPath, hc, hf, Bool.false_eq_true, if_false, List.append_assoc,
          List.singleton_append]
      | none =>
        have hs : backStep arcs fl (List.range N) s (y, suf) j = (y, suf) := by
          simp only [backStep, hR, hc, hpos, hf, Option.isSome_none, Bool.false_eq_true, if_false]
        rw [hs, foldl_fix]
        · simp only [backPath, hc, hf, Bool.false_eq_true, if_false, List.singleton_append]
        · intro i hi
          simp only [List.mem_reverse, List.mem_range] at hi
          have hRi := reachF_eq arcs fl (N := N) s (i := i) (by omega)
          have hsub := reach_mono (resV arcs fl) N s i j hi.le
          have hc' : (reach (resV arcs fl) N s i).contains y = false := by
            cases h : (reach (resV arcs fl) N s i).contains y
            · rfl
            · exfalso; apply hc; rw [List.contains_iff_mem] at h ⊢; exact hsub y h
          have hf' : (reach (resV arcs fl) N s i).find? (fun x => decide (0 < resV arcs fl x y)) =
              none := by
            rw [List.find?_eq_none] at hf ⊢
            intro x hx; exact hf x (hsub x hx)
          simp only [backStep, hRi, hc', hpos, hf', Option.isSome_none, Bool.false_eq_true, if_false]
theorem backPathF_eq (arcs : List (ℕ × ℕ × ℕ)) (fl : List ((ℕ × ℕ) × ℤ)) {N : ℕ} (s : ℕ) {j : ℕ}
    (hj : j ≤ N) (y : ℕ) :
    backPathF arcs fl (List.range N) s j y = backPath (resV arcs fl) N s j y := by
  unfold backPathF
  rw [filter_range_lt hj]
  simpa using backPath_foldl arcs fl N s j hj y []
def augStepF (arcs : List (ℕ × ℕ × ℕ)) (rg : List ℕ) (N s t : ℕ)
    (st : ℕ × List ((ℕ × ℕ) × ℤ)) : ℕ × List ((ℕ × ℕ) × ℤ) :=
  if (reachF arcs st.2 rg s N).contains t then
    (st.1 + 1, augment st.2 (backPathF arcs st.2 rg s N t))
  else st
theorem augLoop_eq_iterate (arcs : List (ℕ × ℕ × ℕ)) (N s t : ℕ) :
    ∀ f fl c, augLoop arcs N s t f fl c = (augStepF arcs (List.range N) N s t)^[f] (c, fl)
  | 0, _, _ => rfl
  | f + 1, fl, c => by
    rw [Function.iterate_succ_apply]
    have hs : augStepF arcs (List.range N) N s t (c, fl) =
        if (reach (resV arcs fl) N s N).contains t then
          (c + 1, augment fl (backPath (resV arcs fl) N s N t)) else (c, fl) := by
      simp only [augStepF, reachF_eq arcs fl s (le_refl N), backPathF_eq arcs fl s (le_refl N)]
    rw [hs]
    by_cases hc : (reach (resV arcs fl) N s N).contains t
    · simp only [augLoop, hc, if_true]
      exact augLoop_eq_iterate arcs N s t f _ _
    · simp only [augLoop, hc, Bool.false_eq_true, if_false]
      have hc' : (reach (resV arcs fl) N s N).contains t = false := by simpa using hc
      exact (Function.iterate_fixed (by
        simp only [augStepF, reachF_eq arcs fl s (le_refl N), hc', Bool.false_eq_true,
          if_false]) f).symm
def capFlowF (x : FI) : ℕ × List ℕ :=
  let arcs := gadArcs x.1 x.2.2.2.2 0 x.2.1
  let N := x.1 + 2 * x.2.1.length
  let out := (augStepF arcs (List.range N) N x.2.2.1 x.2.2.2.1)^[x.2.2.2.2]
    (0, (keysOf arcs).map (fun key => (key, 0)))
  (out.1, if out.1 < x.2.2.2.2 then
    (reachF arcs out.2 (List.range N) x.2.2.1 N).filter (fun z => decide (z < x.1)) else [])
theorem capFlowF_eq (n : ℕ) (H : List (List ℕ × ℕ)) (u v k : ℕ) :
    capFlowF (n, H, u, v, k) = capFlowL n H u v k := by
  simp only [capFlowF, capFlowL, ← augLoop_eq_iterate, reachF_eq _ _ u (le_refl _)]
end HypRecov.IMPL.FLOW

end
section
namespace HypRecov.IMPL
structure FOps (R : Type) where
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  mul : R → R → R
  neg : R → R
  inv : R → R
  eqb : R → R → Bool
  norm : R → R
namespace FOps
variable {R R₁ R₂ : Type}
structure Hom (O₁ : FOps R₁) (O₂ : FOps R₂) (h : R₁ → R₂) : Prop where
  zero : h O₁.zero = O₂.zero
  one : h O₁.one = O₂.one
  add : ∀ a b, h (O₁.add a b) = O₂.add (h a) (h b)
  sub : ∀ a b, h (O₁.sub a b) = O₂.sub (h a) (h b)
  mul : ∀ a b, h (O₁.mul a b) = O₂.mul (h a) (h b)
  neg : ∀ a, h (O₁.neg a) = O₂.neg (h a)
  inv : ∀ a, h (O₁.inv a) = O₂.inv (h a)
  eqb : ∀ a b, O₂.eqb (h a) (h b) = O₁.eqb a b
  norm : ∀ a, h (O₁.norm a) = O₂.norm (h a)
structure Closed (O : FOps R) (P : R → Prop) : Prop where
  zero : P O.zero
  one : P O.one
  add : ∀ a b, P a → P b → P (O.add a b)
  sub : ∀ a b, P a → P b → P (O.sub a b)
  mul : ∀ a b, P a → P b → P (O.mul a b)
  neg : ∀ a, P a → P (O.neg a)
  inv : ∀ a, P a → P (O.inv a)
  norm : ∀ a, P (O.norm a)
  norm_id : ∀ a, P a → O.norm a = a
theorem Closed.norm_norm {O : FOps R} {P : R → Prop} (h : O.Closed P) (a : R) :
    O.norm (O.norm a) = O.norm a := h.norm_id _ (h.norm a)
theorem Closed.map_norm_norm {O : FOps R} {P : R → Prop} (h : O.Closed P) (l : List R) :
    (l.map O.norm).map O.norm = l.map O.norm := by
  simp [List.map_map, Function.comp_def, h.norm_norm]
end FOps
def fieldOps (K : Type) [Field K] [DecidableEq K] : FOps K where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg := (- ·)
  inv := (·⁻¹)
  eqb a b := decide (a = b)
  norm := id
section Defs
variable {R : Type} (O : FOps R)
def rEval (l : List R) (x : R) : R :=
  (l.map O.norm).reverse.foldl (fun acc a => O.add a (O.mul (O.norm x) acc)) O.zero
def rAddStep (s : List R × List R) (a : R) : List R × List R :=
  (s.1.tail, s.2 ++ [O.add a (s.1.headD O.zero)])
def rAdd' (p q : List R) : List R :=
  let s := p.foldl (rAddStep O) (q, [])
  s.2 ++ s.1
def rAdd (p q : List R) : List R := rAdd' O (p.map O.norm) (q.map O.norm)
def rNeg (p : List R) : List R := p.map fun a => O.neg (O.norm a)
def rScale (c : R) (p : List R) : List R := p.map fun a => O.mul (O.norm c) (O.norm a)
def rSub (p q : List R) : List R := rAdd O p (rNeg O q)
def rMulStep (q acc : List R) (a : R) : List R := rAdd O (rScale O a q) (O.zero :: acc)
def rMul (p q : List R) : List R := (p.map O.norm).reverse.foldl (rMulStep O q) []
def rTrimStep (acc : List R) (a : R) : List R :=
  if acc.isEmpty && O.eqb a O.zero then [] else a :: acc
def rTrim (l : List R) : List R := (l.map O.norm).reverse.foldl (rTrimStep O) []
def rDeg (p : List R) : ℕ := (rTrim O p).length - 1
def rDivStep (g : List R) (d : ℕ) (li : R) (qr : List R × List R) (a : R) : List R × List R :=
  (O.mul ((a :: qr.2).getD d O.zero) li :: qr.1,
    (rSub O (a :: qr.2) (rScale O (O.mul ((a :: qr.2).getD d O.zero) li) g)).take d)
def rDivAux (g : List R) (d : ℕ) (li : R) (f : List R) : List R × List R :=
  f.reverse.foldl (rDivStep O g d li) ([], [])
def rDivMod (f g : List R) : List R × List R :=
  if (rTrim O g).isEmpty then ([], f.map O.norm)
  else rDivAux O (rTrim O g) ((rTrim O g).length - 1)
    (O.inv ((rTrim O g).getD ((rTrim O g).length - 1) O.zero)) (f.map O.norm)
def rDiv (f g : List R) : List R := (rDivMod O f g).1
def rMod (f g : List R) : List R := (rDivMod O f g).2
def rMonic (a : List R) : List R :=
  if (rTrim O a).isEmpty then []
  else rScale O (O.inv ((rTrim O a).getD ((rTrim O a).length - 1) O.zero)) (rTrim O a)
def rGcdStep (s : List R × List R) : List R × List R :=
  if (rTrim O s.2).isEmpty then s else (s.2, rMod O s.1 s.2)
def rGcd (a b : List R) : List R :=
  rMonic O ((O.zero :: b).foldl (fun s _ => rGcdStep O s) (a.map O.norm, b.map O.norm)).1
def rDerivStep (s : R × List R) (a : R) : R × List R := (O.add s.1 O.one, s.2 ++ [O.mul s.1 a])
def rDeriv (l : List R) : List R := ((l.map O.norm).tail.foldl (rDerivStep O) (O.one, [])).2
def rSq (m b : List R) : List R := if (rTrim O m).isEmpty then [] else rMod O (rMul O b b) m
def rPowG (m : List R) (bit : Bool) (b r : List R) : List R :=
  if bit then (if (rTrim O m).isEmpty then [] else rMod O (rMul O b r) m) else r
def rIter (m b : List R) (rest : List Bool) : List R := rest.foldl (fun c _ => rSq O m c) b
def rPowStep (m b : List R) (s : List R × List Bool) (_ : Bool) : List R × List Bool :=
  (rPowG O m (s.2.headD false) (rIter O m b s.2.tail) s.1, s.2.tail)
def rPowBits (m b : List R) (bs : List Bool) : List R :=
  (bs.reverse.foldl (rPowStep O m b) (rMod O [O.one] m, bs.reverse)).1
def rPowMod (f : List R) (e : ℕ) (m : List R) : List R :=
  if (rTrim O m).isEmpty then [] else rPowBits O m (rMod O f m) e.bits
def rFromRootsStep (acc : List R) (z : R) : List R := rMul O [O.neg z, O.one] acc
def rFromRoots (zs : List R) : List R := (zs.map O.norm).reverse.foldl (rFromRootsStep O) [O.one]
end Defs
section Field
open HypRecov.LA
variable {K : Type} [Field K] [DecidableEq K]
@[simp] theorem fieldOps_norm : (fieldOps K).norm = id := rfl
theorem map_norm_field (l : List K) : l.map (fieldOps K).norm = l := by simp
theorem rEval_field (l : List K) (x : K) : rEval (fieldOps K) l x = pEval l x := by
  unfold rEval
  rw [map_norm_field, List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, pEval, ← ih]; rfl
theorem pAdd_nil_right (p : List K) : pAdd p [] = p := by cases p <;> rfl
theorem rAdd'_field_aux (p q acc : List K) :
    (p.foldl (rAddStep (fieldOps K)) (q, acc)).2 ++ (p.foldl (rAddStep (fieldOps K)) (q, acc)).1 =
      acc ++ pAdd p q := by
  induction p generalizing q acc with
  | nil => simp [pAdd]
  | cons a p ih =>
    rw [List.foldl_cons, rAddStep, ih]
    cases q with
    | nil =>
      simp only [List.tail_nil, List.headD_nil, pAdd, pAdd_nil_right, List.append_assoc,
        List.singleton_append]
      show acc ++ (a + 0) :: p = _
      rw [add_zero]
    | cons b q => simp [pAdd]; rfl
theorem rAdd_field (p q : List K) : rAdd (fieldOps K) p q = pAdd p q := by
  unfold rAdd rAdd'
  rw [map_norm_field, map_norm_field]
  simpa using rAdd'_field_aux p q []
theorem rNeg_field (p : List K) : rNeg (fieldOps K) p = pNeg p := rfl
theorem rScale_field (c : K) (p : List K) : rScale (fieldOps K) c p = pScale c p := rfl
theorem rSub_field (p q : List K) : rSub (fieldOps K) p q = pSub p q := by
  rw [rSub, rAdd_field, rNeg_field]; rfl
theorem rMul_field (p q : List K) : rMul (fieldOps K) p q = pMul p q := by
  unfold rMul
  rw [map_norm_field, List.foldl_reverse]
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.foldr_cons, ih, pMul, rMulStep, rAdd_field, rScale_field]; rfl
theorem rTrim_field (l : List K) : rTrim (fieldOps K) l = pTrim l := by
  unfold rTrim
  rw [map_norm_field, List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, ih, pTrim, rTrimStep]
    simp only [fieldOps, Bool.and_eq_true, decide_eq_true_eq]
theorem rDeg_field (p : List K) : rDeg (fieldOps K) p = pDeg p := by
  rw [rDeg, rTrim_field]; rfl
theorem rDivAux_field (g : List K) (d : ℕ) (li : K) (f : List K) :
    rDivAux (fieldOps K) g d li f = pDivAux g d li f := by
  unfold rDivAux
  rw [List.foldl_reverse]
  induction f with
  | nil => rfl
  | cons a f ih =>
    rw [List.foldr_cons, ih, pDivAux, rDivStep, rSub_field, rScale_field]; rfl
theorem rDivMod_field (f g : List K) : rDivMod (fieldOps K) f g = pDivMod f g := by
  unfold rDivMod pDivMod
  dsimp only
  rw [rTrim_field, map_norm_field]
  split_ifs
  · rfl
  · exact rDivAux_field _ _ _ _
theorem rDiv_field (f g : List K) : rDiv (fieldOps K) f g = pDiv f g := by
  rw [rDiv, rDivMod_field]; rfl
theorem rMod_field (f g : List K) : rMod (fieldOps K) f g = pMod f g := by
  rw [rMod, rDivMod_field]; rfl
theorem rMonic_field (a : List K) : rMonic (fieldOps K) a = pMonic a := by
  unfold rMonic pMonic
  dsimp only
  rw [rTrim_field]
  split_ifs
  · rfl
  · rw [rScale_field]; rfl
theorem pGcdAux_of_isEmpty (n : ℕ) (a b : List K) (h : (pTrim b).isEmpty) :
    pGcdAux n a b = a := by
  cases n <;> simp [pGcdAux, h]
theorem rGcdIter_field (L : List K) (a b : List K) :
    (L.foldl (fun s _ => rGcdStep (fieldOps K) s) (a, b)).1 = pGcdAux L.length a b := by
  induction L generalizing a b with
  | nil => rfl
  | cons x L ih =>
    rw [List.foldl_cons, List.length_cons]
    by_cases h : (pTrim b).isEmpty
    · have hs : rGcdStep (fieldOps K) (a, b) = (a, b) := by
        simp only [rGcdStep, rTrim_field, h, if_true]
      rw [hs, ih, pGcdAux_of_isEmpty _ _ _ h, pGcdAux_of_isEmpty _ _ _ h]
    · have hs : rGcdStep (fieldOps K) (a, b) = (b, pMod a b) := by
        simp only [rGcdStep, rTrim_field, h, if_false, rMod_field, Bool.false_eq_true]
      rw [hs, ih]
      simp [pGcdAux, h]
theorem rGcd_field (a b : List K) : rGcd (fieldOps K) a b = pGcd a b := by
  unfold rGcd pGcd
  rw [map_norm_field, map_norm_field, rGcdIter_field, rMonic_field]
  rfl
theorem rDeriv_aux (m : K) (l acc : List K) :
    (l.foldl (rDerivStep (fieldOps K)) (m, acc)).2 = acc ++ pDerivAux m l := by
  induction l generalizing m acc with
  | nil => simp [pDerivAux]
  | cons a l ih =>
    rw [List.foldl_cons, rDerivStep, ih]
    simp [pDerivAux, fieldOps]
theorem rDeriv_field (l : List K) : rDeriv (fieldOps K) l = pDeriv l := by
  unfold rDeriv
  rw [map_norm_field, rDeriv_aux]
  cases l <;> simp [pDeriv, pDerivAux, fieldOps]
theorem rSq_field {m : List K} (hm : ¬(pTrim m).isEmpty) (b : List K) :
    rSq (fieldOps K) m b = pMod (pMul b b) m := by
  rw [rSq, rTrim_field, if_neg hm, rMul_field, rMod_field]
theorem rIter_field {m : List K} (hm : ¬(pTrim m).isEmpty) (b : List K) (rest : List Bool) :
    rIter (fieldOps K) m b rest = (fun c => pMod (pMul c c) m)^[rest.length] b := by
  unfold rIter
  induction rest generalizing b with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons, ih, rSq_field hm, List.length_cons, Function.iterate_succ_apply]
theorem rPowStep_shift {m : List K} (hm : ¬(pTrim m).isEmpty) (b : List K) (x : Bool)
    (ys : List Bool) :
    ∀ (ys2 : List Bool) (r : List K), ys2.length = ys.length →
      ys.foldl (rPowStep (fieldOps K) m b) (r, ys2 ++ [x]) =
        ((ys.foldl (rPowStep (fieldOps K) m (rSq (fieldOps K) m b)) (r, ys2)).1, [x]) := by
  induction ys with
  | nil => intro ys2 r h; rw [List.length_nil, List.length_eq_zero_iff] at h; subst h; rfl
  | cons y ys ih =>
    intro ys2 r h
    cases ys2 with
    | nil => simp at h
    | cons z ys2 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [List.foldl_cons, List.foldl_cons]
      have hstep : rPowStep (fieldOps K) m b (r, z :: ys2 ++ [x]) y =
          ((rPowStep (fieldOps K) m (rSq (fieldOps K) m b) (r, z :: ys2) y).1, ys2 ++ [x]) := by
        simp only [rPowStep, List.cons_append, List.tail_cons, List.headD_cons]
        rw [rIter_field hm, rIter_field hm, List.length_append, List.length_singleton,
          Function.iterate_succ_apply, rSq_field hm]
      rw [hstep, ih ys2 _ h]
      rfl
theorem rPowBits_field {m : List K} (hm : ¬(pTrim m).isEmpty) (b : List K) (bs : List Bool) :
    rPowBits (fieldOps K) m b bs = pPowBits m b bs := by
  induction bs generalizing b with
  | nil => simp only [rPowBits, List.reverse_nil, List.foldl_nil, pPowBits, rMod_field]; rfl
  | cons x xs ih =>
    unfold rPowBits
    rw [List.reverse_cons, List.foldl_append,
      rPowStep_shift hm b x xs.reverse xs.reverse _ rfl]
    have h1 : (xs.reverse.foldl (rPowStep (fieldOps K) m (rSq (fieldOps K) m b))
        (rMod (fieldOps K) [(fieldOps K).one] m, xs.reverse)).1 =
        rPowBits (fieldOps K) m (rSq (fieldOps K) m b) xs := rfl
    simp only [List.foldl_cons, List.foldl_nil, rPowStep, List.headD_cons, List.tail_cons]
    rw [h1, ih, rSq_field hm]
    simp only [rPowG, rIter, List.foldl_nil, pPowBits, rMod_field, rMul_field, rTrim_field, hm,
      if_false, Bool.false_eq_true]
theorem rPowMod_field (f : List K) (e : ℕ) (m : List K) :
    rPowMod (fieldOps K) f e m = pPowMod f e m := by
  unfold rPowMod pPowMod
  rw [rTrim_field, rMod_field]
  split_ifs with hm
  · rfl
  · exact rPowBits_field hm _ _
theorem rFromRoots_field (zs : List K) : rFromRoots (fieldOps K) zs = pFromRoots zs := by
  unfold rFromRoots pFromRoots
  rw [map_norm_field, List.foldl_reverse]
  induction zs with
  | nil => rfl
  | cons z zs ih => rw [List.foldr_cons, List.foldr_cons, ih, rFromRootsStep, rMul_field]; rfl
end Field
end HypRecov.IMPL

end
section
namespace HypRecov.IMPL
namespace FOps
variable {R : Type}
def restrict (O : FOps R) (P : R → Prop) (hc : O.Closed P) : FOps {r // P r} where
  zero := ⟨O.zero, hc.zero⟩
  one := ⟨O.one, hc.one⟩
  add a b := ⟨O.add a.1 b.1, hc.add _ _ a.2 b.2⟩
  sub a b := ⟨O.sub a.1 b.1, hc.sub _ _ a.2 b.2⟩
  mul a b := ⟨O.mul a.1 b.1, hc.mul _ _ a.2 b.2⟩
  neg a := ⟨O.neg a.1, hc.neg _ a.2⟩
  inv a := ⟨O.inv a.1, hc.inv _ a.2⟩
  eqb a b := O.eqb a.1 b.1
  norm a := ⟨O.norm a.1, hc.norm _⟩
theorem hom_restrict (O : FOps R) (P : R → Prop) (hc : O.Closed P) :
    (O.restrict P hc).Hom O Subtype.val :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ => rfl⟩
theorem exists_lift {O : FOps R} {P : R → Prop} (hc : O.Closed P) (l : List R) :
    ∃ l' : List {r // P r}, l'.map Subtype.val = l.map O.norm :=
  ⟨l.map fun a => ⟨O.norm a, hc.norm a⟩, by simp⟩
end FOps
open FOps
section Map
variable {R₁ R₂ : Type} {O₁ : FOps R₁} {O₂ : FOps R₂} {h : R₁ → R₂} (hh : O₁.Hom O₂ h)
include hh
omit hh in
theorem foldl_map_hom' {σ₁ σ₂ α₁ α₂ : Type} (H : σ₁ → σ₂) (k : α₁ → α₂) (g₁ : σ₁ → α₁ → σ₁)
    (g₂ : σ₂ → α₂ → σ₂) (hg : ∀ s a, g₂ (H s) (k a) = H (g₁ s a)) (l : List α₁) (s : σ₁) :
    (l.map k).foldl g₂ (H s) = H (l.foldl g₁ s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.foldl_cons, hg, ih]
theorem map_norm_hom (l : List R₁) : (l.map h).map O₂.norm = (l.map O₁.norm).map h := by
  simp [List.map_map, Function.comp_def, hh.norm]
theorem headD_map_hom (l : List R₁) : (l.map h).headD O₂.zero = h (l.headD O₁.zero) := by
  rw [← hh.zero, List.headD_map]
theorem getD_map_hom (l : List R₁) (i : ℕ) : (l.map h).getD i O₂.zero = h (l.getD i O₁.zero) := by
  rw [← hh.zero, List.getD_map]
theorem rEval_map (l : List R₁) (x : R₁) : rEval O₂ (l.map h) (h x) = h (rEval O₁ l x) := by
  unfold rEval
  rw [map_norm_hom hh, ← List.map_reverse, ← hh.zero]
  exact foldl_map_hom' h h _ _ (fun s a => by rw [← hh.norm, ← hh.mul, ← hh.add]) _ _
theorem rAdd'_map (p q : List R₁) : rAdd' O₂ (p.map h) (q.map h) = (rAdd' O₁ p q).map h := by
  unfold rAdd'
  have := foldl_map_hom' (fun s : List R₁ × List R₁ => (s.1.map h, s.2.map h)) h
    (rAddStep O₁) (rAddStep O₂) (fun s a => by
      simp only [rAddStep, List.map_tail, List.map_append, List.map_cons, List.map_nil,
        headD_map_hom hh, hh.add]) p (q, [])
  simp only [List.map_nil] at this
  rw [this]
  simp
theorem rAdd_map (p q : List R₁) : rAdd O₂ (p.map h) (q.map h) = (rAdd O₁ p q).map h := by
  unfold rAdd
  rw [map_norm_hom hh, map_norm_hom hh, rAdd'_map hh]
theorem rNeg_map (p : List R₁) : rNeg O₂ (p.map h) = (rNeg O₁ p).map h := by
  simp [rNeg, List.map_map, Function.comp_def, hh.norm, hh.neg]
theorem rScale_map (c : R₁) (p : List R₁) : rScale O₂ (h c) (p.map h) = (rScale O₁ c p).map h := by
  simp [rScale, List.map_map, Function.comp_def, hh.norm, hh.mul]
theorem rSub_map (p q : List R₁) : rSub O₂ (p.map h) (q.map h) = (rSub O₁ p q).map h := by
  rw [rSub, rNeg_map hh, rAdd_map hh, rSub]
theorem rMul_map (p q : List R₁) : rMul O₂ (p.map h) (q.map h) = (rMul O₁ p q).map h := by
  unfold rMul
  rw [map_norm_hom hh, ← List.map_reverse]
  exact foldl_map_hom' (List.map h) h _ _ (fun s a => by
    simp only [rMulStep]
    rw [rScale_map hh, ← hh.zero, ← List.map_cons, rAdd_map hh]) _ []
theorem rTrim_map (l : List R₁) : rTrim O₂ (l.map h) = (rTrim O₁ l).map h := by
  unfold rTrim
  rw [map_norm_hom hh, ← List.map_reverse]
  exact foldl_map_hom' (List.map h) h _ _ (fun s a => by
    simp only [rTrimStep, List.isEmpty_map, ← hh.zero, hh.eqb]
    split_ifs <;> simp) _ []
theorem rDeg_map (p : List R₁) : rDeg O₂ (p.map h) = rDeg O₁ p := by
  rw [rDeg, rTrim_map hh, List.length_map, rDeg]
theorem rDivAux_map (g : List R₁) (dd : ℕ) (li : R₁) (f : List R₁) :
    rDivAux O₂ (g.map h) dd (h li) (f.map h) =
      ((rDivAux O₁ g dd li f).1.map h, (rDivAux O₁ g dd li f).2.map h) := by
  unfold rDivAux
  rw [← List.map_reverse]
  exact foldl_map_hom' (fun s : List R₁ × List R₁ => (s.1.map h, s.2.map h)) h _ _
    (fun s a => by
      simp only [rDivStep]
      rw [← List.map_cons, getD_map_hom hh, ← hh.mul, rScale_map hh, rSub_map hh, ← List.map_take]
      rfl) _ ([], [])
theorem rDivMod_map (f g : List R₁) :
    rDivMod O₂ (f.map h) (g.map h) = ((rDivMod O₁ f g).1.map h, (rDivMod O₁ f g).2.map h) := by
  unfold rDivMod
  rw [rTrim_map hh, List.isEmpty_map, List.length_map, getD_map_hom hh, ← hh.inv,
    map_norm_hom hh]
  split_ifs
  · simp
  · exact rDivAux_map hh _ _ _ _
theorem rDiv_map (f g : List R₁) : rDiv O₂ (f.map h) (g.map h) = (rDiv O₁ f g).map h := by
  rw [rDiv, rDivMod_map hh]; rfl
theorem rMod_map (f g : List R₁) : rMod O₂ (f.map h) (g.map h) = (rMod O₁ f g).map h := by
  rw [rMod, rDivMod_map hh]; rfl
theorem rMonic_map (a : List R₁) : rMonic O₂ (a.map h) = (rMonic O₁ a).map h := by
  unfold rMonic
  rw [rTrim_map hh, List.isEmpty_map, List.length_map, getD_map_hom hh, ← hh.inv]
  split_ifs
  · rfl
  · exact rScale_map hh _ _
theorem rGcd_map (a b : List R₁) : rGcd O₂ (a.map h) (b.map h) = (rGcd O₁ a b).map h := by
  unfold rGcd
  rw [map_norm_hom hh, map_norm_hom hh, ← hh.zero, ← List.map_cons]
  have := foldl_map_hom' (fun s : List R₁ × List R₁ => (s.1.map h, s.2.map h)) h
    (fun s _ => rGcdStep O₁ s) (fun s _ => rGcdStep O₂ s) (fun s a => by
      simp only [rGcdStep, rTrim_map hh, List.isEmpty_map]
      split_ifs
      · rfl
      · rw [rMod_map hh]) (O₁.zero :: b) (a.map O₁.norm, b.map O₁.norm)
  rw [this, rMonic_map hh]
theorem rDeriv_map (l : List R₁) : rDeriv O₂ (l.map h) = (rDeriv O₁ l).map h := by
  unfold rDeriv
  rw [map_norm_hom hh, ← List.map_tail, ← hh.one]
  have := foldl_map_hom' (fun s : R₁ × List R₁ => (h s.1, s.2.map h)) h
    (rDerivStep O₁) (rDerivStep O₂) (fun s a => by
      simp only [rDerivStep, List.map_append, List.map_cons, List.map_nil, hh.add, hh.mul, hh.one])
    (l.map O₁.norm).tail (O₁.one, [])
  simp only [List.map_nil] at this
  rw [this]
theorem rSq_map (m b : List R₁) : rSq O₂ (m.map h) (b.map h) = (rSq O₁ m b).map h := by
  unfold rSq
  rw [rTrim_map hh, List.isEmpty_map, rMul_map hh, rMod_map hh]
  split_ifs <;> rfl
theorem rIter_map (m b : List R₁) (rest : List Bool) :
    rIter O₂ (m.map h) (b.map h) rest = (rIter O₁ m b rest).map h := by
  unfold rIter
  induction rest generalizing b with
  | nil => rfl
  | cons x rest ih => rw [List.foldl_cons, List.foldl_cons, rSq_map hh, ih]
theorem rPowBits_map (m b : List R₁) (bs : List Bool) :
    rPowBits O₂ (m.map h) (b.map h) bs = (rPowBits O₁ m b bs).map h := by
  unfold rPowBits
  have h1 : rMod O₂ [O₂.one] (m.map h) = (rMod O₁ [O₁.one] m).map h := by
    rw [← rMod_map hh, List.map_singleton, hh.one]
  rw [h1]
  have := foldl_map_hom' (fun s : List R₁ × List Bool => (s.1.map h, s.2)) id
    (rPowStep O₁ m b) (rPowStep O₂ (m.map h) (b.map h)) (fun s a => by
      simp only [rPowStep, rPowG, rIter_map hh, id, rTrim_map hh, List.isEmpty_map]
      split_ifs
      · rfl
      · rw [rMul_map hh, rMod_map hh]
      · rfl) bs.reverse (rMod O₁ [O₁.one] m, bs.reverse)
  rw [List.map_id] at this
  exact congrArg Prod.fst this
theorem rPowMod_map (f : List R₁) (e : ℕ) (m : List R₁) :
    rPowMod O₂ (f.map h) e (m.map h) = (rPowMod O₁ f e m).map h := by
  unfold rPowMod
  rw [rTrim_map hh, List.isEmpty_map, rMod_map hh]
  split_ifs
  · rfl
  · exact rPowBits_map hh _ _ _
theorem rFromRoots_map (zs : List R₁) : rFromRoots O₂ (zs.map h) = (rFromRoots O₁ zs).map h := by
  unfold rFromRoots
  rw [map_norm_hom hh, ← List.map_reverse]
  have h1 : [O₂.one] = [O₁.one].map h := by simp [hh.one]
  rw [h1]
  exact foldl_map_hom' (List.map h) h _ _ (fun s a => by
    simp only [rFromRootsStep]
    rw [show [O₂.neg (h a), O₂.one] = [O₁.neg a, O₁.one].map h by simp [hh.neg, hh.one],
      rMul_map hh]) _ _
end Map
section Valid
variable {R : Type} {O : FOps R} {P : R → Prop} (hc : O.Closed P)
include hc
theorem rAdd_renorm (p q : List R) : rAdd O (p.map O.norm) (q.map O.norm) = rAdd O p q := by
  simp only [rAdd, hc.map_norm_norm]
theorem rTrim_renorm (l : List R) : rTrim O (l.map O.norm) = rTrim O l := by
  simp only [rTrim, hc.map_norm_norm]
theorem rMul_renorm (p q : List R) : rMul O (p.map O.norm) (q.map O.norm) = rMul O p q := by
  unfold rMul rMulStep rScale
  simp only [hc.map_norm_norm, List.map_map, Function.comp_def, hc.norm_norm]
theorem rDivMod_renorm (f g : List R) :
    rDivMod O (f.map O.norm) (g.map O.norm) = rDivMod O f g := by
  unfold rDivMod
  simp only [rTrim_renorm hc, hc.map_norm_norm]
theorem rMod_renorm (f g : List R) : rMod O (f.map O.norm) (g.map O.norm) = rMod O f g := by
  rw [rMod, rDivMod_renorm hc, rMod]
theorem valid_of_lift (F : FOps R → List R → List R)
    (hF : ∀ (l' : List {r // P r}), ∃ out : List {r // P r}, F O (l'.map Subtype.val) = out.map Subtype.val)
    (hren : ∀ l, F O (l.map O.norm) = F O l) (l : List R) : ∀ e ∈ F O l, P e := by
  obtain ⟨l', hl'⟩ := exists_lift hc l
  obtain ⟨out, hout⟩ := hF l'
  rw [← hren, ← hl', hout]
  intro e he
  obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
  exact e'.2
theorem rAdd_valid (p q : List R) : ∀ e ∈ rAdd O p q, P e := by
  obtain ⟨p', hp⟩ := exists_lift hc p
  obtain ⟨q', hq⟩ := exists_lift hc q
  rw [← rAdd_renorm hc, ← hp, ← hq, rAdd_map (hom_restrict O P hc)]
  intro e he; obtain ⟨e', -, rfl⟩ := List.mem_map.1 he; exact e'.2
theorem rNeg_valid (p : List R) : ∀ e ∈ rNeg O p, P e := by
  intro e he
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 he
  exact hc.neg _ (hc.norm _)
theorem rScale_valid (c : R) (p : List R) : ∀ e ∈ rScale O c p, P e := by
  intro e he
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 he
  exact hc.mul _ _ (hc.norm _) (hc.norm _)
theorem rSub_valid (p q : List R) : ∀ e ∈ rSub O p q, P e := rAdd_valid hc _ _
theorem rMul_valid (p q : List R) : ∀ e ∈ rMul O p q, P e := by
  obtain ⟨p', hp⟩ := exists_lift hc p
  obtain ⟨q', hq⟩ := exists_lift hc q
  rw [← rMul_renorm hc, ← hp, ← hq, rMul_map (hom_restrict O P hc)]
  intro e he; obtain ⟨e', -, rfl⟩ := List.mem_map.1 he; exact e'.2
theorem rTrim_valid (l : List R) : ∀ e ∈ rTrim O l, P e := by
  obtain ⟨l', hl⟩ := exists_lift hc l
  rw [← rTrim_renorm hc, ← hl, rTrim_map (hom_restrict O P hc)]
  intro e he; obtain ⟨e', -, rfl⟩ := List.mem_map.1 he; exact e'.2
theorem rDivMod_valid (f g : List R) :
    (∀ e ∈ (rDivMod O f g).1, P e) ∧ (∀ e ∈ (rDivMod O f g).2, P e) := by
  obtain ⟨f', hf⟩ := exists_lift hc f
  obtain ⟨g', hg⟩ := exists_lift hc g
  rw [← rDivMod_renorm hc, ← hf, ← hg, rDivMod_map (hom_restrict O P hc)]
  constructor <;>
  · intro e he; obtain ⟨e', -, rfl⟩ := List.mem_map.1 he; exact e'.2
theorem rMod_valid (f g : List R) : ∀ e ∈ rMod O f g, P e := (rDivMod_valid hc f g).2
end Valid
end HypRecov.IMPL

end
section
open HypRecov.GF
namespace HypRecov.IMPL
def gfFit (l : ℕ) (bs : List Bool) : List Bool := (bs ++ List.replicate (d l) false).take (d l)
theorem length_gfFit (l : ℕ) (bs : List Bool) : (gfFit l bs).length = d l := by
  simp [gfFit]
theorem gfFit_of_length {l : ℕ} {bs : List Bool} (h : bs.length = d l) : gfFit l bs = bs := by
  rw [gfFit, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
theorem gfFit_gfFit (l : ℕ) (bs : List Bool) : gfFit l (gfFit l bs) = gfFit l bs :=
  gfFit_of_length (length_gfFit l bs)
abbrev GFB (l : ℕ) : Type := HypRecov.SYN.G l
namespace GFB
variable {l : ℕ}
def mkB (l : ℕ) (bs : List Bool) : GFB l := ⟨gfFit l bs, length_gfFit l bs⟩
theorem ext {x y : GFB l} (h : x.1 = y.1) : x = y := Subtype.ext h
@[simp] theorem mkB_val (x : GFB l) : mkB l x.1 = x := ext (gfFit_of_length x.2)
@[simp] theorem val_mkB (bs : List Bool) : (mkB l bs).1 = gfFit l bs := rfl
@[simp] theorem val_zero : (0 : GFB l).1 = gfZero l := rfl
@[simp] theorem val_one : (1 : GFB l).1 = gfOne l := rfl
@[simp] theorem val_add (x y : GFB l) : (x + y).1 = gfAdd x.1 y.1 := rfl
@[simp] theorem val_neg (x : GFB l) : (-x).1 = x.1 := rfl
@[simp] theorem val_sub (x y : GFB l) : (x - y).1 = gfAdd x.1 y.1 := rfl
@[simp] theorem val_mul (x y : GFB l) : (x * y).1 = gfMul l x.1 y.1 := rfl
@[simp] theorem val_inv (x : GFB l) : (x⁻¹).1 = gfInv l x.1 := rfl
@[simp] theorem val_pow (x : GFB l) (n : ℕ) : (x ^ n).1 = gfPow l x.1 n := rfl
theorem decide_eq (x y : GFB l) : decide (x = y) = gfEq x.1 y.1 := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, gfEq, beq_iff_eq]
  exact ⟨fun h => h ▸ rfl, fun h => ext h⟩
end GFB
noncomputable abbrev gfbEquiv (l : ℕ) : GFB l ≃+* F l := HypRecov.SYN.equivF l
theorem gfbEquiv_apply (l : ℕ) (x : GFB l) : gfbEquiv l x = toF l x.1 := rfl
theorem gfbEquiv_mkB {l : ℕ} {bs : List Bool} (h : bs.length = d l) :
    gfbEquiv l (GFB.mkB l bs) = toF l bs := by
  rw [gfbEquiv_apply, GFB.val_mkB, gfFit_of_length h]
example : ((GFB.mkB 1 [true, true, false, true]) * (GFB.mkB 1 [true, true, false, true])⁻¹ :
    GFB 1).1 = gfOne 1 := by decide
end HypRecov.IMPL

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FLOW
open HypRecov.FLOW
def relKL (n : ℕ) (H : List (List ℕ × ℕ)) (k x y : ℕ) : Bool :=
  decide (x = y) || decide ((capFlowL n H x y k).1 = k)
def leadL (n : ℕ) (H : List (List ℕ × ℕ)) (k y : ℕ) : ℕ :=
  (List.range n).reverse.foldl (fun acc x => if relKL n H k x y then x else acc) y
def pairsL (n : ℕ) (H : List (List ℕ × ℕ)) (k : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map fun y => (y, leadL n H k y)
def clsOfPairs (P : List (ℕ × ℕ)) : List (List ℕ) :=
  (P.filter fun p => decide (p.2 = p.1)).map fun p => (P.filter fun q => decide (q.2 = p.1)).map Prod.fst
def classesKL (n : ℕ) (H : List (List ℕ × ℕ)) (k : ℕ) : List (List ℕ) := clsOfPairs (pairsL n H k)
def bigClassesKL (n : ℕ) (H : List (List ℕ × ℕ)) (k : ℕ) : List (List ℕ) :=
  (classesKL n H k).filter fun C => decide (2 ≤ C.length)
theorem foldr_ite_eq_find {α : Type} (p : α → Bool) (a : α) : ∀ l : List α,
    l.foldr (fun x acc => if p x then x else acc) a = (l.find? p).getD a
  | [] => rfl
  | x :: l => by
    rw [List.foldr_cons, List.find?_cons, foldr_ite_eq_find p a l]
    cases p x <;> rfl
theorem leadL_eq (n : ℕ) (H : List (List ℕ × ℕ)) (k y : ℕ) :
    leadL n H k y = ((List.range n).find? fun x => relKL n H k x y).getD y := by
  rw [leadL, List.foldl_reverse]
  exact foldr_ite_eq_find _ _ _
theorem leadL_spec (n : ℕ) (H : List (List ℕ × ℕ)) (k y : ℕ) (hy : y < n) :
    leadL n H k y < n ∧ relKL n H k (leadL n H k y) y = true ∧
      ∀ z < leadL n H k y, relKL n H k z y = false := by
  rw [leadL_eq]
  cases h : (List.range n).find? fun x => relKL n H k x y with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp [relKL]) (h y (List.mem_range.2 hy))
  | some i =>
    rw [List.find?_range_eq_some] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨List.mem_range.1 h2, h1, fun z hz => ?_⟩
    simpa using h3 z hz
theorem leadL_mem (n : ℕ) (H : List (List ℕ × ℕ)) (k y : ℕ) : leadL n H k y = y ∨ leadL n H k y < n := by
  rw [leadL_eq]
  cases h : (List.range n).find? fun x => relKL n H k x y with
  | none => exact Or.inl rfl
  | some i =>
    rw [List.find?_range_eq_some] at h
    exact Or.inr (List.mem_range.1 h.2.1)
theorem clsOfPairs_map (l : List ℕ) (f : ℕ → ℕ) :
    clsOfPairs (l.map fun y => (y, f y)) =
      (l.filter fun x => decide (f x = x)).map fun x => l.filter fun y => decide (f y = x) := by
  simp only [clsOfPairs, List.filter_map, List.map_map, Function.comp_def, List.map_id_fun', id]
theorem classesKL_alt (n : ℕ) (H : List (List ℕ × ℕ)) (k : ℕ) :
    classesKL n H k = ((List.range n).filter fun x => decide (leadL n H k x = x)).map
      fun x => (List.range n).filter fun y => decide (leadL n H k y = x) :=
  clsOfPairs_map _ _
section spec
variable {n : ℕ} (H : List (Finset (Fin n) × ℕ)) (k : ℕ)
theorem relKL_val (x y : Fin n) : relKL n (toLH H) k x.val y.val = relK H k x y := by
  unfold relKL relK capFlow
  congr 1
  exact decide_eq_decide.2 Fin.val_inj
theorem relK_equiv : Equivalence (fun x y : Fin n => relK H k x y = true) := by
  rw [relK_eq]; exact relLam_equivalence _ _
theorem lead_fin (y : Fin n) : ∃ m : Fin n, leadL n (toLH H) k y.val = m.val ∧ relK H k m y = true ∧
    ∀ z : Fin n, z < m → relK H k z y = false := by
  obtain ⟨h1, h2, h3⟩ := leadL_spec n (toLH H) k y.val y.isLt
  refine ⟨⟨_, h1⟩, rfl, ?_, fun z hz => ?_⟩
  · rw [← relKL_val]; exact h2
  · rw [← relKL_val]; exact h3 z.val hz
theorem lead_self_iff (x : Fin n) : leadL n (toLH H) k x.val = x.val ↔
    ∀ y : Fin n, y < x → relK H k y x = false := by
  obtain ⟨m, hm, h1, h2⟩ := lead_fin H k x
  rw [hm, Fin.val_inj]
  constructor
  · rintro rfl; exact h2
  · intro h
    rcases lt_trichotomy m x with hlt | heq | hgt
    · exact absurd h1 (by rw [h m hlt]; simp)
    · exact heq
    · exact absurd ((relK_equiv H k).refl x) (by rw [h2 x hgt]; simp)
theorem lead_eq_iff (x : Fin n) (hx : ∀ y : Fin n, y < x → relK H k y x = false) (y : Fin n) :
    leadL n (toLH H) k y.val = x.val ↔ relK H k x y = true := by
  obtain ⟨m, hm, h1, h2⟩ := lead_fin H k y
  rw [hm, Fin.val_inj]
  have he := relK_equiv H k
  constructor
  · rintro rfl; exact h1
  · intro hxy
    rcases lt_trichotomy m x with hlt | heq | hgt
    · have : relK H k m x = true := he.trans h1 (he.symm hxy)
      rw [hx m hlt] at this; simp at this
    · exact heq
    · rw [h2 x hgt] at hxy; simp at hxy
theorem classesKL_eq : classesKL n (toLH H) k = (classesK H k).map (List.map Fin.val) := by
  rw [classesKL_alt, ← List.map_coe_finRange_eq_range, classesK, classesOf, List.filter_map,
    List.map_map, List.map_map]
  have hf : ((List.finRange n).filter ((fun x => decide (leadL n (toLH H) k x = x)) ∘ Fin.val)) =
      (List.finRange n).filter (fun x => (List.finRange n).all
        (fun y => !(decide (y < x) && relK H k y x))) := by
    refine List.filter_congr fun x _ => ?_
    simp only [Function.comp_apply]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, lead_self_iff]
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.and_eq_false_imp, decide_eq_true_eq]
  rw [hf]
  refine List.map_congr_left fun x hx => ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, List.all_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, Bool.and_eq_false_imp, decide_eq_true_eq, true_implies] at hx
  simp only [Function.comp_apply]
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun y _ => ?_
  simp only [Function.comp_apply]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, lead_eq_iff H k x hx]
theorem bigClassesKL_eq : bigClassesKL n (toLH H) k = (bigClassesK H k).map (List.map Fin.val) := by
  rw [bigClassesKL, classesKL_eq, bigClassesK, List.filter_map]
  congr 1
  refine List.filter_congr fun C _ => ?_
  simp
end spec
end HypRecov.IMPL.FLOW

end


