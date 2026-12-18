-- Prove2me | Definitions.hex_3e.hex_cb.Def_OptCorrEqEFG_R2K_A
-- name    : OptCorrEqEFG_R2K_A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:22:13.214622+00:00
-- url     : https://prove2.me/theorems/3ecbf27f-65f1-54b0-9b9e-89d56926dc3b
-- title:
--   ETR ≤ bilinear feasibility: parser, gate system, simplex rescaling
-- statement:
--   Proof library for the polynomial-time reduction from the existential theory of the reals to bilinear feasibility on two simplices, given the Basu–Roy ball bound. It contains an iterative parser for codes of existential real sentences; the gate system, in which every subformula gets a value vanishing iff the subformula holds and a value vanishing iff it fails; and the quadratic system on the corner simplex obtained by splitting each unknown into rescaled positive and negative parts, with the scale $\sigma=2^{-2^{L+1}}$ produced by a repeated-squaring chain $4s_0=1$, $s_{l+1}=s_l^2$. It proves that, under the ball bound, the gate system is solvable iff the homogenised bilinear system is feasible on two simplices.
-- source:
--   Schaefer and Stefankovic, Fixed points, Nash equilibria, and the existential theory of the reals, Theory Comput. Syst. 60 (2017), Lemma 3.2; Berthelsen and Hansen, arXiv:2001.05196, Proposition 2 and Lemma 1, pp. 6-8; used for Theorem 2 of Cheval et al., arXiv:2507.11509v2

import Definitions.hex_e4.hex_ce.Def_OptCorrEqEFG_QuadSimplex
import Definitions.hex_b9.hex_11.Def_QuasiStrictNE_Supplement_ERComplete
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
section PK_Sol2_Iface
set_option autoImplicit false
namespace OptCorrEqEFG.R2
open ApproxPolySatCH.Main ApproxPolySatCH.Main.Supplement OptCorrEqEFG.BilinearGame
abbrev Bits := List Bool
def rdLen (l : Bits) : ℕ := l.idxOf false
def rdVal (l : Bits) : ℕ := Turing.MultiTapeTM.ofBits ((l.drop (rdLen l + 1)).take (rdLen l))
def rdRest (l : Bits) : Bits := l.drop (2 * rdLen l + 1)
def rdOk (l : Bits) : Bool :=
  decide (2 * rdLen l + 1 ≤ l.length) && (rdLen l == 0 || l.getD (2 * rdLen l) false)
abbrev Task := ℕ × ℕ × Bool
abbrev Rec := ℕ × Bool × ℕ × ℕ × ℕ
abbrev PState := List Task × List Rec × Bool
def offOf (p : ℕ) (l r : Bits) : ℕ := p + (l.length - r.length)
def step (w : Bits) (nv : ℕ) (st : PState) : PState :=
  if st.1 = [] then st else
  let t : Task := st.1.headD (0, 0, false)
  let rest := st.1.tail
  let p := t.1
  let len := t.2.1
  let fml := t.2.2
  let l := (w.drop p).take len
  let tag := rdVal l
  let r1 := rdRest l
  let la := rdVal r1
  let r2 := rdRest r1
  let r3 := r2.drop la
  let lb := rdVal r3
  let r4 := rdRest r3
  let pa := offOf p l r2
  let pb := offOf p l r4
  let okIn := decide (p + len ≤ w.length) && rdOk l
  if !fml && decide (tag ≤ 1) then
    (rest, st.2.1 ++ [(p, false, tag, 0, 0)], st.2.2 && okIn && r1.isEmpty)
  else if !fml && tag == 2 then
    (rest, st.2.1 ++ [(p, false, 2, la, 0)], st.2.2 && okIn && rdOk r1 && r2.isEmpty && decide (la < nv))
  else if fml && tag == 2 then
    (((pa, la, true) : Task) :: rest, st.2.1 ++ [(p, true, 2, pa, 0)],
      st.2.2 && okIn && rdOk r1 && r2.length == la)
  else if decide (tag ≤ 4) then
    let kid := fml && decide (3 ≤ tag)
    (((pa, la, kid) : Task) :: ((pb, lb, kid) : Task) :: rest, st.2.1 ++ [(p, fml, tag, pa, pb)],
      st.2.2 && okIn && rdOk r1 && decide (la ≤ r2.length) && rdOk r3 && r4.length == lb)
  else (rest, st.2.1, false)
def rootOff (w : Bits) : ℕ := w.length - (rdRest (rdRest w)).length
def initState (w : Bits) : PState :=
  ([(rootOff w, rdVal (rdRest w), true)], [],
    rdOk w && rdOk (rdRest w) && (rdRest (rdRest w)).length == rdVal (rdRest w))
def run (w : Bits) : PState := (step w (rdVal w))^[w.length + 1] (initState w)
def valid (w : Bits) : Bool := (run w).1.isEmpty && (run w).2.2
def recs (w : Bits) : List Rec := (run w).2.1
def termRecs {n : ℕ} (p : ℕ) : RealTerm n → List Rec
  | .zero => [(p, false, 0, 0, 0)]
  | .one => [(p, false, 1, 0, 0)]
  | .var i => [(p, false, 2, i.val, 0)]
  | .add a b =>
    let pa := p + (encodeNat 3).length + (encodeNat a.encode.length).length
    let pb := pa + a.encode.length + (encodeNat b.encode.length).length
    (p, false, 3, pa, pb) :: (termRecs pa a ++ termRecs pb b)
  | .mul a b =>
    let pa := p + (encodeNat 4).length + (encodeNat a.encode.length).length
    let pb := pa + a.encode.length + (encodeNat b.encode.length).length
    (p, false, 4, pa, pb) :: (termRecs pa a ++ termRecs pb b)
def fmlRecs {n : ℕ} (p : ℕ) : RealFormula n → List Rec
  | .equal a b =>
    let pa := p + (encodeNat 0).length + (encodeNat a.encode.length).length
    let pb := pa + a.encode.length + (encodeNat b.encode.length).length
    (p, true, 0, pa, pb) :: (termRecs pa a ++ termRecs pb b)
  | .less a b =>
    let pa := p + (encodeNat 1).length + (encodeNat a.encode.length).length
    let pb := pa + a.encode.length + (encodeNat b.encode.length).length
    (p, true, 1, pa, pb) :: (termRecs pa a ++ termRecs pb b)
  | .neg a =>
    let pa := p + (encodeNat 2).length + (encodeNat a.encode.length).length
    (p, true, 2, pa, 0) :: fmlRecs pa a
  | .conj a b =>
    let pa := p + (encodeNat 3).length + (encodeNat a.encode.length).length
    let pb := pa + a.encode.length + (encodeNat b.encode.length).length
    (p, true, 3, pa, pb) :: (fmlRecs pa a ++ fmlRecs pb b)
  | .disj a b =>
    let pa := p + (encodeNat 4).length + (encodeNat a.encode.length).length
    let pb := pa + a.encode.length + (encodeNat b.encode.length).length
    (p, true, 4, pa, pb) :: (fmlRecs pa a ++ fmlRecs pb b)
def sentRoot (s : RealSentence) : ℕ :=
  (encodeNat s.numVars).length + (encodeNat s.body.encode.length).length
def sentRecs (s : RealSentence) : List Rec := fmlRecs (sentRoot s) s.body
abbrev Gate := ℕ × ℕ × ℕ × ℕ
def Gate.Holds (y : ℕ → ℝ) (g : Gate) : Prop :=
  if g.1 = 0 then y g.2.1 = 1
  else if g.1 = 1 then y g.2.1 = y g.2.2.1 + y g.2.2.2
  else y g.2.1 = y g.2.2.1 * y g.2.2.2
def GSat (gs : List Gate) : Prop := ∃ y : ℕ → ℝ, ∀ g ∈ gs, g.Holds y
def slot (p j : ℕ) : ℕ := 16 * p + j + 2
def firstVar (rs : List Rec) (i : ℕ) : ℕ :=
  ((rs.filter (fun r => !r.2.1 && r.2.2.1 == 2 && r.2.2.2.1 == i)).headD (0, false, 0, 0, 0)).1
def recGates (rs : List Rec) (r : Rec) : List Gate :=
  let p := r.1
  let a := r.2.2.2.1
  let b := r.2.2.2.2
  let T := fun q => slot q 0
  let Ep := fun q => slot q 1
  let En := fun q => slot q 2
  if !r.2.1 then
    match r.2.2.1 with
    | 0 => [(1, T p, 1, 1)]
    | 1 => [(1, T p, 0, 1)]
    | 2 => [(1, T p, T (firstVar rs a), 1)]
    | 3 => [(1, T p, T a, T b)]
    | _ => [(2, T p, T a, T b)]
  else
    match r.2.2.1 with
    | 0 => [(1, T b, slot p 3, T a), (1, Ep p, slot p 3, 1),
            (2, slot p 5, slot p 4, slot p 3), (1, slot p 5, En p, 0)]
    | 1 => [(1, T b, slot p 3, T a), (2, slot p 5, slot p 4, slot p 4),
            (2, slot p 6, slot p 5, slot p 3), (1, slot p 6, Ep p, 0),
            (2, slot p 8, slot p 7, slot p 7), (1, slot p 9, En p, slot p 8), (1, 1, slot p 9, slot p 3)]
    | 2 => [(1, Ep p, En a, 1), (1, En p, Ep a, 1)]
    | 3 => [(2, slot p 3, Ep a, Ep a), (2, slot p 4, Ep b, Ep b), (1, Ep p, slot p 3, slot p 4),
            (2, En p, En a, En b)]
    | _ => [(2, Ep p, Ep a, Ep b), (2, slot p 3, En a, En a), (2, slot p 4, En b, En b),
            (1, En p, slot p 3, slot p 4)]
def gatesOf (rs : List Rec) (root : ℕ) : List Gate :=
  [(0, 0, 0, 0), (1, 1, 1, 1), (1, slot root 1, 1, 1)] ++ rs.flatMap (recGates rs)
def gates (w : Bits) : List Gate := gatesOf (recs w) (rootOff w)
def nGate (w : Bits) : ℕ := 16 * w.length + 18
def sigI (L : ℕ) : ℕ := L + 1
def PI (L v : ℕ) : ℕ := L + 2 + 2 * v
def QI (L v : ℕ) : ℕ := L + 3 + 2 * v
def chainEqs (L : ℕ) : List (List (ℕ × ℕ × ℤ)) :=
  [(0, 1, 4), (0, 0, -1)] :: (List.range L).map (fun l => [(0, l + 2, 1), (l + 1, l + 1, -1)])
def gateEq (L : ℕ) (g : Gate) : List (ℕ × ℕ × ℤ) :=
  let a := g.2.1
  let b := g.2.2.1
  let c := g.2.2.2
  if g.1 = 0 then [(0, PI L a, 1), (0, QI L a, -1), (0, sigI L, -1)]
  else if g.1 = 1 then [(0, PI L a, 1), (0, QI L a, -1), (0, PI L b, -1), (0, QI L b, 1),
    (0, PI L c, -1), (0, QI L c, 1)]
  else [(sigI L, PI L a, 1), (sigI L, QI L a, -1), (PI L b, PI L c, -1), (PI L b, QI L c, 1),
    (QI L b, PI L c, 1), (QI L b, QI L c, -1)]
def eqsOf (L : ℕ) (gs : List Gate) : List (List (ℕ × ℕ × ℤ)) := chainEqs L ++ gs.map (gateEq L)
def coef (e : List (ℕ × ℕ × ℤ)) (i j : ℕ) : ℤ :=
  ((e.filter (fun x => x.1 == i && x.2.1 == j)).map (fun x => x.2.2)).sum
def simplexSys (L N : ℕ) (gs : List Gate) : System where
  n := L + 2 + 2 * N
  k := (eqsOf L gs).length
  a t i j := coef ((eqsOf L gs).getD t.val []) i.val j.val
def Lc (c N : ℕ) : ℕ := c * (N + 1) + N + 1
def outSys (c : ℕ) (w : Bits) : System :=
  QuadSimplex.toBilinear (simplexSys (Lc c (nGate w)) (nGate w) (gates w))
def noSys : System := ⟨1, 1, fun _ _ _ => 1⟩
def red (c : ℕ) (w : Bits) : Bits := if valid w then code (outSys c w) else code noSys
def BallBound (c : ℕ) : Prop := ∀ (N k : ℕ) (A : Fin k → Fin (N + 1) → Fin (N + 1) → ℤ),
  (∀ t i j, |A t i j| ≤ 2) →
  (∃ x : Fin N → ℝ, ∀ t, ∑ i, ∑ j, (A t i j : ℝ) * Matrix.vecCons 1 x i * Matrix.vecCons 1 x j = 0) →
  ∃ x : Fin N → ℝ, (∀ t, ∑ i, ∑ j, (A t i j : ℝ) * Matrix.vecCons 1 x i * Matrix.vecCons 1 x j = 0) ∧
    ∀ i, |x i| ≤ (2 : ℝ) ^ 2 ^ (c * (N + 1))
end OptCorrEqEFG.R2

end PK_Sol2_Iface

section PK_Sol2_SIMP
set_option autoImplicit false
namespace OptCorrEqEFG.R2.SIMP
open OptCorrEqEFG.BilinearGame OptCorrEqEFG.QuadSimplex Classical
theorem factor_sum {n : ℕ} (x : Fin n → ℝ) (hx : AGT.IsLottery x) (i : Fin n) :
    ∑ a, (factor i.val a.val : ℝ) * x a = withOne x i := by
  by_cases h : i.val = 0
  · simp [factor, withOne, h, hx.2]
  · have he (a : Fin n) : (factor i.val a.val : ℝ) * x a = if i = a then x a else 0 := by
      by_cases e : i = a
      · simp [e, factor]
      · simp [factor, h, show i.val ≠ a.val from fun h => e (Fin.ext h), e]
    simp [he, withOne, h]
theorem swap4 {m : ℕ} (F : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∑ a, ∑ b, ∑ i, ∑ j, F a b i j = ∑ i, ∑ j, ∑ a, ∑ b, F a b i j := by
  calc ∑ a, ∑ b, ∑ i, ∑ j, F a b i j = ∑ a, ∑ i, ∑ b, ∑ j, F a b i j :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ i, ∑ a, ∑ b, ∑ j, F a b i j := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, F a b i j :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
    _ = ∑ i, ∑ j, ∑ a, ∑ b, F a b i j := Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
theorem lifted_value (S : System) (t : Fin S.k) (x y : Fin S.n → ℝ)
    (hx : AGT.IsLottery x) (hy : AGT.IsLottery y) :
    value (toBilinear S) (finSumFinEquiv (Sum.inl t)) x y = value S t (withOne x) (withOne y) := by
  have h1 : value (toBilinear S) (finSumFinEquiv (Sum.inl t)) x y =
      ∑ a : Fin S.n, ∑ b : Fin S.n, ((lifted S t a b : ℤ) : ℝ) * x a * y b := by
    simp only [value, toBilinear, Equiv.symm_apply_apply, Sum.elim_inl]; rfl
  rw [h1]
  simp only [value, ← factor_sum x hx, ← factor_sum y hy, lifted, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [swap4]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
theorem delta_sum {n : ℕ} (r : Fin n) (x : Fin n → ℝ) :
    ∑ a, ((if r.val = a.val then 1 else 0 : ℤ) : ℝ) * x a = x r := by
  simp only [Fin.val_inj]
  simp
theorem difference_value (S : System) (r : Fin S.n) (x y : Fin S.n → ℝ)
    (hx : AGT.IsLottery x) (hy : AGT.IsLottery y) :
    value (toBilinear S) (finSumFinEquiv (Sum.inr r)) x y = x r - y r := by
  have h1 : value (toBilinear S) (finSumFinEquiv (Sum.inr r)) x y =
      ∑ a : Fin S.n, ∑ b : Fin S.n, ((difference r.val a.val b.val : ℤ) : ℝ) * x a * y b := by
    simp only [value, toBilinear, Equiv.symm_apply_apply, Sum.elim_inr]; rfl
  rw [h1]
  simp only [difference, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp_rw [mul_assoc, ← Finset.mul_sum, hy.2, mul_one]; exact delta_sum r x
  · have he (a b : Fin S.n) : ((if r.val = b.val then 1 else 0 : ℤ) : ℝ) * x a * y b =
        x a * (((if r.val = b.val then 1 else 0 : ℤ) : ℝ) * y b) := by ring
    simp_rw [he, ← Finset.mul_sum, delta_sum, ← Finset.sum_mul, hx.2, one_mul]
theorem bil_correct (S : System) : BilinearGame.Feasible (toBilinear S) ↔ QuadSimplex.Feasible S := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    have he : x = y := by
      funext r; exact sub_eq_zero.mp ((difference_value S r x y hx hy).symm.trans (h _))
    refine ⟨x, hx, fun t => ?_⟩
    have ht := (lifted_value S t x y hx hy).symm.trans (h _)
    simpa only [← he] using ht
  · rintro ⟨x, hx, h⟩; refine ⟨x, x, hx, hx, fun r => ?_⟩
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective r
    cases u with
    | inl t => exact (lifted_value S t x x hx hx).trans (h t)
    | inr i => rw [difference_value S i x x hx hx, sub_self]
def ext {m : ℕ} (u : Fin m → ℝ) (i : ℕ) : ℝ := if h : i < m then u ⟨i, h⟩ else 0
def evalEq (W : ℕ → ℝ) (e : List (ℕ × ℕ × ℤ)) : ℝ := (e.map (fun x => (x.2.2 : ℝ) * W x.1 * W x.2.1)).sum
theorem evalEq_nil (W : ℕ → ℝ) : evalEq W [] = 0 := rfl
theorem evalEq_cons (W : ℕ → ℝ) (x : ℕ × ℕ × ℤ) (e : List (ℕ × ℕ × ℤ)) :
    evalEq W (x :: e) = (x.2.2 : ℝ) * W x.1 * W x.2.1 + evalEq W e := by
  simp [evalEq]
theorem coef_cons (x : ℕ × ℕ × ℤ) (e : List (ℕ × ℕ × ℤ)) (i j : ℕ) :
    coef (x :: e) i j = (if i = x.1 ∧ j = x.2.1 then x.2.2 else 0) + coef e i j := by
  unfold coef
  by_cases h : i = x.1 ∧ j = x.2.1
  · obtain ⟨rfl, rfl⟩ := h
    simp [List.filter_cons]
  · have h' : (x.1 == i && x.2.1 == j) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_contra hc; push_neg at hc; exact h ⟨hc.1.symm, hc.2.symm⟩
    simp [List.filter_cons, h', h]
theorem coef_nil (i j : ℕ) : coef [] i j = 0 := rfl
theorem sumDelta {m : ℕ} (u : Fin m → ℝ) (a : ℕ) :
    ∑ i : Fin m, (if i.val = a then u i else 0) = ext u a := by
  unfold ext
  by_cases h : a < m
  · rw [dif_pos h]
    have : ∀ i : Fin m, (i.val = a) ↔ (i = ⟨a, h⟩) := fun i => by rw [Fin.ext_iff]
    simp_rw [this]
    simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (by omega)]
theorem quadsum {m : ℕ} (e : List (ℕ × ℕ × ℤ)) (u : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, (coef e i.val j.val : ℝ) * u i * u j = evalEq (ext u) e := by
  induction e with
  | nil => simp only [coef_nil, Int.cast_zero, zero_mul, Finset.sum_const_zero]; rfl
  | cons x e ih =>
    rw [evalEq_cons, ← ih]
    simp only [coef_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    have hr : ∀ i j : Fin m, ((if i.val = x.1 ∧ j.val = x.2.1 then x.2.2 else 0 : ℤ) : ℝ) * u i * u j =
        (x.2.2 : ℝ) * ((if i.val = x.1 then u i else 0) * (if j.val = x.2.1 then u j else 0)) := by
      intro i j
      by_cases h1 : i.val = x.1 <;> by_cases h2 : j.val = x.2.1 <;>
        simp [h1, h2] <;> ring
    simp_rw [hr]
    rw [show (∑ i : Fin m, ∑ j : Fin m, (x.2.2 : ℝ) * ((if i.val = x.1 then u i else 0) *
        (if j.val = x.2.1 then u j else 0))) = (x.2.2 : ℝ) * ((∑ i : Fin m, (if i.val = x.1 then u i else 0)) *
        (∑ j : Fin m, (if j.val = x.2.1 then u j else 0))) by
          rw [Finset.sum_mul_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum]]
    rw [sumDelta, sumDelta]; ring
theorem quad_iff (L N : ℕ) (gs : List Gate) :
    QuadSimplex.Feasible (simplexSys L N gs) ↔ ∃ z : Fin (simplexSys L N gs).n → ℝ, AGT.IsLottery z ∧
      ∀ e ∈ eqsOf L gs, evalEq (ext (withOne z)) e = 0 := by
  constructor
  · rintro ⟨z, hz, h⟩
    refine ⟨z, hz, fun e he => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 he
    have := h ⟨t, ht⟩
    have hq : value (simplexSys L N gs) ⟨t, ht⟩ (withOne z) (withOne z) =
        evalEq (ext (withOne z)) ((eqsOf L gs).getD t []) :=
      quadsum (m := (simplexSys L N gs).n) ((eqsOf L gs).getD t []) (withOne z)
    rw [hq, List.getD_eq_getElem _ _ ht] at this
    exact this
  · rintro ⟨z, hz, h⟩
    refine ⟨z, hz, fun t => ?_⟩
    have hq : value (simplexSys L N gs) t (withOne z) (withOne z) =
        evalEq (ext (withOne z)) ((eqsOf L gs).getD t.val []) :=
      quadsum (m := (simplexSys L N gs).n) ((eqsOf L gs).getD t.val []) (withOne z)
    rw [hq, List.getD_eq_getElem _ _ t.2]
    exact h _ (List.getElem_mem _)
def mat (g : Gate) : List (ℕ × ℕ × ℤ) :=
  if g.1 = 0 then [(0, 0, -1), (0, g.2.1 + 1, 1)]
  else if g.1 = 1 then [(0, g.2.1 + 1, 1), (0, g.2.2.1 + 1, -1), (0, g.2.2.2 + 1, -1)]
  else [(0, g.2.1 + 1, 1), (g.2.2.1 + 1, g.2.2.2 + 1, -1)]
theorem mat_bound (g : Gate) (i j : ℕ) : |coef (mat g) i j| ≤ 2 := by
  unfold mat
  split_ifs <;> simp only [coef_cons, coef_nil] <;> split_ifs <;> norm_num
theorem mat_iff (Y E : ℕ → ℝ) (hE0 : E 0 = 1) (hE : ∀ v, E (v + 1) = Y v) (g : Gate) :
    evalEq E (mat g) = 0 ↔ g.Holds Y := by
  unfold mat Gate.Holds
  split_ifs <;> simp only [evalEq_cons, evalEq_nil, hE0, hE] <;> push_cast <;>
    constructor <;> intro h <;> linear_combination h
theorem holds_congr (y Y : ℕ → ℝ) (g : Gate) (h1 : y g.2.1 = Y g.2.1) (h2 : y g.2.2.1 = Y g.2.2.1)
    (h3 : y g.2.2.2 = Y g.2.2.2) : g.Holds y ↔ g.Holds Y := by
  unfold Gate.Holds; rw [h1, h2, h3]
theorem ext_vec0 {N : ℕ} (x : Fin N → ℝ) : ext (Matrix.vecCons (1 : ℝ) x) 0 = 1 := by
  unfold ext; rw [dif_pos (Nat.succ_pos N)]; rfl
theorem ext_vecS {N : ℕ} (x : Fin N → ℝ) (a : ℕ) : ext (Matrix.vecCons (1 : ℝ) x) (a + 1) = ext x a := by
  unfold ext
  by_cases h : a < N
  · rw [dif_pos (by omega), dif_pos h]
    show Matrix.vecCons (1 : ℝ) x (Fin.succ ⟨a, h⟩) = x ⟨a, h⟩
    exact Matrix.cons_val_succ _ _ _
  · rw [dif_neg (by omega), dif_neg h]
theorem pn (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
theorem geom_bound (m : ℕ) : ∑ l ∈ Finset.range m, (1 / 4 : ℝ) ^ (l + 1) = (1 - (1 / 4) ^ m) / 3 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring
theorem chain_sum (m : ℕ) : ∑ l ∈ Finset.range m, (1 / 4 : ℝ) ^ (2 ^ l) ≤ 1 / 3 := by
  calc ∑ l ∈ Finset.range m, (1 / 4 : ℝ) ^ (2 ^ l) ≤ ∑ l ∈ Finset.range m, (1 / 4 : ℝ) ^ (l + 1) := by
        apply Finset.sum_le_sum; intro l _
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_two_pow_self)
    _ = (1 - (1 / 4) ^ m) / 3 := geom_bound m
    _ ≤ 1 / 3 := by have : (0 : ℝ) ≤ (1 / 4) ^ m := by positivity
                    linarith
theorem pow_sq (l : ℕ) : (1 / 4 : ℝ) ^ (2 ^ (l + 1)) = ((1 / 4 : ℝ) ^ (2 ^ l)) ^ 2 := by
  rw [pow_succ, pow_mul]
theorem scale_bound (c N : ℕ) :
    (2 * N : ℝ) * ((1 / 4 : ℝ) ^ (2 ^ Lc c N) * (2 : ℝ) ^ 2 ^ (c * (N + 1))) ≤ 1 / 2 := by
  set E := 2 ^ (c * (N + 1)) with hEdef
  have hE : 1 ≤ E := Nat.one_le_two_pow
  have hX : N + 3 ≤ 2 ^ (N + 2) := by
    have := Nat.lt_two_pow_self (n := N + 2); omega
  have hM : 2 ^ (Lc c N + 1) = E * 2 ^ (N + 2) := by
    rw [hEdef, ← pow_add]; unfold Lc; ring_nf
  have hle : N + 2 + E ≤ E * 2 ^ (N + 2) := by nlinarith
  have h2N : 2 * N ≤ 2 ^ (N + 1) := by
    have := Nat.lt_two_pow_self (n := N); rw [pow_succ]; omega
  have hnat : 2 * N * 2 ^ E * 2 ≤ 2 ^ (2 ^ (Lc c N + 1)) := by
    calc 2 * N * 2 ^ E * 2 ≤ 2 ^ (N + 1) * 2 ^ E * 2 := by gcongr
      _ = 2 ^ (N + 2 + E) := by rw [← pow_add, ← pow_succ]; ring_nf
      _ ≤ 2 ^ (2 ^ (Lc c N + 1)) := by rw [hM]; exact Nat.pow_le_pow_right (by norm_num) hle
  have hσ : (1 / 4 : ℝ) ^ (2 ^ Lc c N) = 1 / (2 : ℝ) ^ (2 ^ (Lc c N + 1)) := by
    have h4 : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
    rw [h4, ← pow_mul, one_div_pow, pow_succ, mul_comm]
  have hreal : (2 * N : ℝ) * (2 : ℝ) ^ E * 2 ≤ (2 : ℝ) ^ (2 ^ (Lc c N + 1)) := by
    exact_mod_cast hnat
  rw [hσ]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (Lc c N + 1)) := by positivity
  rw [show (2 * N : ℝ) * (1 / (2 : ℝ) ^ (2 ^ (Lc c N + 1)) * (2 : ℝ) ^ E) =
      ((2 * N : ℝ) * (2 : ℝ) ^ E) / (2 : ℝ) ^ (2 ^ (Lc c N + 1)) by ring]
  rw [div_le_iff₀ hpos]; linarith
end OptCorrEqEFG.R2.SIMP
namespace OptCorrEqEFG.R2
open OptCorrEqEFG.BilinearGame SIMP
theorem simplex_iff (c N : ℕ) (hball : BallBound c) (gs : List Gate)
    (hlt : ∀ g ∈ gs, g.2.1 < N ∧ g.2.2.1 < N ∧ g.2.2.2 < N) :
    GSat gs ↔ Feasible (QuadSimplex.toBilinear (simplexSys (Lc c N) N gs)) := by
  rw [bil_correct, quad_iff]
  set L := Lc c N with hLdef
  constructor
  · 
    rintro ⟨y, hy⟩
    let A : Fin gs.length → Fin (N + 1) → Fin (N + 1) → ℤ := fun t i j => coef (mat gs[t]) i.val j.val
    have hA : ∀ t i j, |A t i j| ≤ 2 := fun t i j => mat_bound _ _ _
    let x0 : Fin N → ℝ := fun i => y i.val
    have hx0 : ∀ g ∈ gs, g.Holds (ext x0) := by
      intro g hg
      obtain ⟨h1, h2, h3⟩ := hlt g hg
      refine (holds_congr y _ g ?_ ?_ ?_).1 (hy g hg) <;> simp [ext, x0, *]
    have hex : ∃ x : Fin N → ℝ, ∀ t, ∑ i, ∑ j, (A t i j : ℝ) * Matrix.vecCons 1 x i * Matrix.vecCons 1 x j = 0 := by
      refine ⟨x0, fun t => ?_⟩
      rw [quadsum]
      exact (mat_iff (ext x0) _ (ext_vec0 x0) (ext_vecS x0) _).2 (hx0 _ (List.getElem_mem _))
    obtain ⟨x, hx, hb⟩ := hball N gs.length A hA hex
    set Y := ext x with hYdef
    have hYg : ∀ g ∈ gs, g.Holds Y := by
      intro g hg
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hg
      have := hx ⟨t, ht⟩
      rw [quadsum] at this
      exact (mat_iff Y _ (ext_vec0 x) (ext_vecS x) _).1 this
    set B : ℝ := (2 : ℝ) ^ 2 ^ (c * (N + 1)) with hBdef
    have hBpos : 0 < B := by positivity
    have hYb : ∀ v, |Y v| ≤ B := by
      intro v; simp only [hYdef, ext]; split_ifs with h
      · exact hb _
      · simp [hBpos.le]
    set s : ℕ → ℝ := fun l => (1 / 4 : ℝ) ^ (2 ^ l) with hsdef
    set σ := s L with hσdef
    have hσ0 : 0 ≤ σ := by positivity
    set R : ℕ → ℝ := fun i => if i ≤ L + 1 then s (i - 1)
      else if (i - (L + 2)) % 2 = 0 then σ * max (Y ((i - (L + 2)) / 2)) 0
      else σ * max (-Y ((i - (L + 2)) / 2)) 0 with hRdef
    have hR0 : ∀ i, 0 ≤ R i := by
      intro i; simp only [hRdef]; split_ifs
      · positivity
      · exact mul_nonneg hσ0 (le_max_right _ _)
      · exact mul_nonneg hσ0 (le_max_right _ _)
    have hRs : ∀ l ≤ L, R (l + 1) = s l := by
      intro l hl; simp only [hRdef]; rw [if_pos (by omega)]; rfl
    have hRP : ∀ v, R (PI L v) = σ * max (Y v) 0 := by
      intro v; simp only [hRdef, PI]
      rw [if_neg (by omega), show L + 2 + 2 * v - (L + 2) = 2 * v by omega, if_pos (by omega),
        show 2 * v / 2 = v by omega]
    have hRQ : ∀ v, R (QI L v) = σ * max (-Y v) 0 := by
      intro v; simp only [hRdef, QI]
      rw [if_neg (by omega), show L + 3 + 2 * v - (L + 2) = 2 * v + 1 by omega, if_neg (by omega),
        show (2 * v + 1) / 2 = v by omega]
    have hRbig : ∀ i, L + 1 < i → R i ≤ σ * B := by
      intro i hi; simp only [hRdef]; rw [if_neg (by omega)]
      have h1 := hYb ((i - (L + 2)) / 2)
      split_ifs
      · exact mul_le_mul_of_nonneg_left (max_le (le_trans (le_abs_self _) h1) hBpos.le) hσ0
      · exact mul_le_mul_of_nonneg_left (max_le (le_trans (neg_le_abs _) h1) hBpos.le) hσ0
    set n := L + 2 + 2 * N with hndef
    set T : ℝ := ∑ i ∈ Finset.range n, (if i = 0 then 0 else R i) with hTdef
    have hT : T ≤ 1 := by
      have hsplit : T = ∑ l ∈ Finset.range (L + 1), s l +
          ∑ i ∈ Finset.range (2 * N), R (L + 2 + i) := by
        rw [hTdef, hndef, Finset.sum_range_add, Finset.sum_range_succ']
        simp only [if_true, add_zero, Nat.add_one_ne_zero, if_false]
        congr 1
        · apply Finset.sum_congr rfl; intro l hl; rw [hRs l (by simpa [Nat.lt_succ_iff] using hl)]
        · apply Finset.sum_congr rfl; intro i _; rw [if_neg (by omega)]
      have h1 : ∑ l ∈ Finset.range (L + 1), s l ≤ 1 / 3 := chain_sum _
      have h2 : ∑ i ∈ Finset.range (2 * N), R (L + 2 + i) ≤ (2 * N : ℝ) * (σ * B) := by
        calc ∑ i ∈ Finset.range (2 * N), R (L + 2 + i) ≤ ∑ i ∈ Finset.range (2 * N), σ * B :=
              Finset.sum_le_sum (fun i _ => hRbig _ (by omega))
          _ = (2 * N : ℝ) * (σ * B) := by simp
      have h3 := scale_bound c N
      rw [hsplit]; linarith
    let z : Fin n → ℝ := fun i => if i.val = 0 then 1 - T else R i.val
    have hz : AGT.IsLottery z := by
      refine ⟨fun i => ?_, ?_⟩
      · simp only [z]; split_ifs
        · linarith
        · exact hR0 _
      · rw [Fin.sum_univ_eq_sum_range (fun i => if i = 0 then 1 - T else R i)]
        have : ∀ i, (if i = 0 then 1 - T else R i) = (if i = 0 then 1 - T else 0) + (if i = 0 then 0 else R i) := by
          intro i; split_ifs <;> simp
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) 0 (fun _ => 1 - T),
          if_pos (Finset.mem_range.2 (by omega)), ← hTdef]
        ring
    set W := ext (QuadSimplex.withOne z) with hWdef
    have hW0 : W 0 = 1 := by
      simp only [hWdef, ext, QuadSimplex.withOne]; rw [dif_pos (by omega)]; simp
    have hWi : ∀ i, 0 < i → i < n → W i = R i := by
      intro i h0 hi
      simp only [hWdef, ext, QuadSimplex.withOne, z]; rw [dif_pos hi]; simp [show i ≠ 0 by omega]
    have hsq : ∀ l, s (l + 1) = s l * s l := by intro l; simp only [hsdef]; rw [pow_sq]; ring
    refine ⟨z, hz, fun e he => ?_⟩
    show evalEq W e = 0
    rcases List.mem_append.1 he with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · simp only [evalEq_cons, evalEq_nil, hW0, hWi 1 (by omega) (by omega), hRs 0 (by omega)]
        simp [hsdef]
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
        have hl' := List.mem_range.1 hl
        simp only [evalEq_cons, evalEq_nil, hW0, hWi (l + 2) (by omega) (by omega),
          hWi (l + 1) (by omega) (by omega), hRs l (by omega), hRs (l + 1) (by omega), hsq]
        push_cast; ring
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
      obtain ⟨h1, h2, h3⟩ := hlt g hg
      have hG := hYg g hg
      obtain ⟨tag, a, b, cc⟩ := g
      simp only at h1 h2 h3
      have hPa : W (PI L a) = σ * max (Y a) 0 := by rw [hWi _ (by simp [PI]) (by simp [PI]; omega), hRP]
      have hQa : W (QI L a) = σ * max (-Y a) 0 := by rw [hWi _ (by simp [QI]) (by simp [QI]; omega), hRQ]
      have hPb : W (PI L b) = σ * max (Y b) 0 := by rw [hWi _ (by simp [PI]) (by simp [PI]; omega), hRP]
      have hQb : W (QI L b) = σ * max (-Y b) 0 := by rw [hWi _ (by simp [QI]) (by simp [QI]; omega), hRQ]
      have hPc : W (PI L cc) = σ * max (Y cc) 0 := by rw [hWi _ (by simp [PI]) (by simp [PI]; omega), hRP]
      have hQc : W (QI L cc) = σ * max (-Y cc) 0 := by rw [hWi _ (by simp [QI]) (by simp [QI]; omega), hRQ]
      have hS : W (sigI L) = σ := by rw [hWi _ (by simp [sigI]) (by simp [sigI]; omega), sigI, hRs L le_rfl]
      have pa := pn (Y a); have pb := pn (Y b); have pc := pn (Y cc)
      unfold gateEq
      unfold Gate.Holds at hG
      simp only at hG ⊢
      split_ifs at hG ⊢ <;>
        simp only [evalEq_cons, evalEq_nil, hW0, hPa, hQa, hPb, hQb, hPc, hQc, hS] <;> push_cast
      · linear_combination σ * pa + σ * hG
      · linear_combination σ * pa - σ * pb - σ * pc + σ * hG
      · linear_combination σ ^ 2 * pa - σ ^ 2 * (max (Y cc) 0 - max (-Y cc) 0) * pb
          - σ ^ 2 * Y b * pc + σ ^ 2 * hG
  · 
    rintro ⟨z, hz, heq⟩
    set W := ext (QuadSimplex.withOne z) with hWdef
    have hW0 : W 0 = 1 := by
      simp only [hWdef, ext, QuadSimplex.withOne]; rw [dif_pos (by show 0 < L + 2 + 2 * N; omega)]; simp
    have h0 := heq _ (List.mem_append.2 (Or.inl (List.mem_cons_self ..)))
    simp only [evalEq_cons, evalEq_nil, hW0] at h0
    push_cast at h0
    have hs : ∀ l ≤ L, W (l + 1) = (1 / 4 : ℝ) ^ (2 ^ l) := by
      intro l
      induction l with
      | zero => intro _; norm_num; linarith
      | succ l ih =>
        intro hl
        have h := heq _ (List.mem_append.2 (Or.inl (List.mem_cons_of_mem _
          (List.mem_map.2 ⟨l, List.mem_range.2 (by omega), rfl⟩))))
        simp only [evalEq_cons, evalEq_nil, hW0] at h
        push_cast at h
        rw [pow_sq, ← ih (by omega)]
        linear_combination h
    set σ := W (sigI L) with hσdef
    have hσpos : 0 < σ := by rw [hσdef, sigI, hs L le_rfl]; positivity
    have hσne : σ ≠ 0 := hσpos.ne'
    refine ⟨fun v => (W (PI L v) - W (QI L v)) / σ, fun g hg => ?_⟩
    have hge := heq (gateEq L g) (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨g, hg, rfl⟩)))
    obtain ⟨tag, a, b, cc⟩ := g
    unfold gateEq at hge
    unfold Gate.Holds
    simp only at hge ⊢
    split_ifs at hge ⊢ <;> simp only [evalEq_cons, evalEq_nil, hW0] at hge <;> push_cast at hge
    · rw [div_eq_one_iff_eq hσne]; linear_combination hge
    · rw [← add_div, div_left_inj' hσne]; linear_combination hge
    · have key : σ * (W (PI L a) - W (QI L a)) = (W (PI L b) - W (QI L b)) * (W (PI L cc) - W (QI L cc)) := by
        linear_combination hge
      rw [div_mul_div_comm, ← key]
      field_simp
end OptCorrEqEFG.R2

end PK_Sol2_SIMP


