-- Prove2me | Definitions.hex_5e.hex_bd.Def_NCTBatch159
-- name    : NCTBatch159
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:30:41.283827+00:00
-- url     : https://prove2.me/theorems/5ebded55-f2f2-52ce-b8f5-b361cbc0380f
-- title:
--   Executing the typed oracle sampler
-- statement:
--   A product of the typed sampler with a directly answered sampler is realized as a program. Its distribution implements the mixed question families of the oracle game.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/Clock.lean
--   Companion modules in the same revision include MIPRE.Foundations.CL.DetypingProgCost, MIPRE.Foundations.CL.ProductSamplerProg, MIPRE.Foundations.CL.DetypingClock, MIPRE.Foundations.Introspection.ClockArithmetic, MIPRE.Foundations.OracularSampler.

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Definitions.hex_fc.hex_03.Def_NCTBatch127
import Definitions.hex_d5.hex_51.Def_NCTSof14
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_3f.hex_38.Def_NCTBatch047
import Definitions.hex_0b.hex_39.Def_NCTSof11
import Definitions.hex_7b.hex_65.Def_NCTBatch086
import Definitions.hex_aa.hex_c7.Def_NCTBatch115
import Definitions.hex_94.hex_2d.Def_NCTBatch125
import Definitions.hex_5d.hex_b1.Def_NCTBatch104

/- MIPRE.Foundations.CL.DetypingProgCost -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Polynomial runtime transfer for the detyping sampler

The bound follows the actual one-call program: preprocessing bounds the size
of the forwarded query and continuation, the original sampler bounds the
forwarded run, and postprocessing reads their combined output. Constants in
the graph table are fixed; no uniform graph-compilation bound is asserted.
-/

namespace MIPRE.Cost

open PolyTimeFun Polynomial

namespace Prog

theorem callWithContext_cost {p : Prog} (hp : p.WellScoped 1)
    (post : PolyTimeFun (Data × Data) Data) (a ctx r : Data) (time : ℕ)
    (hr : p.Runs a r time) :
    ∃ t ≤ 2 * a.size + 2 * ctx.size + r.size + time +
        post.timeBound.eval (ctx.size + r.size + 1) + 12,
      (callWithContext p post).Runs (.cons a ctx) (post (ctx, r)) t := by
  obtain ⟨tp, htp, hpRun⟩ := post.computes (ctx, r)
  have ectx := callVar_eval (env := [r, a, Data.cons a ctx]) (i := 2)
    sndProg_wellScoped (by simp) (sndProg_runs a ctx)
  have run := Eval.let_ (fstProg_runs a ctx)
    (Eval.let_ (Eval.append_of_wellScoped hr hp _)
      (Eval.let_ (Eval.cons ectx (Eval.var_of_get (i := 0) (by simp)))
        (Eval.append_of_wellScoped hpRun post.closed _)))
  refine ⟨_, ?_, run⟩
  simp only [esize_prod, esize_data, Data.size_cons, encode_data] at *
  omega

theorem routeOneCall_direct_cost (route : PolyTimeFun Data (Bool × Data))
    (p : Prog) (post : PolyTimeFun (Data × Data) Data) (x r : Data)
    (h : route x = (false, r)) :
    ∃ t ≤ route.timeBound.eval x.size + r.size + 4,
      (routeOneCall route p post).Runs x r t := by
  obtain ⟨t, ht, hr⟩ := route.computes x
  rw [h] at hr
  refine ⟨_, ?_, Eval.let_ hr
    (Eval.elim_cons (i := 0) (a := Data.nil) (b := r) (by simp [encode, Data.ofBool])
      (Eval.elim_nil (i := 0) (by simp) (Eval.var_of_get (i := 1) (by simp))))⟩
  simp only [esize_data] at ht
  omega

theorem routeOneCall_indirect_cost (route : PolyTimeFun Data (Bool × Data))
    {p : Prog} (hp : p.WellScoped 1) (post : PolyTimeFun (Data × Data) Data)
    (x a ctx r : Data) (time : ℕ) (h : route x = (true, .cons a ctx))
    (hr : p.Runs a r time) :
    ∃ t ≤ route.timeBound.eval x.size + 3 * a.size + 3 * ctx.size + r.size + time +
        post.timeBound.eval (ctx.size + r.size + 1) + 18,
      (routeOneCall route p post).Runs x (post (ctx, r)) t := by
  obtain ⟨t, ht, hroute⟩ := route.computes x
  rw [h] at hroute
  obtain ⟨tc, htc, hc⟩ := callWithContext_cost hp post a ctx r time hr
  refine ⟨_, ?_, Eval.let_ hroute
    (Eval.elim_cons (i := 0) (a := Data.cons .nil .nil) (b := .cons a ctx)
      (by simp [encode, Data.ofBool])
      (Eval.elim_cons (i := 0) (a := Data.nil) (b := .nil) (by simp)
        (callVar_eval (i := 3) (callWithContext_closed hp post) (by simp) hc)))⟩
  simp only [esize_data, Data.size_cons] at *
  omega

/-- The closed polynomial expression bounding a router with one call to a
sampler whose indexed coefficient and input degree are `B` and `k`. -/
noncomputable def routeCost (route : PolyTimeFun Data (Bool × Data))
    (post : PolyTimeFun (Data × Data) Data) (B k : ℕ) : Polynomial ℕ :=
  let R := route.timeBound
  let F := C B * (R + 1) ^ k
  C 10 * (R + F + post.timeBound.comp (R + F + 1) + C 10)

/-- A common query degree, independent of the index and runtime coefficient. -/
noncomputable def routeDegree (route : PolyTimeFun Data (Bool × Data))
    (post : PolyTimeFun (Data × Data) Data) (k : ℕ) : ℕ :=
  route.timeBound.natDegree * (k + 1) * (post.timeBound.natDegree + 1)

theorem routeCost_natDegree_le (route : PolyTimeFun Data (Bool × Data))
    (post : PolyTimeFun (Data × Data) Data) (B k : ℕ) :
    (routeCost route post B k).natDegree ≤ routeDegree route post k := by
  let R := route.timeBound
  let F := C B * (R + 1) ^ k
  let A := R.natDegree * (k + 1)
  have hR : R.natDegree ≤ A := by dsimp [A]; nlinarith
  have hR1 : (R + 1).natDegree ≤ R.natDegree :=
    natDegree_add_le_of_degree_le le_rfl (by simp)
  have hF : F.natDegree ≤ A := by
    exact (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le k hR1).trans
      (by dsimp [A]; nlinarith))
  have hRF : (R + F).natDegree ≤ A := natDegree_add_le_of_degree_le hR hF
  have hRF1 : (R + F + 1).natDegree ≤ A :=
    natDegree_add_le_of_degree_le hRF (by simp)
  have hP : (post.timeBound.comp (R + F + 1)).natDegree ≤ post.timeBound.natDegree * A :=
    natDegree_comp_le.trans (Nat.mul_le_mul_left _ hRF1)
  have hA : A ≤ routeDegree route post k := by
    change A ≤ A * (post.timeBound.natDegree + 1)
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left A
      (Nat.succ_le_succ (Nat.zero_le post.timeBound.natDegree))
  have hPA : post.timeBound.natDegree * A ≤ routeDegree route post k := by
    dsimp [A, R, routeDegree]
    nlinarith
  exact (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (hRF.trans hA) (hP.trans hPA)) (by simp))

theorem routeOneCall_haltsWithin (route : PolyTimeFun Data (Bool × Data))
    {p : Prog} (hp : p.WellScoped 1) (post : PolyTimeFun (Data × Data) Data)
    (n B k : ℕ) (q : Data)
    (bound : ∀ d, HaltsWithin p (.cons (encode n) d) (B * (d.size + 1) ^ k))
    (preserves : ∀ a, route (.cons (encode n) q) = (true, a) →
      ∃ d ctx, a = .cons (.cons (encode n) d) ctx) :
    HaltsWithin (routeOneCall route p post) (.cons (encode n) q)
      ((routeCost route post B k).eval (Data.cons (encode n) q).size) := by
  let x := Data.cons (encode n) q
  let R := route.timeBound.eval x.size
  let F := B * (R + 1) ^ k
  let P := post.timeBound.eval (R + F + 1)
  have heval : (routeCost route post B k).eval x.size = 10 * (R + F + P + 10) := by
    simp only [routeCost, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_comp]
    rfl
  change HaltsWithin _ x _
  rw [heval]
  have hs := route.esize_apply_le x
  cases h : route x with
  | mk call payload =>
    cases call with
    | false =>
      obtain ⟨time, ht, hr⟩ := routeOneCall_direct_cost route p post x payload h
      rw [h] at hs
      simp only [esize_prod, esize_false, esize_data] at hs
      refine ⟨payload, time, ?_, hr⟩
      change time ≤ R + payload.size + 4 at ht
      change 1 + payload.size + 1 ≤ R at hs
      omega
    | true =>
      obtain ⟨d, ctx, he⟩ := preserves payload h
      subst payload
      rw [h] at hs
      simp only [esize_prod, esize_true, esize_data, Data.size_cons] at hs
      obtain ⟨r, time, ht, hr⟩ := bound d
      have hd : d.size + 1 ≤ R + 1 := by
        change 3 + ((encode n).size + d.size + 1 + ctx.size + 1) + 1 ≤ R at hs
        omega
      have htF : time ≤ F := ht.trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hd k))
      have hrF : r.size ≤ F := hr.size_le.trans htF
      have hpost : post.timeBound.eval (ctx.size + r.size + 1) ≤ P :=
        polynomial_eval_mono _ (by
          change 3 + ((encode n).size + d.size + 1 + ctx.size + 1) + 1 ≤ R at hs
          omega)
      obtain ⟨time', ht', hr'⟩ := routeOneCall_indirect_cost route hp post x _ ctx r time h hr
      refine ⟨_, time', ht'.trans ?_, hr'⟩
      simp only [Data.size_cons]
      change R + 3 * ((encode n).size + d.size + 1) + 3 * ctx.size + r.size + time +
        post.timeBound.eval (ctx.size + r.size + 1) + 18 ≤ 10 * (R + F + P + 10)
      change 3 + ((encode n).size + d.size + 1 + ctx.size + 1) + 1 ≤ R at hs
      omega

end Prog
end MIPRE.Cost

namespace MIPRE.CL.Detyping

open Cost Polynomial

variable {T : Type*} [Fintype T] [DecidableEq T] [SizedEncoding T] {ℓ : ℕ}
variable (E : T → T → Prop) [DecidableRel E] (S : TypedSampler ℓ T)

/-- The explicit detyping runtime polynomial in the raw query's size. -/
noncomputable def samplerCost (n B k : ℕ) : Polynomial ℕ :=
  (Prog.routeCost (Program.route E) (Program.post (graphDim T)) B k).comp
    (X + C (esize n + 1))

/-- The common query degree for every index and every original coefficient. -/
noncomputable def samplerDegree (k : ℕ) : ℕ :=
  Prog.routeDegree (Program.route E) (Program.post (graphDim T)) k

theorem samplerCost_natDegree_le (n B k : ℕ) :
    (samplerCost E n B k).natDegree ≤ samplerDegree E k := by
  have hi : (X + C (esize n + 1) : Polynomial ℕ).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp only [natDegree_X]; omega)
      (by simp only [natDegree_C]; omega)
  exact natDegree_comp_le.trans ((Nat.mul_le_mul
    (Prog.routeCost_natDegree_le _ _ B k) hi).trans (by simp [samplerDegree]))

/-- The coefficient obtained from the explicit runtime polynomial. -/
noncomputable def samplerCoefficient (n B k : ℕ) : ℕ :=
  let Q := samplerCost E n B k
  ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i

theorem sampler_haltsWithin (hℓ : 0 < ℓ) (n B k : ℕ) (h : S.TimeBoundAt n B k) (q : Data) :
    HaltsWithin (sampler E S hℓ).prog (.cons (encode n) q)
      ((samplerCost E n B k).eval q.size) := by
  have hr := Prog.routeOneCall_haltsWithin (Program.route E) S.closed
    (Program.post (graphDim T)) n B k q h (Program.route_preserves E n q)
  simpa only [sampler, samplerProg, samplerCost, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Data.size_cons, esize, encode_data,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

/-- Detyping preserves a polynomial query bound with a degree independent of `n`. -/
theorem sampler_timeBoundAt_uniform_degree (hℓ : 0 < ℓ) (n B k : ℕ)
    (h : S.TimeBoundAt n B k) :
    (sampler E S hℓ).TimeBoundAt n (samplerCoefficient E n B k) (samplerDegree E k) := by
  let Q := samplerCost E n B k
  have hQ : (sampler E S hℓ).TimeBoundAt n (samplerCoefficient E n B k) Q.natDegree := by
    intro q
    obtain ⟨r, time, ht, hr⟩ := sampler_haltsWithin E S hℓ n B k h q
    exact ⟨r, time, ht.trans ((polynomial_eval_mono Q (Nat.le_succ q.size)).trans
      (polynomial_eval_le_sum_coeff_mul_pow Q (by omega))), hr⟩
  exact hQ.mono le_rfl (samplerCost_natDegree_le E n B k)

/-- The actual detyped sampler has a global bound whenever the typed sampler does. -/
theorem sampler_timeBound (hℓ : 0 < ℓ) (B : ℕ → ℕ) (k : ℕ)
    (h : ∀ n, S.TimeBoundAt n (B n) k) :
    (sampler E S hℓ).TimeBound (fun n => samplerCoefficient E n (B n) k)
      (samplerDegree E k) := fun n => sampler_timeBoundAt_uniform_degree E S hℓ n (B n) k (h n)

end MIPRE.CL.Detyping

end

/- MIPRE.Foundations.CL.ProductSamplerProg -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The product of a typed sampler and a directly answered one: the program

The program half of `MIPRE/Foundations/CL/ProductSampler`. A `DirectSampler` is a family of
typed presentations whose queries a total polynomial-time function answers outright, for every
level, from parameters a routine computes at the index: the downsized PCP sampler of answer
reduction is one. The product
`TypedSampler.prodDirect A B L` of a typed sampler `A` and a direct sampler `B` has the types
`Ta × Tb`, the presentations `prodCL L (A.cl n w ta) (B.cl n tb)` and a program making at most
one call, through the universal machine, to `A`'s, after a call to `B`'s parameter routine:

* the dimension query is forwarded to `A`, and `B`'s dimension added;
* a typed query is split: the last `B.dim n` bits of its vectors go to `B`'s answer function, the
  others make up `A`'s query, whose answer the post-processor prepends;
* beyond `A`'s level `ℓa` (it is padded to `L`), the marginal is asked at level `ℓa`, and a
  linear map or factor query is answered directly, `A`'s half zero.

The program is `hardcode core (encode (A.prog, ℓa, B.parProg))` for a core depending only on
`B`'s two functions: that is what makes a sampler built this way depend only on its input sampler's
program and its parameters.
-/

noncomputable section

namespace MIPRE.CL

open Cost Cost.PolyTimeFun CL.Detyping.Program

/-- The input of a direct answer: `(p, type, kind, j, u, y)`, with `p` the parameters at the
index and the query's kind, level and vectors as in `Sampler.Query.toTuple`. -/
abbrev DirectInput := Data × Data × ℕ × ℕ × BitStr × BitStr

/-- **A directly answered typed sampler**, the same for both players: a routine computes its
parameters `pd n` at the index `n`, and a polynomial-time function of the parameters answers its
queries, at every level. -/
structure DirectSampler (ℓ : ℕ) (T : Type*) [SizedEncoding T] where
  /-- The parameter routine. -/
  parProg : Prog
  parProg_closed : parProg.WellScoped 1
  /-- The parameters at each index. -/
  pd : ℕ → Data
  parProg_runs : ∀ n, ∃ t, parProg.Runs (encode n) (pd n) t
  /-- The dimension. -/
  dim : ℕ → ℕ
  /-- The typed CL functions. -/
  cl : (n : ℕ) → T → CLFun 𝔽₂ (Fin (dim n)) ℓ
  cl_exactlyOn : ∀ n t, (cl n t).ExactlyOn Finset.univ
  /-- The dimension, in unary, from the parameters. -/
  dimProg : PolyTimeFun Data Unary
  dimProg_eq : ∀ n, (dimProg (pd n)).length = dim n
  /-- The answers. -/
  answer : PolyTimeFun DirectInput BitStr
  answer_marginal : ∀ n t j z, 1 ≤ j → z.length = dim n →
    answer (pd n, encode t, 1, j, z, []) =
      toBits (((cl n t).truncate j).eval (ofBits (dim n) z))
  answer_linear : ∀ n t j u y, 1 ≤ j → (∃ x, u = toBits (((cl n t).truncate (j - 1)).eval x)) →
    y.length = dim n → answer (pd n, encode t, 2, j, u, y) =
      toBits ((cl n t).mapOfPrefix (j - 1) (ofBits (dim n) u) (ofBits (dim n) y))
  answer_factor : ∀ n t j u, 1 ≤ j → (∃ x, u = toBits (((cl n t).truncate (j - 1)).eval x)) →
    answer (pd n, encode t, 3, j, u, []) =
      indicatorBits ((cl n t).factorOfPrefix (j - 1) (ofBits (dim n) u))

namespace ProductSampler

variable (B : PolyTimeFun DirectInput BitStr) (D : PolyTimeFun Data Unary)

/-! ## The parameter stage

The input is `(H, n, q)` with `H = (A.prog, ℓa, B.parProg)` hardcoded. The first stage calls
the parameter routine on `n` and prepends its answer. -/

/-- Call the parameter routine on the index, keeping the input. -/
def route0 : PolyTimeFun Data (Bool × Data) :=
  (const true).pair (ap₂ treePair (ap₂ treePair (treeTail.comp (treeTail.comp treeHead))
    (treeHead.comp treeTail)) (PolyTimeFun.id Data))

/-- Prepend the parameters. -/
def post0 : PolyTimeFun (Data × Data) Data := ap₂ treePair snd fst

/-! ## The core

Its input is `(p, H, n, q)`, `p` the parameters. -/

/-- The parameters. -/
def pdD : PolyTimeFun Data Data := treeHead
/-- `A`'s program. -/
def progD : PolyTimeFun Data Data := treeHead.comp (treeHead.comp treeTail)
/-- `A`'s level. -/
def levelA : PolyTimeFun Data ℕ :=
  readNat.comp (treeHead.comp (treeTail.comp (treeHead.comp treeTail)))
/-- The index. -/
def nD : PolyTimeFun Data Data := treeHead.comp (treeTail.comp treeTail)
/-- The typed query, `nil` for the dimension query. -/
def qD : PolyTimeFun Data Data := treeTail.comp (treeTail.comp treeTail)
/-- The type pair. -/
def tagD : PolyTimeFun Data Data := treeHead.comp qD
/-- The untyped query. -/
def queryD : PolyTimeFun Data Data := treeTail.comp qD
/-- The untyped query, parsed: `(n, kind, w, j, u, y)`. -/
def parsedQ : PolyTimeFun Data Parsed := parse.comp (ap₂ treePair nD queryD)
/-- `B`'s dimension. -/
def dimB : PolyTimeFun Data Unary := D.comp pdD
/-- The kind of the query. -/
def kind : PolyTimeFun Data ℕ := pKind.comp parsedQ
/-- Its level. -/
def lev : PolyTimeFun Data ℕ := pLevel.comp parsedQ
/-- Its first vector. -/
def uD : PolyTimeFun Data BitStr := pU.comp parsedQ
/-- Its second vector. -/
def yD : PolyTimeFun Data BitStr := pY.comp parsedQ

/-- All but the last `B.dim n` bits: `A`'s half. -/
def leftBits (l : PolyTimeFun Data BitStr) : PolyTimeFun Data BitStr :=
  reverse.comp (drop.comp ((reverse.comp l).pair (dimB D)))

/-- The last `B.dim n` bits: `B`'s half. -/
def rightBits (l : PolyTimeFun Data BitStr) : PolyTimeFun Data BitStr :=
  reverse.comp (take.comp ((reverse.comp l).pair (dimB D)))

/-- `B`'s half of the answer. -/
def answerB : PolyTimeFun Data BitStr :=
  B.comp (pdD.pair ((treeTail.comp tagD).pair (kind.pair (lev.pair
    ((rightBits D uD).pair (rightBits D yD))))))

/-- `A`'s query at the level `j`: `(n, (ta, (kind, w, j, u_A, y_A)))`. -/
def queryA (j : PolyTimeFun Data ℕ) : PolyTimeFun Data Data :=
  ap₂ treePair nD (ap₂ treePair (treeHead.comp tagD) (ap₂ treePair (treeHead.comp queryD)
    (ap₂ treePair (treeHead.comp (treeTail.comp queryD)) (ap₂ treePair (encoded.comp j)
      (ap₂ treePair (encoded.comp (leftBits D uD)) (encoded.comp (leftBits D yD)))))))

/-- A call to `A` on its typed query at the level `j`; the context is `B`'s half. -/
def request (j : PolyTimeFun Data ℕ) : PolyTimeFun Data (Bool × Data) :=
  (const true).pair (ap₂ treePair (ap₂ treePair progD (queryA D j))
    (ap₂ treePair (const (.cons .nil .nil)) (encoded.comp (answerB B D))))

/-- The call for the dimension; the context is `B`'s dimension. -/
def requestDim : PolyTimeFun Data (Bool × Data) :=
  (const true).pair (ap₂ treePair (ap₂ treePair progD (ap₂ treePair nD (const .nil)))
    (ap₂ treePair (const .nil) (encoded.comp ((map (const true)).comp (dimB D)))))

/-- The marginal's level for `A`, at most `ℓa`. -/
def levA : PolyTimeFun Data ℕ := ite (ap₂ leNat lev levelA) lev levelA

/-- The direct answer beyond `A`'s level: zero on `A`'s half. -/
def direct : PolyTimeFun Data (Bool × Data) :=
  (const false).pair (encoded.comp (append.comp (((map (const false)).comp
    (ite (ap₂ SAT.ArrayProg.eqNat kind (const 2)) (leftBits D yD) (leftBits D uD))).pair
      (answerB B D))))

/-- **The router.** -/
def route : PolyTimeFun Data (Bool × Data) :=
  ite (ap₂ treeEq qD (const Data.nil)) (requestDim D)
    (ite (ap₂ SAT.ArrayProg.eqNat kind (const 1)) (request B D (levA))
      (ite (ap₂ leNat lev levelA) (request B D lev) (direct B D)))

/-- **The post-processor**: `A`'s bits then `B`'s, or the sum of the dimensions. -/
def post : PolyTimeFun (Data × Data) Data :=
  ite (rawTruthProg.comp (treeHead.comp fst))
    (encoded.comp (append.comp ((readBits.comp snd).pair (readBits.comp (treeTail.comp fst)))))
    (encoded.comp (addUnary.comp ((readNat.comp snd).pair
      (length.comp (readBits.comp (treeTail.comp fst))))))

/-- The routed stage of the core. -/
def stage : Prog := Prog.routeOneCall (route B D) selfUniversal.univ post

/-- The parameter stage of the core. -/
def stage0 : Prog := Prog.routeOneCall route0 selfUniversal.univ post0

/-- The core of the product sampler: the parameters, then the routed call. -/
def core : Prog := .let_ stage0 (stage B D)

theorem stage_closed : (stage B D).WellScoped 1 :=
  Prog.routeOneCall_closed _ selfUniversal.closed post

theorem stage0_closed : stage0.WellScoped 1 :=
  Prog.routeOneCall_closed _ selfUniversal.closed post0

theorem core_closed : (core B D).WellScoped 1 :=
  ⟨stage0_closed, (stage_closed B D).mono (by omega) _⟩

/-- The product sampler's program: the core with `(A.prog, ℓa, parProg)` hardcoded. -/
def prog (ap : Prog) (ℓa : ℕ) (pp : Prog) : Prog := hardcode (core B D) (encode (ap, ℓa, pp))

theorem prog_closed (ap : Prog) (ℓa : ℕ) (pp : Prog) : (prog B D ap ℓa pp).WellScoped 1 :=
  hardcode_wellScoped (core_closed B D) _

/-! ## The router on well-formed queries -/

theorem take_reverse_reverse {α : Type*} (l : List α) {a b : ℕ} (h : l.length = a + b) :
    (l.reverse.drop b).reverse = l.take a := by
  rw [List.drop_reverse, List.reverse_reverse, h, Nat.add_sub_cancel]

theorem drop_reverse_reverse {α : Type*} (l : List α) {a b : ℕ} (h : l.length = a + b) :
    (l.reverse.take b).reverse = l.drop a := by
  rw [List.take_reverse, List.reverse_reverse, h, Nat.add_sub_cancel]

variable {Ta Tb : Type*} [SizedEncoding Ta] [SizedEncoding Tb] (ap : Prog) (ℓa : ℕ) (pp : Prog)
  (pdn : Data) (n : ℕ)

/-- The input of the routed stage on a typed query. -/
abbrev input (q : TypedSampler.Query (Ta × Tb)) : Data :=
  .cons pdn (.cons (encode (ap, ℓa, pp)) (encode (n, q)))

section Atype

variable (ta : Ta) (tb : Tb) (q : Sampler.Query)

local notation "X" => input ap ℓa pp pdn n (TypedSampler.Query.atType (ta, tb) q)

theorem parsedQ_input : parsedQ X =
    (encode n, q.toTuple.1, q.toTuple.2.1.toBool, q.toTuple.2.2.1, q.toTuple.2.2.2.1,
      q.toTuple.2.2.2.2) := by
  change parse (encode (n, q)) = _
  exact parse_query n q

@[simp] theorem kind_input : kind X = q.toTuple.1 := by
  simp only [kind, comp_apply, parsedQ_input, pKind, fst_apply, snd_apply]
@[simp] theorem lev_input : lev X = q.toTuple.2.2.1 := by
  simp only [lev, comp_apply, parsedQ_input, pLevel, fst_apply, snd_apply]
@[simp] theorem uD_input : uD X = q.toTuple.2.2.2.1 := by
  simp only [uD, comp_apply, parsedQ_input, pU, fst_apply, snd_apply]
@[simp] theorem yD_input : yD X = q.toTuple.2.2.2.2 := by
  simp only [yD, comp_apply, parsedQ_input, pY, snd_apply]
@[simp] theorem levelA_input : levelA X = ℓa := by
  change readNat (encode ℓa) = ℓa
  exact readNat_encode ℓa
@[simp] theorem dimB_input : dimB D X = D pdn := rfl
@[simp] theorem qD_input : qD X = .cons (encode (ta, tb)) (encode q) := rfl
@[simp] theorem tagD_input : tagD X = .cons (encode ta) (encode tb) := rfl
@[simp] theorem pdD_input : pdD X = pdn := rfl
@[simp] theorem progD_input : progD X = encode ap := rfl
@[simp] theorem nD_input : nD X = encode n := rfl

theorem answerB_input : answerB B D X =
    B (pdn, encode tb, q.toTuple.1, q.toTuple.2.2.1,
      ((q.toTuple.2.2.2.1).reverse.take (D pdn).length).reverse,
      ((q.toTuple.2.2.2.2).reverse.take (D pdn).length).reverse) := by
  simp only [answerB, rightBits, comp_apply, pair_apply, kind_input, lev_input, uD_input,
    yD_input, dimB_input, reverse_apply, take_apply, pdD_input, tagD_input,
    treeTail_cons]

theorem queryA_input (j : PolyTimeFun Data ℕ) : queryA D j X =
    .cons (encode n) (.cons (encode ta) (encode (q.toTuple.1, q.toTuple.2.1, j X,
      ((q.toTuple.2.2.2.1).reverse.drop (D pdn).length).reverse,
      ((q.toTuple.2.2.2.2).reverse.drop (D pdn).length).reverse))) := by
  simp only [queryA, leftBits, ap₂_apply, comp_apply, pair_apply, treePair_apply, uD_input,
    yD_input, dimB_input, reverse_apply, drop_apply, encoded_apply]
  rfl

end Atype

theorem route_dimension :
    route B D (input ap ℓa pp pdn n
      (TypedSampler.Query.dimension : TypedSampler.Query (Ta × Tb))) =
      (true, .cons (.cons (encode ap) (.cons (encode n) .nil))
        (.cons .nil (encode ((D pdn).map fun _ => true)))) := by
  have h : qD (input ap ℓa pp pdn n (TypedSampler.Query.dimension :
      TypedSampler.Query (Ta × Tb))) = Data.nil := rfl
  have hd : dimB D (input ap ℓa pp pdn n (TypedSampler.Query.dimension :
      TypedSampler.Query (Ta × Tb))) = D pdn := rfl
  simp only [route, PolyTimeFun.ite_apply, ap₂_apply, treeEq_apply, const_apply, h,
    decide_true, if_true, requestDim, pair_apply, treePair_apply, comp_apply,
    encoded_apply, map_apply, hd]
  rfl

theorem route_atType (ta : Ta) (tb : Tb) (q : Sampler.Query) :
    route B D (input ap ℓa pp pdn n (TypedSampler.Query.atType (ta, tb) q)) =
      if q.toTuple.1 = 1 then
        request B D levA (input ap ℓa pp pdn n (TypedSampler.Query.atType (ta, tb) q))
      else if q.toTuple.2.2.1 ≤ ℓa then
        request B D lev (input ap ℓa pp pdn n (TypedSampler.Query.atType (ta, tb) q))
      else direct B D (input ap ℓa pp pdn n (TypedSampler.Query.atType (ta, tb) q)) := by
  have h : qD (input ap ℓa pp pdn n (TypedSampler.Query.atType (ta, tb) q)) ≠ Data.nil := by
    simp
  simp only [route, PolyTimeFun.ite_apply, ap₂_apply, treeEq_apply, const_apply, h,
    decide_false, Bool.false_eq_true, if_false, SAT.ArrayProg.eqNat_apply, kind_input,
    decide_eq_true_eq, leNat_apply, lev_input, levelA_input]

theorem levA_input (ta : Ta) (tb : Tb) (q : Sampler.Query) :
    levA (input ap ℓa pp pdn n (TypedSampler.Query.atType (ta, tb) q)) =
      if q.toTuple.2.2.1 ≤ ℓa then q.toTuple.2.2.1 else ℓa := by
  simp only [levA, PolyTimeFun.ite_apply, ap₂_apply, leNat_apply, lev_input, levelA_input,
    decide_eq_true_eq]

theorem request_input (ta : Ta) (tb : Tb) (q : Sampler.Query) (j : PolyTimeFun Data ℕ) :
    request B D j (input ap ℓa pp pdn n (TypedSampler.Query.atType (ta, tb) q)) =
      (true, .cons (.cons (encode ap) (queryA D j
          (input ap ℓa pp pdn n (TypedSampler.Query.atType (ta, tb) q))))
        (.cons (.cons .nil .nil) (encode (answerB B D
          (input ap ℓa pp pdn n (TypedSampler.Query.atType (ta, tb) q)))))) := rfl

theorem direct_input (ta : Ta) (tb : Tb) (q : Sampler.Query) :
    direct B D (input ap ℓa pp pdn n (TypedSampler.Query.atType (ta, tb) q)) =
      (false, encode ((if q.toTuple.1 = 2 then
          ((q.toTuple.2.2.2.2).reverse.drop (D pdn).length).reverse
        else ((q.toTuple.2.2.2.1).reverse.drop (D pdn).length).reverse).map (fun _ => false)
        ++ answerB B D (input ap ℓa pp pdn n (TypedSampler.Query.atType (ta, tb) q)))) := by
  simp only [direct, pair_apply, const_apply, comp_apply, encoded_apply, append_apply,
    map_apply, PolyTimeFun.ite_apply, ap₂_apply, SAT.ArrayProg.eqNat_apply, kind_input,
    decide_eq_true_eq]
  split_ifs <;> simp only [leftBits, comp_apply, pair_apply, reverse_apply, drop_apply,
    uD_input, yD_input, dimB_input] <;> rfl

theorem post_bits (bA bB : BitStr) :
    post (.cons (.cons .nil .nil) (encode bB), encode bA) = encode (bA ++ bB) := by
  simp only [post, PolyTimeFun.ite_apply, comp_apply, fst_apply, snd_apply, treeHead_cons,
    treeTail_cons, encoded_apply, append_apply, pair_apply, readBits_encode]
  rfl

theorem post_dim (d : ℕ) (bB : BitStr) :
    post (.cons .nil (encode bB), encode d) = encode (d + bB.length) := by
  simp only [post, PolyTimeFun.ite_apply, comp_apply, fst_apply, snd_apply, treeHead_cons,
    treeTail_cons, encoded_apply, pair_apply, readBits_encode, readNat_encode, addUnary_apply,
    length_apply, length_unary]
  rfl

/-- Every call the router makes keeps the index. -/
theorem route_call_shape (p H nD' q payload : Data)
    (h : route B D (.cons p (.cons H (.cons nD' q))) = (true, payload)) :
    ∃ d ctx, payload = .cons (.cons (treeHead H) (.cons nD' d)) ctx := by
  simp only [route, PolyTimeFun.ite_apply] at h
  split_ifs at h
  · exact ⟨_, _, (Prod.mk.inj h).2.symm⟩
  · exact ⟨_, _, (Prod.mk.inj h).2.symm⟩
  · exact ⟨_, _, (Prod.mk.inj h).2.symm⟩
  · have := (Prod.mk.inj h).1
    simp at this

/-- The parameter stage prepends the routine's answer. -/
theorem stage0_runs (q : Data) (t : ℕ) (hpp : pp.Runs (encode n) pdn t) :
    ∃ t', stage0.Runs (.cons (encode (ap, ℓa, pp)) (.cons (encode n) q))
      (.cons pdn (.cons (encode (ap, ℓa, pp)) (.cons (encode n) q))) t' := by
  obtain ⟨tu, -, hu⟩ := selfUniversal.time_le pp (encode n) pdn t hpp
  exact Prog.routeOneCall_indirect route0 selfUniversal.closed post0 _ _ _ pdn tu rfl hu

theorem prog_runs_of_stage (q r : Data) (t t₁ : ℕ) (hpp : pp.Runs (encode n) pdn t)
    (h : (stage B D).Runs (.cons pdn (.cons (encode (ap, ℓa, pp)) (.cons (encode n) q))) r t₁) :
    ∃ t', (prog B D ap ℓa pp).Runs (.cons (encode n) q) r t' := by
  obtain ⟨t₀, h₀⟩ := stage0_runs ap ℓa pp pdn n q t hpp
  exact ⟨_, hardcode_time (core_closed B D)
    (Eval.let_ h₀ (Eval.append_of_wellScoped h (stage_closed B D) _))⟩

theorem prog_runs_call (q a ctx r : Data) (t₀ t : ℕ) (hpp : pp.Runs (encode n) pdn t₀)
    (hroute : route B D (.cons pdn (.cons (encode (ap, ℓa, pp)) (.cons (encode n) q))) =
      (true, .cons (.cons (encode ap) a) ctx))
    (hr : ap.Runs a r t) :
    ∃ t', (prog B D ap ℓa pp).Runs (.cons (encode n) q) (post (ctx, r)) t' := by
  obtain ⟨tu, -, hu⟩ := selfUniversal.time_le ap a r t hr
  obtain ⟨tc, hc⟩ := Prog.routeOneCall_indirect _ selfUniversal.closed post _ _ ctx r tu
    hroute hu
  exact prog_runs_of_stage B D ap ℓa pp pdn n q _ t₀ tc hpp hc

theorem prog_runs_direct (q r : Data) (t₀ : ℕ) (hpp : pp.Runs (encode n) pdn t₀)
    (hroute : route B D (.cons pdn (.cons (encode (ap, ℓa, pp)) (.cons (encode n) q))) =
      (false, r)) :
    ∃ t, (prog B D ap ℓa pp).Runs (.cons (encode n) q) r t := by
  obtain ⟨tc, hc⟩ := Prog.routeOneCall_direct _ selfUniversal.univ post _ _ hroute
  exact prog_runs_of_stage B D ap ℓa pp pdn n q _ t₀ tc hpp hc

end ProductSampler

/-! ## The product sampler -/

namespace TypedSampler

open ProductSampler CLFun

variable {ℓa ℓb : ℕ} {Ta Tb : Type*} [SizedEncoding Ta] [SizedEncoding Tb]
  (A : TypedSampler ℓa Ta) (B : DirectSampler ℓb Tb) (L : ℕ) (hA : 1 ≤ ℓa) (ha : ℓa ≤ L)
  (hb : ℓb ≤ L)

theorem toBits_zero_vec (s : ℕ) : toBits (0 : Fin s → 𝔽₂) = List.replicate s false := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [toBits]

theorem indicatorBits_empty' (s : ℕ) :
    indicatorBits (∅ : Finset (Fin s)) = List.replicate s false := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [indicatorBits]

theorem map_false_eq {l : BitStr} {s : ℕ} (h : l.length = s) :
    l.map (fun _ => false) = List.replicate s false := by
  subst h
  induction l <;> simp_all [List.replicate_succ]

/-- **The product of a typed sampler and a direct sampler**: the types are pairs, the
presentations `prodCL`, and the program calls `A`'s at most once. -/
def prodDirect : TypedSampler L (Ta × Tb) where
  prog := ProductSampler.prog B.answer B.dimProg A.prog ℓa B.parProg
  closed := prog_closed _ _ _ _ _
  dim n := A.dim n + B.dim n
  cl n w t := prodCL L (A.cl n w t.1) (B.cl n t.2) ha hb
  cl_exactlyOn n w t := ExactlyOn.prodCL L (A.cl_exactlyOn n w t.1) (B.cl_exactlyOn n t.2) ha hb
  runs_dimension n := by
    obtain ⟨tp, hp⟩ := B.parProg_runs n
    obtain ⟨t, h⟩ := A.runs_dimension n
    obtain ⟨t', h'⟩ := prog_runs_call B.answer B.dimProg A.prog ℓa B.parProg (B.pd n) n _ _ _ _ tp t hp
      (route_dimension (Ta := Ta) (Tb := Tb) B.answer B.dimProg A.prog ℓa B.parProg (B.pd n) n) h
    rw [post_dim, List.length_map, B.dimProg_eq] at h'
    exact ⟨t', h'⟩
  runs_marginal n w t j z hj hL hz := by
    obtain ⟨tp, hp⟩ := B.parProg_runs n
    obtain ⟨ta, tb⟩ := t
    have hlen : z.length = A.dim n + (B.dimProg (B.pd n)).length := by
      rw [B.dimProg_eq]; exact hz
    set j' := if j ≤ ℓa then j else ℓa with hj'
    have hj1 : 1 ≤ j' := by rw [hj']; split_ifs <;> omega
    have hj2 : j' ≤ ℓa := by rw [hj']; split_ifs <;> omega
    obtain ⟨tA, hA'⟩ := A.runs_marginal n w ta j' (z.take (A.dim n)) hj1 hj2
      (by simp [hz])
    have hroute := route_atType B.answer B.dimProg A.prog ℓa B.parProg (B.pd n) n ta tb (.marginal w j z)
    simp only [Sampler.Query.toTuple, if_true, request_input] at hroute
    have hq : queryA B.dimProg levA (input A.prog ℓa B.parProg (B.pd n) n
        (TypedSampler.Query.atType (ta, tb) (.marginal w j z))) =
        encode (n, TypedSampler.Query.atType ta (.marginal w j' (z.take (A.dim n)))) := by
      rw [queryA_input, levA_input]
      simp only [Sampler.Query.toTuple, take_reverse_reverse z hlen, List.reverse_nil,
        List.drop_nil]
      rfl
    rw [hq] at hroute
    obtain ⟨t', h'⟩ := prog_runs_call B.answer B.dimProg A.prog ℓa B.parProg (B.pd n) n _ _ _ _ tp tA hp hroute hA'
    rw [post_bits, answerB_input] at h'
    simp only [Sampler.Query.toTuple, drop_reverse_reverse z hlen, List.reverse_nil,
      List.take_nil] at h'
    rw [B.answer_marginal n tb j _ hj (by simp [hz])] at h'
    have key : ((A.cl n w ta).truncate j').eval (ofBits (A.dim n) (z.take (A.dim n)))
        = ((A.cl n w ta).truncate j).eval (ofBits (A.dim n) (z.take (A.dim n))) := by
      by_cases hjl : j ≤ ℓa
      · rw [hj', if_pos hjl]
      · rw [hj', if_neg hjl, eval_truncate_of_le _ le_rfl, eval_truncate_of_le _ (by omega)]
    rw [key] at h'
    refine ⟨t', ?_⟩
    rw [toBits_eval_truncate_prodCL L (A.cl_exactlyOn n w ta) (B.cl_exactlyOn n tb),
      leftPart_ofBits, rightPart_ofBits]
    exact h'
  runs_linear n w t j u y hj hL hu hy := by
    obtain ⟨tp, hp⟩ := B.parProg_runs n
    obtain ⟨ta, tb⟩ := t
    obtain ⟨x, rfl⟩ := hu
    have hux : toBits (((prodCL L (A.cl n w ta) (B.cl n tb) ha hb).truncate (j - 1)).eval x)
        = toBits (((A.cl n w ta).truncate (j - 1)).eval (leftPart x))
          ++ toBits (((B.cl n tb).truncate (j - 1)).eval (rightPart x)) :=
      toBits_eval_truncate_prodCL L (A.cl_exactlyOn n w ta) (B.cl_exactlyOn n tb) ha hb _ _
    set u := toBits (((prodCL L (A.cl n w ta) (B.cl n tb) ha hb).truncate (j - 1)).eval x)
    have hul : u.length = A.dim n + (B.dimProg (B.pd n)).length := by
      rw [B.dimProg_eq]; exact length_toBits _
    have hyl : y.length = A.dim n + (B.dimProg (B.pd n)).length := by
      rw [B.dimProg_eq]; exact hy
    have huA : u.take (A.dim n) = toBits (((A.cl n w ta).truncate (j - 1)).eval (leftPart x)) := by
      rw [hux, List.take_left' (length_toBits _)]
    have huB : u.drop (A.dim n) = toBits (((B.cl n tb).truncate (j - 1)).eval (rightPart x)) := by
      rw [hux, List.drop_left' (length_toBits _)]
    have hB := B.answer_linear n tb j (u.drop (A.dim n)) (y.drop (A.dim n)) hj
      ⟨_, huB⟩ (by simp [hy])
    have hroute := route_atType B.answer B.dimProg A.prog ℓa B.parProg (B.pd n) n ta tb (.linear w j u y)
    rw [toBits_mapOfPrefix_prodCL L (A.cl_exactlyOn n w ta) (B.cl_exactlyOn n tb),
      leftPart_ofBits, rightPart_ofBits, leftPart_ofBits, rightPart_ofBits]
    by_cases hjl : j ≤ ℓa
    · simp only [Sampler.Query.toTuple, show (2 : ℕ) ≠ 1 by decide, if_false, hjl, if_true,
        request_input] at hroute
      have hq : queryA B.dimProg lev (input A.prog ℓa B.parProg (B.pd n) n
          (TypedSampler.Query.atType (ta, tb) (.linear w j u y))) =
          encode (n, TypedSampler.Query.atType ta
            (.linear w j (u.take (A.dim n)) (y.take (A.dim n)))) := by
        rw [queryA_input]
        simp only [Sampler.Query.toTuple, take_reverse_reverse u hul, take_reverse_reverse y hyl,
          lev_input]
        rfl
      rw [hq] at hroute
      obtain ⟨tA, hA'⟩ := A.runs_linear n w ta j (u.take (A.dim n)) (y.take (A.dim n)) hj hjl
        ⟨_, huA⟩ (by simp [hy])
      obtain ⟨t', h'⟩ := prog_runs_call B.answer B.dimProg A.prog ℓa B.parProg (B.pd n) n _ _ _ _ tp tA hp hroute hA'
      rw [post_bits, answerB_input] at h'
      simp only [Sampler.Query.toTuple, drop_reverse_reverse u hul,
        drop_reverse_reverse y hyl] at h'
      rw [hB] at h'
      exact ⟨t', h'⟩
    · simp only [Sampler.Query.toTuple, show (2 : ℕ) ≠ 1 by decide, if_false, hjl,
        direct_input, if_true] at hroute
      obtain ⟨t', h'⟩ := prog_runs_direct B.answer B.dimProg A.prog ℓa B.parProg (B.pd n) n _ _ tp hp hroute
      rw [answerB_input] at h'
      simp only [Sampler.Query.toTuple, drop_reverse_reverse u hul, drop_reverse_reverse y hyl,
        take_reverse_reverse y hyl] at h'
      rw [hB, map_false_eq (by simp [hy] : (y.take (A.dim n)).length = A.dim n)] at h'
      refine ⟨t', ?_⟩
      rw [mapOfPrefix_of_le _ (by omega), LinearMap.zero_apply, toBits_zero_vec]
      exact h'
  runs_factor n w t j u hj hL hu := by
    obtain ⟨tp, hp⟩ := B.parProg_runs n
    obtain ⟨ta, tb⟩ := t
    obtain ⟨x, rfl⟩ := hu
    have hux : toBits (((prodCL L (A.cl n w ta) (B.cl n tb) ha hb).truncate (j - 1)).eval x)
        = toBits (((A.cl n w ta).truncate (j - 1)).eval (leftPart x))
          ++ toBits (((B.cl n tb).truncate (j - 1)).eval (rightPart x)) :=
      toBits_eval_truncate_prodCL L (A.cl_exactlyOn n w ta) (B.cl_exactlyOn n tb) ha hb _ _
    set u := toBits (((prodCL L (A.cl n w ta) (B.cl n tb) ha hb).truncate (j - 1)).eval x)
    have hul : u.length = A.dim n + (B.dimProg (B.pd n)).length := by
      rw [B.dimProg_eq]; exact length_toBits _
    have huA : u.take (A.dim n) = toBits (((A.cl n w ta).truncate (j - 1)).eval (leftPart x)) := by
      rw [hux, List.take_left' (length_toBits _)]
    have huB : u.drop (A.dim n) = toBits (((B.cl n tb).truncate (j - 1)).eval (rightPart x)) := by
      rw [hux, List.drop_left' (length_toBits _)]
    have hB := B.answer_factor n tb j (u.drop (A.dim n)) hj ⟨_, huB⟩
    have hroute := route_atType B.answer B.dimProg A.prog ℓa B.parProg (B.pd n) n ta tb (.factor w j u)
    rw [indicatorBits_factorOfPrefix_prodCL L (A.cl_exactlyOn n w ta) (B.cl_exactlyOn n tb),
      leftPart_ofBits, rightPart_ofBits]
    by_cases hjl : j ≤ ℓa
    · simp only [Sampler.Query.toTuple, show (3 : ℕ) ≠ 1 by decide, if_false, hjl, if_true,
        request_input] at hroute
      have hq : queryA B.dimProg lev (input A.prog ℓa B.parProg (B.pd n) n
          (TypedSampler.Query.atType (ta, tb) (.factor w j u))) =
          encode (n, TypedSampler.Query.atType ta (.factor w j (u.take (A.dim n)))) := by
        rw [queryA_input]
        simp only [Sampler.Query.toTuple, take_reverse_reverse u hul, lev_input,
          List.reverse_nil, List.drop_nil]
        rfl
      rw [hq] at hroute
      obtain ⟨tA, hA'⟩ := A.runs_factor n w ta j (u.take (A.dim n)) hj hjl ⟨_, huA⟩
      obtain ⟨t', h'⟩ := prog_runs_call B.answer B.dimProg A.prog ℓa B.parProg (B.pd n) n _ _ _ _ tp tA hp hroute hA'
      rw [post_bits, answerB_input] at h'
      simp only [Sampler.Query.toTuple, drop_reverse_reverse u hul, List.reverse_nil,
        List.take_nil] at h'
      rw [hB] at h'
      exact ⟨t', h'⟩
    · simp only [Sampler.Query.toTuple, show (3 : ℕ) ≠ 1 by decide, if_false, hjl,
        direct_input, show (3 : ℕ) ≠ 2 by decide] at hroute
      obtain ⟨t', h'⟩ := prog_runs_direct B.answer B.dimProg A.prog ℓa B.parProg (B.pd n) n _ _ tp hp hroute
      rw [answerB_input] at h'
      simp only [Sampler.Query.toTuple, drop_reverse_reverse u hul, take_reverse_reverse u hul,
        List.reverse_nil, List.take_nil] at h'
      rw [hB, map_false_eq (by simp [hul, B.dimProg_eq] :
        (u.take (A.dim n)).length = A.dim n)] at h'
      refine ⟨t', ?_⟩
      rw [factorOfPrefix_of_le _ (by omega), indicatorBits_empty']
      exact h'
  halts n d := by
    obtain ⟨tp, hp⟩ := B.parProg_runs n
    have hstage : Halts (stage B.answer B.dimProg)
        (.cons (B.pd n) (.cons (encode (A.prog, ℓa, B.parProg)) (.cons (encode n) d))) := by
      cases h : route B.answer B.dimProg
          (.cons (B.pd n) (.cons (encode (A.prog, ℓa, B.parProg)) (.cons (encode n) d))) with
      | mk call payload =>
        cases call with
        | false =>
          obtain ⟨t, hr⟩ := Prog.routeOneCall_direct _ selfUniversal.univ post _ payload h
          exact ⟨payload, t, hr⟩
        | true =>
          obtain ⟨d', ctx, rfl⟩ := route_call_shape B.answer B.dimProg _ _ _ _ _ h
          obtain ⟨r, t, hr⟩ := A.halts n d'
          obtain ⟨tu, -, hu⟩ := selfUniversal.time_le A.prog _ r t hr
          obtain ⟨tc, hc⟩ := Prog.routeOneCall_indirect _ selfUniversal.closed post _ _ ctx
            r tu h hu
          exact ⟨_, tc, hc⟩
    obtain ⟨r, t, hr⟩ := hstage
    obtain ⟨t', h'⟩ := prog_runs_of_stage B.answer B.dimProg A.prog ℓa B.parProg (B.pd n) n d r
      tp t hp hr
    exact ⟨r, t', h'⟩

end TypedSampler

end MIPRE.CL

end

end

/- MIPRE.Foundations.CL.DetypingClock -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Total clocking of arbitrary typed decision programs

An executable index clock writes a unary cost budget. The clocked universal
machine simulates the arbitrary source program under that budget, and the
wrapper accepts exactly an in-budget return of `encode true`. No termination
or well-scopedness assumption is imposed on the source program.
-/

noncomputable section

namespace MIPRE.CL.Detyping

open Cost Cost.PolyTimeFun Program

/-- An actual index routine that supplies a unary simulation budget. -/
structure ClockProgram where
  budget : ℕ → ℕ
  prog : Prog
  closed : prog.WellScoped 1
  runs : ∀ n, ∃ time, prog.Runs (encode n) (.ofNat (budget n)) time

namespace ClockProgram

/-- A concrete executable clock, useful independently of any index-growth routine. -/
def constant (k : ℕ) : ClockProgram where
  budget _ := k
  prog := .const (.ofNat k)
  closed := trivial
  runs _ := ⟨_, Eval.const _ _⟩

/-- Any polynomial-time unary index routine supplies an executable clock. -/
def ofPolyTimeFun (f : PolyTimeFun ℕ Unary) : ClockProgram where
  budget n := (f n).length
  prog := f.code
  closed := f.closed
  runs n := by
    obtain ⟨time, _, hr⟩ := f.computes n
    exact ⟨time, by simpa only [← encode_unary, unary_length] using hr⟩

theorem evalWithin_eq_some_iff (c : Prog) (x r : Data) (k : ℕ) :
    evalWithin c x k = some r ↔ ∃ time ≤ k, c.Runs x r time := by
  classical
  unfold evalWithin
  by_cases h : ∃ r time, time ≤ k ∧ c.Runs x r time
  · rw [dif_pos h]
    obtain ⟨time, ht, hr⟩ := h.choose_spec
    constructor
    · intro he
      have he' := Option.some.inj he
      exact ⟨time, ht, he' ▸ hr⟩
    · rintro ⟨t, ht', hr'⟩
      exact congrArg some (hr.deterministic hr').1
  · rw [dif_neg h]
    constructor
    · intro he; cases he
    · rintro ⟨time, ht, hr⟩
      exact False.elim (h ⟨r, time, ht, hr⟩)

/-- The success tag carries precisely the source result of an in-budget run. -/
theorem clockedResult_eq_iff (c : Prog) (x r : Data) (k : ℕ) :
    clockedResult c x k = .cons (encode true) r ↔ ∃ time ≤ k, c.Runs x r time := by
  have he : clockedResult c x k = .cons (encode true) r ↔ evalWithin c x k = some r := by
    cases h : evalWithin c x k <;> simp [clockedResult, h, encode, Data.ofBool]
  exact he.trans (evalWithin_eq_some_iff c x r k)

def clockRoute : PolyTimeFun Data (Bool × Data) :=
  (const true).pair (ap₂ treePair
    (encoded.comp (readNat.comp treeHead)) (PolyTimeFun.id Data))

def clockPost (source : Prog) : PolyTimeFun (Data × Data) Data :=
  ap₂ treePair snd (ap₂ treePair (const (encode source)) fst)

def checkResult : PolyTimeFun Data Bool :=
  ap₂ treeEq (PolyTimeFun.id Data) (const (Data.cons (encode true) (encode true)))

def clockStage (C : ClockProgram) (source : Prog) : Prog :=
  Prog.routeOneCall clockRoute C.prog (clockPost source)

theorem clockStage_closed (C : ClockProgram) (source : Prog) :
    (clockStage C source).WellScoped 1 := Prog.routeOneCall_closed _ C.closed _

theorem clockStage_runs (C : ClockProgram) (source : Prog) (x : Data) :
    ∃ time, (clockStage C source).Runs x
      (.cons (.ofNat (C.budget (readNat (treeHead x)))) (.cons (encode source) x)) time := by
  obtain ⟨time, hr⟩ := C.runs (readNat (treeHead x))
  exact Prog.routeOneCall_indirect clockRoute C.closed (clockPost source) x _ x _ time rfl hr

def wrapProg (C : ClockProgram) (U : ClockedUniversalMachine) (source : Prog) : Prog :=
  .let_ (clockStage C source) (.let_ U.univT checkResult.code)

theorem wrapProg_closed (C : ClockProgram) (U : ClockedUniversalMachine) (source : Prog) :
    (wrapProg C U source).WellScoped 1 :=
  ⟨clockStage_closed C source, U.closed.mono (by omega) _, checkResult.closed.mono (by omega) _⟩

/-- The exact Boolean returned by the executable clock wrapper on every raw input. -/
theorem wrapProg_runs (C : ClockProgram) (U : ClockedUniversalMachine) (source : Prog) (x : Data) :
    ∃ time, (wrapProg C U source).Runs x
      (encode (decide (clockedResult source x (C.budget (readNat (treeHead x))) =
        .cons (encode true) (encode true)))) time := by
  obtain ⟨tc, hc⟩ := clockStage_runs C source x
  obtain ⟨tu, _, hu⟩ := U.run source x (C.budget (readNat (treeHead x)))
  obtain ⟨tr, _, hr⟩ := checkResult.computes
    (clockedResult source x (C.budget (readNat (treeHead x))))
  exact ⟨_, Eval.let_ hc (Eval.append_of_wellScoped
    (Eval.let_ hu (Eval.append_of_wellScoped hr checkResult.closed _))
      ⟨U.closed, checkResult.closed.mono (by omega) _⟩ _)⟩

theorem wrapProg_halts (C : ClockProgram) (U : ClockedUniversalMachine) (source : Prog)
    (x : Data) : Halts (wrapProg C U source) x := by
  obtain ⟨time, hr⟩ := wrapProg_runs C U source x
  exact ⟨_, time, hr⟩

/-- The explicit wrapper cost, including clock generation and universal simulation. -/
def wrapCost (C : ClockProgram) (U : ClockedUniversalMachine) (source : Prog)
    (x : Data) (clockTime : ℕ) : ℕ :=
  let n := readNat (treeHead x)
  let k := C.budget n
  let G := U.bound.eval (k + esize source + x.size)
  clockRoute.timeBound.eval x.size + 3 * esize n + 3 * x.size + (2 * k + 1) + clockTime +
    (clockPost source).timeBound.eval (x.size + (2 * k + 1) + 1) + 18 +
    G + checkResult.timeBound.eval G + 2

/-- Runtime overhead is explicit once the executable clock's own runtime is bounded. -/
theorem wrapProg_haltsWithin (C : ClockProgram) (U : ClockedUniversalMachine) (source : Prog)
    (x : Data) (clockTime : ℕ)
    (hC : HaltsWithin C.prog (encode (readNat (treeHead x))) clockTime) :
    HaltsWithin (wrapProg C U source) x (wrapCost C U source x clockTime) := by
  let n := readNat (treeHead x)
  let k := C.budget n
  let G := U.bound.eval (k + esize source + x.size)
  obtain ⟨tc, hc⟩ := C.runs n
  obtain ⟨r, tr, htr, hrc⟩ := hC
  have htc : tc ≤ clockTime := by
    have he := (hc.deterministic hrc).2
    omega
  obtain ⟨ts, hts, hs⟩ := Prog.routeOneCall_indirect_cost clockRoute C.closed
    (clockPost source) x (encode n) x (.ofNat k) tc rfl hc
  obtain ⟨tu, htu, hu⟩ := U.run source x k
  obtain ⟨tp, htp, hp⟩ := checkResult.computes (clockedResult source x k)
  have hres : (clockedResult source x k).size ≤ G := hu.size_le.trans htu
  have htpG : tp ≤ checkResult.timeBound.eval G :=
    htp.trans (polynomial_eval_mono _ hres)
  refine ⟨_, _, ?_, Eval.let_ hs (Eval.append_of_wellScoped
    (Eval.let_ hu (Eval.append_of_wellScoped hp checkResult.closed _))
      ⟨U.closed, checkResult.closed.mono (by omega) _⟩ _)⟩
  change tu ≤ G at htu
  simp only [Data.size_ofNat] at hts
  change ts ≤ clockRoute.timeBound.eval x.size + 3 * esize n + 3 * x.size +
    (2 * k + 1) + tc + (clockPost source).timeBound.eval (x.size + (2 * k + 1) + 1) + 18 at hts
  change ts + (tu + tp + 1) + 1 ≤ clockRoute.timeBound.eval x.size +
    3 * esize n + 3 * x.size + (2 * k + 1) + clockTime +
      (clockPost source).timeBound.eval (x.size + (2 * k + 1) + 1) + 18 +
      G + checkResult.timeBound.eval G + 2
  omega

/-- Acceptance is exactly acceptance of the source within the computed cost budget. -/
theorem wrapProg_accepts_iff (C : ClockProgram) (U : ClockedUniversalMachine) (source : Prog)
    (x : Data) :
    (∃ time, (wrapProg C U source).Runs x (encode true) time) ↔
      ∃ time ≤ C.budget (readNat (treeHead x)), source.Runs x (encode true) time := by
  obtain ⟨time, hout⟩ := wrapProg_runs C U source x
  rw [← clockedResult_eq_iff]
  constructor
  · rintro ⟨t, hr⟩
    have hb := encode_injective (hout.deterministic hr).1
    exact of_decide_eq_true hb
  · intro h
    exact ⟨time, by simpa only [h, decide_true] using hout⟩

/-- The genuine typed decider obtained by clocking arbitrary source code. -/
def wrap {T : Type*} [SizedEncoding T] (C : ClockProgram) (U : ClockedUniversalMachine)
    (source : Prog) : TypedDecider T where
  prog := wrapProg C U source
  closed := wrapProg_closed C U source

theorem wrap_total {T : Type*} [SizedEncoding T] (C : ClockProgram)
    (U : ClockedUniversalMachine) (source : Prog) : (C.wrap (T := T) U source).Total :=
  fun n d => wrapProg_halts C U source (.cons (encode n) d)

theorem wrap_accepts_iff {T : Type*} [SizedEncoding T] (C : ClockProgram)
    (U : ClockedUniversalMachine) (source : Prog)
    (n : ℕ) (u : T) (x : BitStr) (v : T) (y a b : BitStr) :
    (C.wrap U source).Accepts n u x v y a b ↔
      ∃ time ≤ C.budget n, source.Runs (encode (n, u, x, v, y, a, b)) (encode true) time := by
  change (∃ time, (wrapProg C U source).Runs _ _ time) ↔ _
  rw [wrapProg_accepts_iff]
  simp only [encode_prod, treeHead_cons, readNat_encode]

/-- Whenever a source run is known to fit, clocking preserves its acceptance predicate. -/
theorem wrap_accepts_iff_of_bounded {T : Type*} [SizedEncoding T] (C : ClockProgram)
    (U : ClockedUniversalMachine) (D : TypedDecider T)
    (n : ℕ) (u : T) (x : BitStr) (v : T) (y a b : BitStr)
    (h : HaltsWithin D.prog (encode (n, u, x, v, y, a, b)) (C.budget n)) :
    (C.wrap U D.prog).Accepts n u x v y a b ↔ D.Accepts n u x v y a b := by
  rw [wrap_accepts_iff]
  constructor
  · rintro ⟨time, _, hr⟩; exact ⟨time, hr⟩
  · rintro ⟨time, hr⟩
    obtain ⟨r, t, ht, hout⟩ := h
    exact ⟨time, (hout.deterministic hr).2 ▸ ht, hr⟩

/-- The wrapper instantiated with the proved clocked self-interpreter. -/
def decider {T : Type*} [SizedEncoding T] (C : ClockProgram) (source : Prog) : TypedDecider T :=
  C.wrap selfClockedUniversal source

theorem decider_total {T : Type*} [SizedEncoding T] (C : ClockProgram) (source : Prog) :
    (C.decider (T := T) source).Total := wrap_total C selfClockedUniversal source

theorem decider_accepts_iff {T : Type*} [SizedEncoding T] (C : ClockProgram) (source : Prog)
    (n : ℕ) (u : T) (x : BitStr) (v : T) (y a b : BitStr) :
    (C.decider source).Accepts n u x v y a b ↔
      ∃ time ≤ C.budget n, source.Runs (encode (n, u, x, v, y, a, b)) (encode true) time :=
  wrap_accepts_iff C selfClockedUniversal source n u x v y a b

end ClockProgram
end MIPRE.CL.Detyping

end
end

/- MIPRE.Foundations.Introspection.ClockArithmetic -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Executable arithmetic for the introspection clock

One fixed program, for each constant exponent, reads binary `λ` and `n` and
writes the unary budget `2^((λ*n+1)^k)`. The large output is constructed by
proved unary arithmetic programs; it is never embedded in the program text.
-/

noncomputable section

namespace MIPRE.Introspection.ClockArithmetic

open Cost Cost.Prog Polynomial

def unaryCost (n : ℕ) : ℕ :=
  (Nat.size n + 2) * ((n + 1) * (4 * n + 14) + 7 * esize n + 8 * n + 90)

def bothUnary : Prog :=
  .elim 0 .nil (.let_ (callVar 0 toUnaryProg)
    (.let_ (callVar 2 toUnaryProg) (.cons (.var 1) (.var 0))))

theorem bothUnary_closed : bothUnary.WellScoped 1 := by
  refine ⟨by omega, trivial, ?_⟩
  exact ⟨callVar_wellScoped (by omega) toUnaryProg_wellScoped,
    callVar_wellScoped (by omega) toUnaryProg_wellScoped, by simp [WellScoped]⟩

theorem bothUnary_runs (a b : ℕ) :
    ∃ time ≤ unaryCost a + unaryCost b + esize a + esize b + 2 * a + 2 * b + 20,
      bothUnary.Runs (encode (a, b)) (.cons (.ofNat a) (.ofNat b)) time := by
  obtain ⟨ta, hta, ha⟩ := toUnaryProg_runs a
  obtain ⟨tb, htb, hb⟩ := toUnaryProg_runs b
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := encode a) (b := encode b) (by rfl)
    (Eval.let_ (callVar_eval (i := 0) toUnaryProg_wellScoped (by simp) ha)
      (Eval.let_ (callVar_eval (i := 2) toUnaryProg_wellScoped (by simp) hb)
        (Eval.cons (Eval.var_of_get (i := 1) (by simp)) (Eval.var_of_get (i := 0) (by simp)))))⟩
  simp only [Data.size_ofNat]
  change ta ≤ unaryCost a at hta
  change tb ≤ unaryCost b at htb
  have hae : (encode a).size = esize a := rfl
  have hbe : (encode b).size = esize b := rfl
  omega

def powerCoeffs (k : ℕ) : List ℕ := List.replicate k 0 ++ [1]

theorem powerCoeffs_eval (k m : ℕ) : Data.polyEval (powerCoeffs k) m = m ^ k := by
  induction k with
  | zero => simp [powerCoeffs, Data.polyEval]
  | succ k ih =>
    simpa only [powerCoeffs, List.replicate_succ, List.cons_append, Data.polyEval,
      Nat.zero_add, pow_succ, Nat.mul_comm] using congrArg (m * ·) ih

def powerBound (k : ℕ) : Polynomial ℕ := (polyProg_runs (powerCoeffs k)).choose

theorem power_runs (k m : ℕ) : ∃ time ≤ (powerBound k).eval m,
    (polyProg (powerCoeffs k)).Runs (.ofNat m) (.ofNat (m ^ k)) time := by
  simpa only [powerCoeffs_eval, powerBound, Prog.Runs] using
    (polyProg_runs (powerCoeffs k)).choose_spec m []

def mulCost (a b : ℕ) : ℕ :=
  (b + 1) * ((a + 1) * (4 * a + 2 * (a * b) + 15) + 4 * a + 4 * (a * b) + 2 * b + 41) +
    2 * b + 10

def uniformProg (k : ℕ) : Prog :=
  .let_ bothUnary (.let_ mulProg (.let_ (.cons .nil (.var 0))
    (.let_ (polyProg (powerCoeffs k)) (.let_ expBitsProg toUnaryProg))))

theorem uniformProg_closed (k : ℕ) : (uniformProg k).WellScoped 1 := by
  exact ⟨bothUnary_closed, mulProg_wellScoped.mono (by omega) _,
    ⟨trivial, by simp [WellScoped]⟩, (polyProg_wellScoped _).mono (by omega) _,
    expBitsProg_wellScoped.mono (by omega) _, toUnaryProg_wellScoped.mono (by omega) _⟩

def uniformCost (k lam n : ℕ) : ℕ :=
  let m := lam * n + 1
  let q := m ^ k
  unaryCost lam + unaryCost n + esize lam + esize n + 2 * lam + 2 * n + 20 +
    mulCost lam n + 2 * (lam * n) + 4 + (powerBound k).eval m +
    (q + 2) * (4 * q + 20) + unaryCost (ansBound k lam n) + 5

theorem uniformProg_runs (k lam n : ℕ) :
    ∃ time ≤ uniformCost k lam n,
      (uniformProg k).Runs (encode (lam, n)) (.ofNat (ansBound k lam n)) time := by
  obtain ⟨t₁, ht₁, h₁⟩ := bothUnary_runs lam n
  obtain ⟨t₂, ht₂, h₂⟩ := mulProg_runs lam n
  obtain ⟨t₃, ht₃, h₃⟩ := power_runs k (lam * n + 1)
  obtain ⟨t₄, ht₄, h₄⟩ := expBitsProg_runs ((lam * n + 1) ^ k)
  obtain ⟨t₅, ht₅, h₅⟩ := toUnaryProg_runs (ansBound k lam n)
  have hs : (Prog.cons .nil (.var 0)).Runs (.ofNat (lam * n))
      (.ofNat (lam * n + 1)) (2 * (lam * n) + 4) := by
    have h := Eval.cons (Eval.nil [Data.ofNat (lam * n)])
        (Eval.var_of_get (env := [Data.ofNat (lam * n)]) (i := 0)
          (v := .ofNat (lam * n)) (by simp))
    exact h.cast_cost (by simp only [Data.size_ofNat]; omega)
  refine ⟨_, ?_, Eval.let_ h₁ (Eval.append_of_wellScoped
    (Eval.let_ h₂ (Eval.append_of_wellScoped
      (Eval.let_ hs (Eval.append_of_wellScoped
        (Eval.let_ h₃ (Eval.append_of_wellScoped
          (Eval.let_ h₄ (Eval.append_of_wellScoped h₅ toUnaryProg_wellScoped _))
          ⟨expBitsProg_wellScoped, toUnaryProg_wellScoped.mono (by omega) _⟩ _))
        ⟨polyProg_wellScoped _, expBitsProg_wellScoped.mono (by omega) _,
          toUnaryProg_wellScoped.mono (by omega) _⟩ _))
      ⟨⟨trivial, by simp [WellScoped]⟩, (polyProg_wellScoped _).mono (by omega) _,
        expBitsProg_wellScoped.mono (by omega) _, toUnaryProg_wellScoped.mono (by omega) _⟩ _))
    ⟨mulProg_wellScoped, ⟨trivial, by simp [WellScoped]⟩,
      (polyProg_wellScoped _).mono (by omega) _, expBitsProg_wellScoped.mono (by omega) _,
      toUnaryProg_wellScoped.mono (by omega) _⟩ _)⟩
  change t₂ ≤ mulCost lam n at ht₂
  change t₄ ≤ ((lam * n + 1) ^ k + 2) * (4 * (lam * n + 1) ^ k + 20) at ht₄
  change t₅ ≤ unaryCost (ansBound k lam n) at ht₅
  dsimp only [uniformCost]
  omega

end MIPRE.Introspection.ClockArithmetic

end
end

/- MIPRE.Foundations.OracularSampler -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# The typed oracularized sampler

Piece O3 of `planning/oracularization.md` (issue #189): the sampler of the paper's typed
oracularized verifier (`sec:orac-def`) as a `CL.TypedSampler` over the three roles, whose typed CL
functions are `roleFamily` of the input sampler's (the identity for the oracle, the input's for the
isolated players) — the half of `lem:oracle-effective-interface` about the sampler.

The program is the fixed core `OracleSampler.core`, run on the input sampler's program through
the s-m-n construction `hardcode`, as the repeated sampler is. The core routes a typed query with
at most one call to the input sampler, through the universal machine:

* the dimension query is forwarded unchanged;
* a query at an isolated role is forwarded as the query of the corresponding original player;
* a query at the oracle role is answered from the query itself, with no call at all: the
  identity's marginals are the seed, its first stage map is the identity and its later ones zero,
  its first factor space is everything and its later ones nothing. The zero vectors are written
  over the supplied vector rather than over the dimension, so the core never allocates by a
  dimension it has not been given.
-/

namespace MIPRE

open Cost Cost.PolyTimeFun

/-! ## The identity's queries -/

namespace CL.CLFun

variable {F : Type*} [Semiring F] {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem factorOfPrefix_trivialOn (ℓ k : ℕ) (u : ι → F) :
    (trivialOn ℓ : CLFun F ι ℓ).factorOfPrefix k u = ∅ := by
  induction ℓ generalizing k u with
  | zero => rfl
  | succ ℓ ih => cases k <;> simp [trivialOn, ih]

theorem mapOfPrefix_trivialOn (ℓ k : ℕ) (u : ι → F) :
    (trivialOn ℓ : CLFun F ι ℓ).mapOfPrefix k u = 0 := by
  induction ℓ generalizing k u with
  | zero => rfl
  | succ ℓ ih =>
    cases k with
    | zero => rfl
    | succ k => simp [trivialOn, ih]

/-- Every marginal of the identity from the first on is the identity. -/
theorem eval_truncate_ident (ℓ j : ℕ) (hj : 1 ≤ j) (x : ι → F) :
    ((ident ℓ : CLFun F ι (ℓ + 1)).truncate j).eval x = x := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  funext i
  simp [ident]

theorem mapOfPrefix_ident_zero (ℓ : ℕ) (u : ι → F) :
    (ident ℓ : CLFun F ι (ℓ + 1)).mapOfPrefix 0 u = proj Finset.univ := rfl

theorem mapOfPrefix_ident_succ (ℓ k : ℕ) (u : ι → F) :
    (ident ℓ : CLFun F ι (ℓ + 1)).mapOfPrefix (k + 1) u = 0 :=
  mapOfPrefix_trivialOn ℓ k _

theorem factorOfPrefix_ident_zero (ℓ : ℕ) (u : ι → F) :
    (ident ℓ : CLFun F ι (ℓ + 1)).factorOfPrefix 0 u = Finset.univ := rfl

theorem factorOfPrefix_ident_succ (ℓ k : ℕ) (u : ι → F) :
    (ident ℓ : CLFun F ι (ℓ + 1)).factorOfPrefix (k + 1) u = ∅ :=
  factorOfPrefix_trivialOn ℓ k _

end CL.CLFun

namespace CL

theorem toBits_zero' (s : ℕ) : toBits (0 : Fin s → 𝔽₂) = List.replicate s false := by
  simp [toBits]

theorem indicatorBits_univ_eq (s : ℕ) :
    indicatorBits (Finset.univ : Finset (Fin s)) = List.replicate s true := by
  simp [indicatorBits]

theorem indicatorBits_empty_eq (s : ℕ) :
    indicatorBits (∅ : Finset (Fin s)) = List.replicate s false := by
  simp [indicatorBits]

@[simp] theorem _root_.MIPRE.Cost.PolyTimeFun.const_toFun {α β : Type*} [SizedEncoding α]
    [SizedEncoding β] (b : β) : (PolyTimeFun.const b : PolyTimeFun α β).toFun = fun _ => b := rfl

@[simp] theorem encode_typedQuery_dimension {T : Type*} [SizedEncoding T] :
    (encode (TypedSampler.Query.dimension : TypedSampler.Query T) : Data) = .nil := rfl

@[simp] theorem encode_typedQuery_atType {T : Type*} [SizedEncoding T] (t : T)
    (q : Sampler.Query) :
    (encode (TypedSampler.Query.atType t q) : Data) = .cons (encode t) (encode q) := rfl

/-- A query with its player replaced; the dimension query has none. -/
def Sampler.Query.withPlayer (w : Player) : Sampler.Query → Sampler.Query
  | .dimension => .dimension
  | .marginal _ j z => .marginal w j z
  | .linear _ j u y => .linear w j u y
  | .factor _ j u => .factor w j u

end CL

/-! ## Roles as data -/

/-- The roles as numbers: the oracle `0`, the isolated Alice `1`, the isolated Bob `2`. -/
def Role.toNat : Role → ℕ
  | .oracle => 0
  | .alice => 1
  | .bob => 2

/-- Reading a role back. -/
def Role.ofNat? : ℕ → Option Role
  | 0 => some .oracle
  | 1 => some .alice
  | 2 => some .bob
  | _ => none

instance : SizedEncoding Role where
  encode r := encode r.toNat
  decode d := (decode d : Option ℕ).bind Role.ofNat?
  decode_encode r := by cases r <;> simp [SizedEncoding.decode_encode, Role.toNat, Role.ofNat?]

theorem encode_role_oracle : (encode Role.oracle : Data) = .nil := rfl

theorem encode_role_alice : (encode Role.alice : Data) = .cons (.cons .nil .nil) .nil := rfl

theorem encode_role_bob : (encode Role.bob : Data) = .cons .nil (.cons (.cons .nil .nil) .nil) :=
  rfl

/-! ## The core -/

namespace OracleSampler

open CL CL.Detyping.Program

/-- The input sampler's program, hardcoded first. -/
noncomputable def sD : PolyTimeFun Data Data := treeHead
/-- The index. -/
noncomputable def nD : PolyTimeFun Data Data := treeHead.comp treeTail
/-- The typed query, `nil` for the dimension query. -/
noncomputable def qD : PolyTimeFun Data Data := treeTail.comp treeTail
/-- The type of a typed query. -/
noncomputable def tagD : PolyTimeFun Data Data := treeHead.comp qD
/-- The untyped query of a typed query. -/
noncomputable def queryD : PolyTimeFun Data Data := treeTail.comp qD

/-- A call to the input sampler, through the universal machine, on the query `q`. -/
noncomputable def request (q : PolyTimeFun Data Data) : PolyTimeFun Data (Bool × Data) :=
  (const true).pair (ap₂ treePair (ap₂ treePair sD (ap₂ treePair nD q)) (const Data.nil))

/-- An isolated role's query, as the query of the corresponding original player. -/
noncomputable def asPlayer (w : Player) : PolyTimeFun Data Data :=
  ap₂ treePair (treeHead.comp queryD)
    (ap₂ treePair (const (encode w)) (treeTail.comp (treeTail.comp queryD)))

/-- The untyped query, parsed: `(n, kind, w, j, u, y)`. -/
noncomputable def parsedQ : PolyTimeFun Data Parsed := parse.comp (ap₂ treePair nD queryD)

/-- **The oracle's answers**, read off the query alone: the marginal of the identity is the seed;
its first stage map is the identity and its later ones zero; its first factor space is everything
and its later ones nothing. -/
noncomputable def oracleBits : PolyTimeFun Data BitStr :=
  let k := pKind.comp parsedQ
  let j := pLevel.comp parsedQ
  let u := pU.comp parsedQ
  let y := pY.comp parsedQ
  let first := ap₂ SAT.ArrayProg.eqNat j (const 1)
  ite (ap₂ SAT.ArrayProg.eqNat k (const 1)) u
    (ite (ap₂ SAT.ArrayProg.eqNat k (const 2)) (ite first y ((map (const false)).comp y))
      (ite (ap₂ SAT.ArrayProg.eqNat k (const 3))
        (ite first ((map (const true)).comp u) ((map (const false)).comp u)) (const [])))

/-- **The router**: the dimension query and the isolated roles' queries go to the input sampler,
the oracle's are answered directly. -/
noncomputable def route : PolyTimeFun Data (Bool × Data) :=
  ite (ap₂ treeEq qD (const Data.nil)) (request (const (encode Sampler.Query.dimension)))
    (ite (ap₂ treeEq tagD (const (encode Role.alice))) (request (asPlayer .alice))
      (ite (ap₂ treeEq tagD (const (encode Role.bob))) (request (asPlayer .bob))
        ((const false).pair (encoded.comp oracleBits))))

/-- The answer of the call is the answer. -/
noncomputable def post : PolyTimeFun (Data × Data) Data := snd

/-- The core of the typed oracularized sampler. -/
noncomputable def core : Prog := Prog.routeOneCall route selfUniversal.univ post

theorem core_closed : core.WellScoped 1 :=
  Prog.routeOneCall_closed route selfUniversal.closed post

/-! ### The router on well-formed queries -/

variable (sp : Prog) (n : ℕ)

theorem route_dimension :
    route (.cons (encode sp) (encode (n, (TypedSampler.Query.dimension :
      TypedSampler.Query Role)))) =
      (true, .cons (.cons (encode sp) (encode (n, Sampler.Query.dimension))) .nil) := by
  simp [route, request, qD, sD, nD, encode_prod]

theorem route_alice (q : Sampler.Query) (hq : q ≠ .dimension) :
    route (.cons (encode sp) (encode (n, TypedSampler.Query.atType Role.alice q))) =
      (true, .cons (.cons (encode sp) (encode (n, q.withPlayer .alice))) .nil) := by
  cases q with
  | dimension => exact absurd rfl hq
  | marginal w j z => simp [route, request, asPlayer, qD, tagD, queryD, sD, nD, encode_prod]; rfl
  | linear w j u y => simp [route, request, asPlayer, qD, tagD, queryD, sD, nD, encode_prod]; rfl
  | factor w j u => simp [route, request, asPlayer, qD, tagD, queryD, sD, nD, encode_prod]; rfl


theorem route_bob (q : Sampler.Query) (hq : q ≠ .dimension) :
    route (.cons (encode sp) (encode (n, TypedSampler.Query.atType Role.bob q))) =
      (true, .cons (.cons (encode sp) (encode (n, q.withPlayer .bob))) .nil) := by
  cases q with
  | dimension => exact absurd rfl hq
  | marginal w j z => simp [route, request, asPlayer, qD, tagD, queryD, sD, nD, encode_prod]; rfl
  | linear w j u y => simp [route, request, asPlayer, qD, tagD, queryD, sD, nD, encode_prod]; rfl
  | factor w j u => simp [route, request, asPlayer, qD, tagD, queryD, sD, nD, encode_prod]; rfl

/-- The oracle's answer to an untyped query, as the core computes it. -/
def oracleAnswer : Sampler.Query → BitStr
  | .dimension => []
  | .marginal _ _ z => z
  | .linear _ j _ y => if j = 1 then y else y.map fun _ => false
  | .factor _ j u => if j = 1 then u.map fun _ => true else u.map fun _ => false

theorem parsedQ_apply (d : Data) (q : Sampler.Query) :
    parsedQ (.cons (encode sp) (.cons (encode n) (.cons d (encode q)))) =
      (encode n, q.toTuple.1, q.toTuple.2.1.toBool, q.toTuple.2.2.1, q.toTuple.2.2.2.1,
        q.toTuple.2.2.2.2) := by
  simp only [parsedQ, comp_apply, ap₂_apply, treePair_apply, nD, queryD, qD, treeHead_cons,
    treeTail_cons]
  exact parse_query n q

theorem route_oracle (q : Sampler.Query) :
    route (.cons (encode sp) (encode (n, TypedSampler.Query.atType Role.oracle q))) =
      (false, encode (oracleAnswer q)) := by
  have hq := parsedQ_apply sp n Data.nil q
  simp only [encode_prod, encode_typedQuery_atType, encode_role_oracle]
  cases q with
  | dimension =>
    simp [route, qD, tagD, oracleBits, hq, pKind, pLevel, pU, pY, oracleAnswer,
      encode_role_alice, encode_role_bob, Sampler.Query.toTuple]
  | marginal w j z =>
    simp [route, qD, tagD, oracleBits, hq, pKind, pLevel, pU, pY, oracleAnswer,
      encode_role_alice, encode_role_bob, Sampler.Query.toTuple]
  | linear w j u y =>
    by_cases hj : j = 1
    · subst hj
      simp [route, qD, tagD, oracleBits, hq, pKind, pLevel, pU, pY, oracleAnswer,
        encode_role_alice, encode_role_bob, Sampler.Query.toTuple]
    · simp [route, qD, tagD, oracleBits, hq, pKind, pLevel, pU, pY, oracleAnswer,
        encode_role_alice, encode_role_bob, Sampler.Query.toTuple, hj]
  | factor w j u =>
    by_cases hj : j = 1
    · subst hj
      simp [route, qD, tagD, oracleBits, hq, pKind, pLevel, pU, pY, oracleAnswer,
        encode_role_alice, encode_role_bob, Sampler.Query.toTuple]
    · simp [route, qD, tagD, oracleBits, hq, pKind, pLevel, pU, pY, oracleAnswer,
        encode_role_alice, encode_role_bob, Sampler.Query.toTuple, hj]

/-- Every call the router makes keeps the hardcoded program and the index. -/
theorem route_call_shape (sD' nD' qd' payload : Data)
    (h : route (.cons sD' (.cons nD' qd')) = (true, payload)) :
    ∃ q', payload = .cons (.cons sD' (.cons nD' q')) .nil := by
  simp only [route, PolyTimeFun.ite_apply, request, pair_apply, const_apply, ap₂_apply,
    treePair_apply, sD, nD, comp_apply, treeHead_cons, treeTail_cons, treeEq_apply] at h
  by_cases h1 : qD (.cons sD' (.cons nD' qd')) = .nil
  · simp only [h1, decide_true, if_true] at h
    exact ⟨_, (Prod.mk.inj h).2.symm⟩
  · simp only [h1, decide_false, Bool.false_eq_true, if_false] at h
    by_cases h2 : tagD (.cons sD' (.cons nD' qd')) = encode Role.alice
    · simp only [h2, decide_true, if_true] at h
      exact ⟨_, (Prod.mk.inj h).2.symm⟩
    · simp only [h2, decide_false, Bool.false_eq_true, if_false] at h
      by_cases h3 : tagD (.cons sD' (.cons nD' qd')) = encode Role.bob
      · simp only [h3, decide_true, if_true] at h
        exact ⟨_, (Prod.mk.inj h).2.symm⟩
      · simp only [h3, decide_false, Bool.false_eq_true, if_false] at h
        exact absurd (Prod.mk.inj h).1 (by decide)

/-! ## The typed sampler -/

/-- The program of the typed oracularized sampler on the input sampler's program `sp`. -/
noncomputable def prog (sp : Prog) : Prog := hardcode core (encode sp)

theorem prog_closed (sp : Prog) : (prog sp).WellScoped 1 := hardcode_wellScoped core_closed _

variable {ℓ : ℕ} (S : Sampler (ℓ + 1))

/-- A forwarded query is answered by the input sampler, through the universal machine. -/
theorem prog_runs_forward (x : Data) (q : Sampler.Query) (r : Data) (t : ℕ)
    (hroute : route (.cons (encode S.prog) x) =
      (true, .cons (.cons (encode S.prog) (encode (n, q))) .nil))
    (hS : S.prog.Runs (encode (n, q)) r t) : ∃ t', (prog S.prog).Runs x r t' := by
  obtain ⟨tu, -, hu⟩ := selfUniversal.time_le S.prog (encode (n, q)) r t hS
  obtain ⟨tc, hc⟩ := Prog.routeOneCall_indirect route selfUniversal.closed post _ _ .nil r tu
    hroute hu
  exact ⟨_, hardcode_time core_closed hc⟩

/-- An oracle query is answered directly. -/
theorem prog_runs_oracle (q : Sampler.Query) :
    ∃ t, (prog S.prog).Runs (encode (n, TypedSampler.Query.atType Role.oracle q))
      (encode (oracleAnswer q)) t := by
  obtain ⟨tc, hc⟩ := Prog.routeOneCall_direct route selfUniversal.univ post _ _
    (route_oracle S.prog n q)
  exact ⟨_, hardcode_time core_closed hc⟩

end OracleSampler

open OracleSampler CL

variable {ℓ : ℕ} (S : Sampler (ℓ + 1))

/-- **The typed oracularized sampler** (the sampler of `sec:orac-def`): the typed CL functions
are the identity for the oracle and the input sampler's own for the isolated players, the same
for both players; the program answers an isolated role's query as the input sampler answers the
corresponding original player's, and an oracle query directly. It depends on the input sampler
alone. -/
noncomputable def oracleSampler : TypedSampler (ℓ + 1) Role where
  prog := OracleSampler.prog S.prog
  closed := prog_closed S.prog
  dim := S.dim
  cl n _ t := roleFamily (S.cl n) t
  cl_exactlyOn n _ t := exactlyOn_roleFamily (S.cl_exactlyOn n) t
  runs_dimension n := by
    obtain ⟨t, h⟩ := S.runs_dimension n
    exact prog_runs_forward n S _ _ _ t (route_dimension S.prog n) h
  runs_marginal n w t j z hj hℓ hz := by
    cases t with
    | oracle =>
      have h : toBits (((roleFamily (S.cl n) Role.oracle).truncate j).eval (ofBits (S.dim n) z))
          = oracleAnswer (.marginal w j z) := by
        simp only [roleFamily, CLFun.eval_truncate_ident _ _ hj, toBits_ofBits hz, oracleAnswer]
      rw [h]
      exact prog_runs_oracle n S _
    | alice =>
      obtain ⟨t, h⟩ := S.runs_marginal n .alice j z hj hℓ hz
      exact prog_runs_forward n S _ _ _ t (route_alice S.prog n (.marginal w j z) (by simp)) h
    | bob =>
      obtain ⟨t, h⟩ := S.runs_marginal n .bob j z hj hℓ hz
      exact prog_runs_forward n S _ _ _ t (route_bob S.prog n (.marginal w j z) (by simp)) h
  runs_linear n w t j u y hj hℓ hu hy := by
    cases t with
    | oracle =>
      have h : toBits ((roleFamily (S.cl n) Role.oracle).mapOfPrefix (j - 1)
            (ofBits (S.dim n) u) (ofBits (S.dim n) y)) = oracleAnswer (.linear w j u y) := by
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        cases k with
        | zero =>
          simp only [roleFamily, Nat.add_sub_cancel, CLFun.mapOfPrefix_ident_zero, oracleAnswer,
            if_true]
          have : proj (Finset.univ : Finset (Fin (S.dim n))) (ofBits (S.dim n) y)
              = ofBits (S.dim n) y := by funext i; simp
          rw [this, toBits_ofBits hy]
        | succ k =>
          simp only [roleFamily, Nat.add_sub_cancel, CLFun.mapOfPrefix_ident_succ,
            LinearMap.zero_apply, oracleAnswer, show k + 1 + 1 ≠ 1 by omega, if_false,
            toBits_zero', List.map_const', hy]
      rw [h]
      exact prog_runs_oracle n S _
    | alice =>
      obtain ⟨t, h⟩ := S.runs_linear n .alice j u y hj hℓ hu hy
      exact prog_runs_forward n S _ _ _ t (route_alice S.prog n (.linear w j u y) (by simp)) h
    | bob =>
      obtain ⟨t, h⟩ := S.runs_linear n .bob j u y hj hℓ hu hy
      exact prog_runs_forward n S _ _ _ t (route_bob S.prog n (.linear w j u y) (by simp)) h
  runs_factor n w t j u hj hℓ hu := by
    cases t with
    | oracle =>
      have hlen : u.length = S.dim n := by
        obtain ⟨x, rfl⟩ := hu
        exact length_toBits _
      have h : indicatorBits ((roleFamily (S.cl n) Role.oracle).factorOfPrefix (j - 1)
            (ofBits (S.dim n) u)) = oracleAnswer (.factor w j u) := by
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        cases k with
        | zero =>
          simp only [roleFamily, Nat.add_sub_cancel, CLFun.factorOfPrefix_ident_zero,
            oracleAnswer, if_true, indicatorBits_univ_eq, List.map_const', hlen]
        | succ k =>
          simp only [roleFamily, Nat.add_sub_cancel, CLFun.factorOfPrefix_ident_succ,
            oracleAnswer, show k + 1 + 1 ≠ 1 by omega, if_false, indicatorBits_empty_eq,
            List.map_const', hlen]
      rw [h]
      exact prog_runs_oracle n S _
    | alice =>
      obtain ⟨t, h⟩ := S.runs_factor n .alice j u hj hℓ hu
      exact prog_runs_forward n S _ _ _ t (route_alice S.prog n (.factor w j u) (by simp)) h
    | bob =>
      obtain ⟨t, h⟩ := S.runs_factor n .bob j u hj hℓ hu
      exact prog_runs_forward n S _ _ _ t (route_bob S.prog n (.factor w j u) (by simp)) h
  halts n d := by
    have hcore : Halts core (.cons (encode S.prog) (.cons (encode n) d)) := by
      cases h : route (.cons (encode S.prog) (.cons (encode n) d)) with
      | mk call payload =>
        cases call with
        | false =>
          obtain ⟨t, hr⟩ := Prog.routeOneCall_direct route selfUniversal.univ post _ payload h
          exact ⟨payload, t, hr⟩
        | true =>
          obtain ⟨q', rfl⟩ := route_call_shape _ _ _ _ h
          obtain ⟨r, t, hr⟩ := S.halts n q'
          obtain ⟨tu, -, hu⟩ := selfUniversal.time_le S.prog _ r t hr
          obtain ⟨tc, hc⟩ := Prog.routeOneCall_indirect route selfUniversal.closed post _ _ .nil
            r tu h hu
          exact ⟨_, tc, hc⟩
    obtain ⟨r, t, hr⟩ := hcore
    exact ⟨r, _, hardcode_time core_closed hr⟩

@[simp] theorem oracleSampler_dim (n : ℕ) : (oracleSampler S).dim n = S.dim n := rfl

@[simp] theorem oracleSampler_cl (n : ℕ) (w : Player) (t : Role) :
    (oracleSampler S).cl n w t = roleFamily (S.cl n) t := rfl


/-! ## The running time -/

namespace OracleSampler

open Repeat

theorem size_treeHead_le (e : Data) : (treeHead e).size ≤ e.size := by
  cases e with
  | nil => exact le_refl _
  | cons a b => simp only [treeHead_cons, Data.size_cons]; omega

theorem size_treeTail_le (e : Data) : (treeTail e).size ≤ e.size := by
  cases e with
  | nil => exact le_refl _
  | cons a b => simp only [treeTail_cons, Data.size_cons]; omega

/-- **A forwarded query is at most twice the typed query**, plus a constant: it is the
dimension query, or the typed query's own fields with the player replaced. -/
theorem size_call_le (sD' nD' d q' : Data)
    (h : route (.cons sD' (.cons nD' d)) = (true, .cons (.cons sD' (.cons nD' q')) .nil)) :
    q'.size ≤ 2 * d.size + 9 := by
  have hq : ∀ w : Player, ((asPlayer w) (.cons sD' (.cons nD' d))).size ≤ 2 * d.size + 9 := by
    intro w
    have hw : (encode w : Data).size ≤ 3 := by cases w <;> decide
    have h1 := size_treeHead_le (treeTail d)
    have h2 := size_treeTail_le (treeTail (treeTail d))
    have h3 := size_treeTail_le (treeTail d)
    have h4 := size_treeTail_le d
    simp only [asPlayer, ap₂_apply, treePair_apply, comp_apply, const_apply, queryD, qD,
      treeTail_cons, Data.size_cons]
    omega
  simp only [route, PolyTimeFun.ite_apply, request, pair_apply, const_apply, ap₂_apply,
    treePair_apply, sD, nD, comp_apply, treeHead_cons, treeTail_cons, treeEq_apply] at h
  by_cases h1 : qD (.cons sD' (.cons nD' d)) = .nil
  · simp only [h1, decide_true, if_true] at h
    have := (Data.cons.inj (Data.cons.inj (Data.cons.inj (Prod.mk.inj h).2).1).2).2
    rw [← this]
    have h9 : (encode Sampler.Query.dimension : Data).size = 9 := rfl
    rw [h9]
    omega
  · simp only [h1, decide_false, Bool.false_eq_true, if_false] at h
    by_cases h2 : tagD (.cons sD' (.cons nD' d)) = encode Role.alice
    · simp only [h2, decide_true, if_true] at h
      have := (Data.cons.inj (Data.cons.inj (Data.cons.inj (Prod.mk.inj h).2).1).2).2
      rw [← this]
      exact hq .alice
    · simp only [h2, decide_false, Bool.false_eq_true, if_false] at h
      by_cases h3 : tagD (.cons sD' (.cons nD' d)) = encode Role.bob
      · simp only [h3, decide_true, if_true] at h
        have := (Data.cons.inj (Data.cons.inj (Data.cons.inj (Prod.mk.inj h).2).1).2).2
        rw [← this]
        exact hq .bob
      · simp only [h3, decide_false, Bool.false_eq_true, if_false] at h
        exact absurd (Prod.mk.inj h).1 (by decide)

/-- The explicit cost of the core on an input of size `xs`, at the input sampler's coefficient
`B` and degree `k`, with `X` one more than the size of the typed query. -/
noncomputable def coreCost (xs B k X : ℕ) : ℕ :=
  let Rt := route.timeBound.eval xs
  let tU := selfUniversal.bound.eval (xs + Rt + B * X ^ (5 * k))
  5 * Rt + 2 * tU + post.timeBound.eval (tU + 2) + 25

variable {ℓ : ℕ} (S : Sampler (ℓ + 1))

/-- **The core halts within `coreCost`** on every input of the typed sampler, well formed or
not: the router, at most one call to the input sampler through the universal machine, and the
postprocessing. -/
theorem core_runs_within (n : ℕ) {B k : ℕ} (hS : S.TimeBoundAt n B k) (d : Data) :
    ∃ r t, t ≤ coreCost (Data.cons (encode S.prog) (.cons (encode n) d)).size B k (d.size + 1) ∧
      core.Runs (.cons (encode S.prog) (.cons (encode n) d)) r t := by
  set x : Data := .cons (encode S.prog) (.cons (encode n) d) with hx
  have hRt := route.esize_apply_le x
  have hd1 : 1 ≤ d.size := Data.size_pos d
  cases h : route x with
  | mk call payload =>
    cases call with
    | false =>
      obtain ⟨t, ht, hr⟩ := Prog.routeOneCall_direct_cost route selfUniversal.univ post x payload h
      refine ⟨payload, t, ?_, hr⟩
      rw [h] at hRt
      simp only [esize_prod, esize_false, esize_data] at hRt ht
      simp only [coreCost]
      omega
    | true =>
      obtain ⟨q', rfl⟩ := route_call_shape _ _ _ _ h
      have hq := size_call_le _ _ _ _ h
      obtain ⟨r, tS, htS, hSr⟩ := hS q'
      obtain ⟨tU, htU, hU⟩ := selfUniversal.time_le S.prog _ r tS hSr
      obtain ⟨t, ht, hr⟩ := Prog.routeOneCall_indirect_cost route selfUniversal.closed post x _
        .nil r tU h hU
      refine ⟨_, t, ?_, hr⟩
      rw [h] at hRt
      simp only [esize_prod, esize_true, esize_data, Data.size_cons] at hRt ht
      have hr_le : r.size ≤ tU := hU.size_le
      -- the input sampler's time on the forwarded query, at degree `5k`
      have hX : 2 ≤ d.size + 1 := by omega
      have hpow : (q'.size + 1) ^ k ≤ (d.size + 1) ^ (5 * k) := by
        rw [pow_mul]
        refine Nat.pow_le_pow_left ?_ k
        have h16 : 16 ≤ (d.size + 1) ^ 4 := by
          calc 16 = 2 ^ 4 := rfl
            _ ≤ (d.size + 1) ^ 4 := Nat.pow_le_pow_left hX 4
        nlinarith
      have htS' : tS ≤ B * (d.size + 1) ^ (5 * k) := htS.trans (Nat.mul_le_mul_left B hpow)
      have hes : esize S.prog = (encode S.prog : Data).size := rfl
      have hsz : esize S.prog + (Data.cons (encode n) q').size + tS ≤
          x.size + route.timeBound.eval x.size + B * (d.size + 1) ^ (5 * k) := by
        simp only [Data.size_cons] at hRt ⊢
        omega
      have htU' := htU.trans (polynomial_eval_mono _ hsz)
      have hpost := polynomial_eval_mono post.timeBound
        (show Data.nil.size + r.size + 1 ≤ tU + 2 by simp only [Data.size_nil]; omega)
      have hpost2 := polynomial_eval_mono post.timeBound (show tU + 2 ≤
        selfUniversal.bound.eval (x.size + route.timeBound.eval x.size +
          B * (d.size + 1) ^ (5 * k)) + 2 by omega)
      simp only [coreCost]
      omega

/-- **The running time of the typed oracularized sampler**: constants `c, m, e` uniform in
everything such that, whenever `W` dominates the input sampler's coefficient, its description
length and the index, and the input sampler runs within `B (|d| + 1)^k` at `n`, the typed
sampler runs within `c (W + 1)^m (|d| + 1)^{e (k + 1)}`. A forwarded query is at most a constant
factor larger than the typed query, and since `|d| + 1 ≥ 2` that factor is absorbed into the
degree, so no term exponential in `k` enters the coefficient. -/
theorem oracleSampler_timeBound : ∃ c m e, ∀ {ℓ : ℕ} (S : Sampler (ℓ + 1)) (n B k W : ℕ),
    B ≤ W → esize S.prog ≤ W → n ≤ W → S.TimeBoundAt n B k →
    (oracleSampler S).TimeBoundAt n (c * (W + 1) ^ m) (e * (k + 1)) := by
  -- the three polynomials, at dominated arguments
  have dom_poly : ∀ (Q : Polynomial ℕ) (cy my ey : ℕ), ∃ c m e, ∀ (W X K : ℕ) {y : ℕ}, 1 ≤ X →
      1 ≤ y → Dom W X K cy my ey y → Dom W X K c m e (Q.eval y) := fun Q cy my ey =>
    ⟨_, _, _, fun W X K {y} _ hy h =>
      ((Dom.const _).mul (h.pow Q.natDegree)).of_le (polynomial_eval_le_sum_coeff_mul_pow Q hy)⟩
  -- the size of the core's input
  have dom_xs : ∃ c m e, ∀ (W X K : ℕ) {p n D : ℕ}, 1 ≤ X → p ≤ W → n ≤ W → D + 1 = X →
      Dom W X K c m e (p + esize n + D + 2) := ⟨_, _, _, fun W X K {p n D} hX hp hn hD => by
    subst hD
    exact (((Dom.ofLeW hp).add hX (dom_esize hn)).add hX (Dom.ofLeX hX (by omega))).add hX
      (Dom.const 2)⟩
  obtain ⟨cx, mx, ex, hxs⟩ := dom_xs
  obtain ⟨cR, mR, eR, hR⟩ := dom_poly route.timeBound cx mx ex
  -- the argument of the universal machine's bound
  have dom_uarg : ∃ c m e, ∀ (W X K : ℕ) {xs B : ℕ}, 1 ≤ X → 1 ≤ xs → B ≤ W →
      Dom W X K cx mx ex xs → Dom W X K c m e (xs + route.timeBound.eval xs + B * X ^ (5 * K)) :=
    ⟨_, _, _, fun W X K {xs B} hX hxs1 hB h => by
      have hp : Dom W X K 1 0 5 (X ^ (5 * K)) := by
        have := (Dom.powK (W := W) (K := K) hX).pow 5
        simpa [pow_mul, mul_comm] using this
      exact (h.add hX (hR W X K hX hxs1 h)).add hX ((Dom.ofLeW hB).mul hp)⟩
  obtain ⟨cA, mA, eA, hA⟩ := dom_uarg
  obtain ⟨cU', mU', eU', hU⟩ := dom_poly selfUniversal.bound cA mA eA
  have dom_tU2 : ∃ c m e, ∀ (W X K : ℕ) {y : ℕ}, 1 ≤ X → Dom W X K cU' mU' eU' y →
      Dom W X K c m e (y + 2) := ⟨_, _, _, fun W X K {y} hX h => h.add hX (Dom.const 2)⟩
  obtain ⟨c2, m2, e2, h2⟩ := dom_tU2
  obtain ⟨cP, mP, eP, hP⟩ := dom_poly post.timeBound c2 m2 e2
  exact ⟨_, _, _, fun {ℓ} S n B k W hB hsp hn hS d => by
    obtain ⟨r, t, ht, run⟩ := core_runs_within S n hS d
    refine ⟨r, _, ?_, hardcode_time core_closed run⟩
    have hX : 1 ≤ d.size + 1 := by omega
    have hxsz : (Data.cons (encode S.prog) (.cons (encode n) d)).size =
        esize S.prog + esize n + d.size + 2 := by
      simp only [Data.size_cons, esize]
      omega
    have hx := hxs W (d.size + 1) k hX hsp hn rfl
    rw [← hxsz] at hx
    have hx1 : 1 ≤ (Data.cons (encode S.prog) (.cons (encode n) d)).size := Data.size_pos _
    have hRt := hR W (d.size + 1) k hX hx1 hx
    have hua := hA W (d.size + 1) k hX hx1 hB hx
    have hu := hU W (d.size + 1) k hX (by omega) hua
    have hp := hP W (d.size + 1) k hX (by omega) (h2 W (d.size + 1) k hX hu)
    have hcore : Dom W (d.size + 1) k _ _ _
        (coreCost (Data.cons (encode S.prog) (.cons (encode n) d)).size B k (d.size + 1)) :=
      ((((Dom.const 5).mul hRt).add hX ((Dom.const 2).mul hu)).add hX hp).add hX (Dom.const 25)
    have hsz1 : (encode S.prog : Data).size ≤ W := hsp
    have hin : (Data.cons (encode n) d).size = esize n + d.size + 1 := by
      simp only [Data.size_cons, esize]
    have htot := (((hcore.add hX (Dom.ofLeW hsz1)).add hX
      (((dom_esize hn).add hX (Dom.ofLeX hX (le_refl _))).add hX (Dom.const 1))).add hX
      (Dom.const 3))
    refine le_trans ?_ htot.le
    rw [hin]
    omega⟩

/-- **The program is a polynomial-time function of the input sampler's program**: the s-m-n map
at the fixed core. -/
noncomputable def samplerProgFun : PolyTimeFun Prog Prog :=
  (PolyTimeFun.smn Prog).comp ((PolyTimeFun.const core).pair (PolyTimeFun.id Prog))

theorem samplerProgFun_apply (sp : Prog) : samplerProgFun sp = prog sp := rfl

end OracleSampler

end MIPRE

end

/- MIPRE.Foundations.Introspection.Clock -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The actual growing introspection clock

The closed clock program writes the exact repaired introspection budget in
unary. Hardwiring the binary parameter has linear description overhead, and
the compiler itself is an actual polynomial-time ambient program.
-/

noncomputable section

namespace MIPRE.Introspection

open Cost Cost.PolyTimeFun ClockArithmetic

/-- The executable polynomial-exponent clock, with the parameter stored in binary. -/
def growingClock (k lam : ℕ) : CL.Detyping.ClockProgram where
  budget := ansBound k lam
  prog := hardcode (uniformProg k) (encode lam)
  closed := hardcode_wellScoped (uniformProg_closed k) _
  runs n := by
    obtain ⟨time, _, hr⟩ := uniformProg_runs k lam n
    exact ⟨_, hardcode_time (uniformProg_closed k) hr⟩

theorem growingClock_budget (k lam n : ℕ) :
    (growingClock k lam).budget n = ansBound k lam n := rfl

theorem growingClock_runs (k lam n : ℕ) :
    ∃ time ≤ uniformCost k lam n + esize lam + esize n + 3,
      (growingClock k lam).prog.Runs (encode n) (.ofNat (ansBound k lam n)) time := by
  obtain ⟨time, ht, hr⟩ := uniformProg_runs k lam n
  refine ⟨_, ?_, hardcode_time (uniformProg_closed k) hr⟩
  change time + esize lam + esize n + 3 ≤ _
  omega

theorem growingClock_haltsWithin (k lam n : ℕ) :
    HaltsWithin (growingClock k lam).prog (encode n)
      (uniformCost k lam n + esize lam + esize n + 3) := by
  obtain ⟨time, ht, hr⟩ := growingClock_runs k lam n
  exact ⟨_, time, ht, hr⟩

/-- No unary parameter or budget is embedded in the program description. -/
theorem growingClock_size (k lam : ℕ) :
    esize (growingClock k lam).prog = esize (uniformProg k) + esize lam + 35 :=
  hardcode_size _ _

/-- The actual uniform compiler for the parameterized clocks. -/
def growingClockCompiler (k : ℕ) : PolyTimeFun ℕ Prog :=
  (smn ℕ).comp ((const (uniformProg k)).pair (PolyTimeFun.id ℕ))

theorem growingClockCompiler_apply (k lam : ℕ) :
    growingClockCompiler k lam = (growingClock k lam).prog := rfl

/-- Compiler execution takes polynomial time in the binary parameter length. -/
theorem growingClockCompiler_runs (k lam : ℕ) :
    ∃ time ≤ (growingClockCompiler k).timeBound.eval (esize lam),
      (growingClockCompiler k).code.Runs (encode lam) (encode (growingClock k lam).prog) time :=
  (growingClockCompiler k).computes lam

end MIPRE.Introspection

end
end


