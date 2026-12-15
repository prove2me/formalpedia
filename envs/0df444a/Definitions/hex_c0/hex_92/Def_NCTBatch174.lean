-- Prove2me | Definitions.hex_c0.hex_92.Def_NCTBatch174
-- name    : NCTBatch174
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:36:17.488351+00:00
-- url     : https://prove2.me/theorems/c0921a82-6d0e-574e-9381-9a57fe0b4bf5
-- title:
--   Verifier time bounds expressed by powers
-- statement:
--   The time estimates of the separate routines admit a common bound by a power of a monomial in the parameters. This form is used when the compression stages are composed.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/AdaptiveDilationTransport.lean
--   Companion modules in the same revision include MIPRE.Foundations.Pipeline.PowDomRun, MIPRE.Foundations.Introspection.StrategyReplacement, MIPRE.Foundations.Introspection.ConditionalNormalizerTests, MIPRE.Foundations.Introspection.SourcePadding, MIPRE.Foundations.Introspection.PauliAuxEstimates.

import Definitions.hex_df.hex_11.Def_NCTBatch085
import Definitions.hex_d9.hex_2a.Def_NCTBatch129
import Definitions.hex_0b.hex_39.Def_NCTSof11
import Definitions.hex_5e.hex_bd.Def_NCTBatch159
import Definitions.hex_d7.hex_8e.Def_NCTBatch143
import Definitions.hex_44.hex_a4.Def_NCTBatch157
import Definitions.hex_05.hex_85.Def_NCTBatch106
import Definitions.hex_60.hex_50.Def_NCTBatch067
import Definitions.hex_94.hex_2d.Def_NCTBatch125
import Definitions.hex_1f.hex_92.Def_NCTBatch161
import Definitions.hex_06.hex_b2.Def_NCTBatch038
import Definitions.hex_3f.hex_38.Def_NCTBatch047
import Definitions.hex_aa.hex_c7.Def_NCTBatch115
import Definitions.hex_bc.hex_5f.Def_NCTBatch145

/- MIPRE.Foundations.Pipeline.PowDomRun -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Runs within a powered monomial

`PRuns W X K c m e p x r`: the program `p` runs from `x` to `r` at a cost below
`(c (W + 1)^m X^e)^{K + 1}` (`MIPRE.Pipeline.PDom`). The combinators follow the program
constructors the pipeline's routines are built from — a polynomial-time function's code
(`ptf`), sequencing (`seq`), a stage keeping a context (`stage`), hardcoding (`hardcode`), the
universal machine (`univ`), and the two unary loops (`toUnary`, `pow`) — and each returns its
constants from those of its arguments, so that a chain of them has constants uniform in `W`, `X`,
`K` and the data.

The explicit running times of the unary loops are `toUnaryProg_time` and `powProg_time`: they are
polynomial in the *values* involved.
-/

namespace MIPRE.Pipeline

open Cost Cost.PolyTimeFun CL.Detyping.Program LowDegree.DegreeArithmetic

/-! ## The unary loops -/

theorem esize_nat_le_four (x : ℕ) : esize x ≤ 4 * x + 1 :=
  (esize_nat_le x).trans (by have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := x)); omega)

theorem sum_range_le_mul {N B : ℕ} {f : ℕ → ℕ} (h : ∀ i ≤ N, f i ≤ B) :
    ∑ i ∈ Finset.range (N + 1), f i ≤ (N + 1) * B := by
  calc ∑ i ∈ Finset.range (N + 1), f i ≤ ∑ _i ∈ Finset.range (N + 1), B :=
        Finset.sum_le_sum fun i hi => h i (by simp at hi; omega)
    _ = (N + 1) * B := by simp

/-- The initialization of `toUnaryProg`. -/
noncomputable abbrev toUnaryInit : PolyTimeFun Data Data :=
  encoded.comp ((readNat).pair (const ([] : Unary)))

/-- **The running time of `toUnaryProg`**, polynomial in the value `x`. -/
theorem toUnaryProg_time (x : ℕ) :
    ∃ t ≤ toUnaryInit.timeBound.eval (4 * x + 1) +
        (x + 1) * (toUnaryStep.timeBound.eval (4 * x + 3) + 1) + 1,
      toUnaryProg.Runs (encode x) (encode (unary x)) t := by
  obtain ⟨t₀, ht₀, h₀⟩ := toUnaryInit.computes (encode x)
  have hi : toUnaryInit (encode x) = encode (x, ([] : Unary)) := by simp [readNat_encode]
  rw [hi] at h₀
  obtain ⟨t, ht, hrun⟩ := whileProg_runs toUnaryStep x (fun i => encode (x - i, unary i))
    (encode (unary x)) (fun i hi => by
      obtain ⟨y, hy⟩ : ∃ y, x - i = y + 1 := ⟨x - i - 1, by omega⟩
      rw [hy, toUnaryStep_succ, show x - (i + 1) = y by omega]
      simp [unary, List.replicate_succ])
    (by simp only [Nat.sub_self, toUnaryStep_zero])
  refine ⟨_, ?_, seqProg_runs (whileProg_closed _) h₀ (by simpa [unary] using hrun)⟩
  have h1 : t₀ ≤ toUnaryInit.timeBound.eval (4 * x + 1) :=
    ht₀.trans (polynomial_eval_mono _ (esize_nat_le_four x))
  have h2 : t ≤ (x + 1) * (toUnaryStep.timeBound.eval (4 * x + 3) + 1) := by
    refine ht.trans (sum_range_le_mul fun i hi => Nat.add_le_add_right
      (polynomial_eval_mono _ ?_) 1)
    have := esize_nat_le_four (x - i)
    simp only [encode_prod, Data.size_cons]
    change esize (x - i) + esize (unary i) + 1 ≤ _
    rw [esize_unary]
    omega
  omega

/-- The initialization of `powProg`. -/
noncomputable abbrev powInit : PolyTimeFun Data Data :=
  encoded.comp ((readNat.comp treeTail).pair ((const (unary 1)).pair (readUnary.comp treeHead)))

/-- **The running time of `powProg`**, polynomial in `e`, `|b|` and `|b|^e`. -/
theorem powProg_time (b : Unary) (e : ℕ) (hb : 1 ≤ b.length) :
    ∃ t ≤ powInit.timeBound.eval (2 * b.length + 4 * e + 3) +
        (e + 1) * (powStep.timeBound.eval (4 * e + 2 * b.length ^ e + 2 * b.length + 5) + 1) + 1,
      powProg.Runs (encode (b, e)) (encode (unary (b.length ^ e))) t := by
  obtain ⟨t₀, ht₀, h₀⟩ := powInit.computes (encode (b, e))
  have hi : powInit (encode (b, e)) = encode (e, unary 1, b) := by
    simp [encode_prod, readNat_encode]
  rw [hi] at h₀
  obtain ⟨t, ht, hrun⟩ := whileProg_runs powStep e
    (fun i => encode (e - i, unary (b.length ^ i), b)) (encode (unary (b.length ^ e)))
    (fun i hi => by
      obtain ⟨y, hy⟩ : ∃ y, e - i = y + 1 := ⟨e - i - 1, by omega⟩
      rw [hy, powStep_succ, show e - (i + 1) = y by omega, length_unary, pow_succ])
    (by simp only [Nat.sub_self, powStep_zero])
  refine ⟨_, ?_, seqProg_runs (whileProg_closed _) h₀ (by simpa using hrun)⟩
  have hbsz : esize b = 2 * b.length + 1 := esize_unary_list b
  have h1 : t₀ ≤ powInit.timeBound.eval (2 * b.length + 4 * e + 3) := by
    refine ht₀.trans (polynomial_eval_mono _ ?_)
    have := esize_nat_le_four e
    simp only [esize_data, encode_prod, Data.size_cons]
    change esize b + esize e + 1 ≤ _
    omega
  have h2 : t ≤ (e + 1) *
      (powStep.timeBound.eval (4 * e + 2 * b.length ^ e + 2 * b.length + 5) + 1) := by
    refine ht.trans (sum_range_le_mul fun i hi => Nat.add_le_add_right
      (polynomial_eval_mono _ ?_) 1)
    have := esize_nat_le_four (e - i)
    have hp : b.length ^ i ≤ b.length ^ e := Nat.pow_le_pow_right hb hi
    simp only [encode_prod, Data.size_cons]
    change esize (e - i) + (esize (unary (b.length ^ i)) + esize b + 1) + 1 ≤ _
    rw [esize_unary]
    omega
  omega

/-- The size of a hardcoded program. -/
theorem esize_hardcode (p : Prog) (d : Data) :
    esize (Cost.hardcode p d) = esize p + d.size + 35 := by
  simp only [Prog.esize_eq_size_toData, toData_hardcode, Data.size_cons, Data.size_nil,
    Data.size_ofNat]
  omega

/-! ## Sizes -/

/-- A pair of dominated data is dominated. -/
theorem PDom.consSize (c m e c' m' e' : ℕ) : ∃ C M E, ∀ {W X K : ℕ} (x r : Data), 1 ≤ X →
    PDom W X K c m e x.size → PDom W X K c' m' e' r.size → PDom W X K C M E (Data.cons x r).size :=
  ⟨_, _, _, fun x r hX hx hr => by
    simpa only [Data.size_cons] using (hx.add hX hr).add hX (PDom.const 1)⟩

/-- An index and a datum of size below `X`. -/
theorem PDom.indexInput : ∃ c m e, ∀ {W X K : ℕ} (n : ℕ) (d : Data), 1 ≤ X → n ≤ W →
    d.size + 1 ≤ X → PDom W X K c m e (Data.cons (encode n) d).size := by
  exact ⟨_, _, _, fun {W X K} n d hX hn hd => by
    have en := esize_nat_le_four n
    refine ((PDom.ofAffine (a := 4) (b := 2) (by omega : esize n + 1 ≤ 4 * W + 2)).add hX
      (PDom.ofLeX (by omega : d.size ≤ X))).of_le ?_
    simp only [Data.size_cons]
    change esize n + d.size + 1 ≤ _
    omega⟩

/-! ## Runs within a powered monomial -/

/-- `p` runs from `x` to `r` at a cost below `(c (W + 1)^m X^e)^{K + 1}`. -/
def PRuns (W X K c m e : ℕ) (p : Prog) (x r : Data) : Prop :=
  ∃ t, PDom W X K c m e t ∧ p.Runs x r t

namespace PRuns

variable {W X K : ℕ}

theorem size_le {c m e : ℕ} {p : Prog} {x r : Data} (h : PRuns W X K c m e p x r) :
    PDom W X K c m e r.size :=
  let ⟨_, ht, hr⟩ := h
  ht.of_le hr.size_le

theorem mono (hX : 1 ≤ X) {c m e c' m' e' : ℕ} {p : Prog} {x r : Data}
    (h : PRuns W X K c m e p x r) (hc : c ≤ c') (hm : m ≤ m') (he : e ≤ e') :
    PRuns W X K c' m' e' p x r :=
  let ⟨t, ht, hr⟩ := h
  ⟨t, ht.mono hX hc hm he, hr⟩

theorem seq (hX : 1 ≤ X) {c₁ m₁ e₁ c₂ m₂ e₂ : ℕ} {p q : Prog} (hq : q.WellScoped 1)
    {x y r : Data} (h₁ : PRuns W X K c₁ m₁ e₁ p x y) (h₂ : PRuns W X K c₂ m₂ e₂ q y r) :
    PRuns W X K (c₁ + c₂ + 2) (max (max m₁ m₂) 0) (max (max e₁ e₂) 0) (seqProg p q) x r :=
  let ⟨_, hs, hp⟩ := h₁
  let ⟨_, ht, hq'⟩ := h₂
  ⟨_, (hs.add hX ht).add hX (PDom.const 1), seqProg_runs hq hp hq'⟩

/-- **A polynomial-time function's code**, on an input of dominated size. -/
theorem ptf {α β : Type*} [SizedEncoding α] [SizedEncoding β] (f : PolyTimeFun α β)
    (c m e : ℕ) : ∃ C M E, ∀ {W X K : ℕ} (a : α), 1 ≤ X → PDom W X K c m e (esize a) →
      PRuns W X K C M E f.code (encode a) (encode (f a)) :=
  ⟨_, _, _, fun a hX ha => by
    obtain ⟨t, ht, hr⟩ := f.computes a
    exact ⟨t, (ha.poly hX f.timeBound).of_le ht, hr⟩⟩

/-- A polynomial-time function's value, of dominated size. -/
theorem ptf_size {α β : Type*} [SizedEncoding α] [SizedEncoding β] (f : PolyTimeFun α β)
    (c m e : ℕ) : ∃ C M E, ∀ {W X K : ℕ} (a : α), 1 ≤ X → PDom W X K c m e (esize a) →
      PDom W X K C M E (esize (f a)) :=
  ⟨_, _, _, fun a hX ha => (ha.poly hX f.timeBound).of_le (f.esize_apply_le a)⟩

/-- **A stage** keeping a context: `stageProg pre p post` on `x`, with `pre x = (a, ctx)`. -/
theorem stage (pre : PolyTimeFun Data Data) (post : PolyTimeFun (Data × Data) Data)
    (c m e c' m' e' : ℕ) : ∃ C M E, ∀ {W X K : ℕ} {p : Prog}, p.WellScoped 1 →
      ∀ (x a ctx r : Data), 1 ≤ X → pre x = .cons a ctx → PDom W X K c m e x.size →
      PRuns W X K c' m' e' p a r → PRuns W X K C M E (stageProg pre p post) x (post (ctx, r)) :=
  ⟨_, _, _, fun {W X K p} hp x a ctx r hX hpre hx hrun => by
    obtain ⟨t, ht, hr⟩ := hrun
    obtain ⟨t₀, ht₀, h₀⟩ := pre.computes x
    rw [encode_data, hpre] at h₀
    obtain ⟨t₁, ht₁, h₁⟩ := Prog.callWithContext_cost hp post a ctx r t hr
    have hP : PDom W X K _ _ _ (pre.timeBound.eval x.size) := hx.poly hX pre.timeBound
    have hsz : (Data.cons a ctx).size ≤ pre.timeBound.eval x.size := by
      have := pre.esize_apply_le x
      rw [hpre] at this
      simpa [esize_data] using this
    simp only [Data.size_cons] at hsz
    have hrs : r.size ≤ t := hr.size_le
    have hQ := ((hP.add hX ht).add hX (PDom.const 1)).poly hX post.timeBound
    refine ⟨_, ?_, seqProg_runs (Prog.callWithContext_closed hp post) h₀ h₁⟩
    have hpost : post.timeBound.eval (ctx.size + r.size + 1) ≤
        post.timeBound.eval (pre.timeBound.eval x.size + t + 1) :=
      polynomial_eval_mono _ (by omega)
    refine ((((((PDom.const 3).mul hP).add hX ((PDom.const 2).mul ht)).add hX hQ).add hX
      (PDom.const 13))).of_le ?_
    simp only [esize_data] at ht₀
    omega⟩

/-- **Hardcoding** a datum `d`. -/
theorem hardcode (hX : 1 ≤ X) {c m e c₁ m₁ e₁ c₂ m₂ e₂ : ℕ} {p : Prog} (hp : p.WellScoped 1)
    {d x r : Data} (h : PRuns W X K c m e p (.cons d x) r) (hd : PDom W X K c₁ m₁ e₁ d.size)
    (hx : PDom W X K c₂ m₂ e₂ x.size) :
    PRuns W X K (c + c₁ + c₂ + 4) (max (max (max m m₁) m₂) 0) (max (max (max e e₁) e₂) 0)
      (Cost.hardcode p d) x r :=
  let ⟨_, ht, hr⟩ := h
  ⟨_, ((ht.add hX hd).add hX hx).add hX (PDom.const 3), hardcode_time hp hr⟩

/-- **The universal machine**, simulating a run of dominated cost. -/
theorem univ (c m e : ℕ) : ∃ C M E, ∀ {W X K : ℕ} (q : Prog) (v r : Data) (t : ℕ), 1 ≤ X →
    q.Runs v r t → PDom W X K c m e (esize q + v.size + t) →
    PRuns W X K C M E selfUniversal.univ (.cons (encode q) v) r :=
  ⟨_, _, _, fun q v r t hX hr ht => by
    obtain ⟨t', ht', hu⟩ := selfUniversal.time_le q v r t hr
    exact ⟨t', (ht.poly hX selfUniversal.bound).of_le ht', hu⟩⟩

/-- **Writing a dominated number in unary.** -/
theorem toUnary (c m e : ℕ) : ∃ C M E, ∀ {W X K : ℕ} (x : ℕ), 1 ≤ X → PDom W X K c m e x →
    PRuns W X K C M E toUnaryProg (encode x) (encode (unary x)) :=
  ⟨_, _, _, fun x hX hx => by
    obtain ⟨t, ht, hr⟩ := toUnaryProg_time x
    refine ⟨t, ?_, hr⟩
    have h4 := ((PDom.const 4).mul hx).add hX (PDom.const 1)
    have h3 := ((PDom.const 4).mul hx).add hX (PDom.const 3)
    exact ((((h4.poly hX toUnaryInit.timeBound).add hX ((hx.add hX (PDom.const 1)).mul
      ((h3.poly hX toUnaryStep.timeBound).add hX (PDom.const 1)))).add hX
      (PDom.const 1))).of_le ht⟩

/-- **A unary power** `|b|^e`, all three of `|b|`, `e` and `|b|^e` dominated. -/
theorem pow (c m e : ℕ) : ∃ C M E, ∀ {W X K : ℕ} (b : Unary) (k : ℕ), 1 ≤ X → 1 ≤ b.length →
    PDom W X K c m e b.length → PDom W X K c m e k → PDom W X K c m e (b.length ^ k) →
    PRuns W X K C M E powProg (encode (b, k)) (encode (unary (b.length ^ k))) :=
  ⟨_, _, _, fun b k hX hb hL hk hLk => by
    obtain ⟨t, ht, hr⟩ := powProg_time b k hb
    refine ⟨t, ?_, hr⟩
    have hi := ((((PDom.const 2).mul hL).add hX ((PDom.const 4).mul hk)).add hX (PDom.const 3))
    have hs := (((((PDom.const 4).mul hk).add hX ((PDom.const 2).mul hLk)).add hX
      ((PDom.const 2).mul hL)).add hX (PDom.const 5))
    exact ((((hi.poly hX powInit.timeBound).add hX ((hk.add hX (PDom.const 1)).mul
      ((hs.poly hX powStep.timeBound).add hX (PDom.const 1)))).add hX
      (PDom.const 1))).of_le ht⟩

/-- **A routed call**: `routeOneCall route p post` on `x`, when the router calls `p` on `a` with the
context `ctx`. -/
theorem routeCall (route : PolyTimeFun Data (Bool × Data)) (post : PolyTimeFun (Data × Data) Data)
    (c m e c' m' e' : ℕ) : ∃ C M E, ∀ {W X K : ℕ} {p : Prog}, p.WellScoped 1 →
      ∀ (x a ctx r : Data), 1 ≤ X → route x = (true, .cons a ctx) → PDom W X K c m e x.size →
      PRuns W X K c' m' e' p a r → PRuns W X K C M E (Prog.routeOneCall route p post) x
        (post (ctx, r)) :=
  ⟨_, _, _, fun {W X K p} hp x a ctx r hX hroute hx hrun => by
    obtain ⟨t, ht, hr⟩ := hrun
    obtain ⟨t', ht', hr'⟩ := Prog.routeOneCall_indirect_cost route hp post x a ctx r t hroute hr
    have hR : PDom W X K _ _ _ (route.timeBound.eval x.size) := hx.poly hX route.timeBound
    have hsz := route.esize_apply_le x
    rw [hroute] at hsz
    simp only [esize_prod, esize_true, esize_data, Data.size_cons] at hsz
    have hrs : r.size ≤ t := hr.size_le
    have hQ := ((hR.add hX ht).add hX (PDom.const 1)).poly hX post.timeBound
    have hpost : post.timeBound.eval (ctx.size + r.size + 1) ≤
        post.timeBound.eval (route.timeBound.eval x.size + t + 1) :=
      polynomial_eval_mono _ (by omega)
    exact ⟨t', ((((PDom.const 7).mul hR).add hX ((PDom.const 2).mul ht)).add hX hQ).add hX
      (PDom.const 18) |>.of_le (by omega), hr'⟩⟩

/-- **A direct answer** of a router. -/
theorem routeDirect (route : PolyTimeFun Data (Bool × Data)) (post : PolyTimeFun (Data × Data) Data)
    (c m e : ℕ) : ∃ C M E, ∀ {W X K : ℕ} (p : Prog) (x r : Data), 1 ≤ X → route x = (false, r) →
      PDom W X K c m e x.size → PRuns W X K C M E (Prog.routeOneCall route p post) x r :=
  ⟨_, _, _, fun {W X K} p x r hX hroute hx => by
    obtain ⟨t, ht, hr⟩ := Prog.routeOneCall_direct_cost route p post x r hroute
    have hR : PDom W X K _ _ _ (route.timeBound.eval x.size) := hx.poly hX route.timeBound
    have hsz := route.esize_apply_le x
    rw [hroute] at hsz
    simp only [esize_prod, esize_false, esize_data] at hsz
    exact ⟨t, (((PDom.const 2).mul hR).add hX (PDom.const 4)).of_le (by omega), hr⟩⟩

end PRuns

end MIPRE.Pipeline

end

/- MIPRE.Foundations.Introspection.StrategyReplacement -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-! # Replacing one measurement on a common ancillary extension

The new family is a function of the actual question. The selected question
uses the supplied projective dilation; every other measurement is the old
measurement tensored with identity. The state extension is independent of
the question and the opposite player is unchanged.

In a bipartite model (Phase 4 of `planning/mipco-track.md`) the common extension is the first
player's one-sided ancilla `Ψ.expandA t₀`, and an old measurement tensored with the identity is
pushed forward along `a ↦ a ⊗ 1` (`MIPRE.diagHom`).
-/

noncomputable section
namespace MIPRE.Introspection

open Finset Matrix Classical
set_option linter.unusedSectionVars false

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜]
  [StarOrderedRing 𝒜] [StarProper 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]
  (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
variable {X Y A B C T : Type*}
  [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype T] [DecidableEq T]

/-- An old measurement tensored with the identity of the fresh ancilla. -/
def POVMIn.ampA (M : POVMIn A 𝒜) : POVMIn A (Matrix T T 𝒜) :=
  M.pushforward diagHom diagHom_one

@[simp]
theorem POVMIn.ampA_op (M : POVMIn A 𝒜) (a : A) :
    (POVMIn.ampA (T := T) M).op a = diagonal fun _ => M.op a := rfl

theorem POVMIn.isPVMIn_ampA {M : POVMIn A 𝒜} (hM : IsPVMIn M.op) :
    IsPVMIn (POVMIn.ampA (T := T) M).op :=
  POVMIn.isPVMIn_pushforward _ _ hM

theorem POVMIn.map_ampA (M : POVMIn C 𝒜) (f : C → A) :
    (POVMIn.ampA (T := T) M).map f = POVMIn.ampA (M.map f) := by
  refine POVMIn.ext' fun a => ?_
  rw [POVMIn.ampA_op, POVMIn.map_op, POVMIn.map_op]
  simp only [POVMIn.ampA_op]
  ext t t'
  by_cases h : t = t'
  · subst h
    simp only [Matrix.sum_apply, diagonal_apply_eq]
  · simp only [Matrix.sum_apply, diagonal_apply_ne _ h, Finset.sum_const_zero]

/-- Actual replacement on one common enlarged register. -/
def replaceExtended (MA : X → POVMIn A 𝒜) (q : X) (R : POVMIn A (Matrix T T 𝒜)) :
    X → POVMIn A (Matrix T T 𝒜) := fun x => if x = q then R else POVMIn.ampA (MA x)

@[simp] theorem replaceExtended_at (MA : X → POVMIn A 𝒜) (q : X)
    (R : POVMIn A (Matrix T T 𝒜)) : replaceExtended MA q R q = R := by simp [replaceExtended]

theorem replaceExtended_other (MA : X → POVMIn A 𝒜) (q x : X) (R : POVMIn A (Matrix T T 𝒜))
    (hx : x ≠ q) : replaceExtended MA q R x = POVMIn.ampA (MA x) := by
  simp [replaceExtended, hx]

theorem replaceExtended_isPVM (MA : X → POVMIn A 𝒜) (q : X) (R : POVMIn A (Matrix T T 𝒜))
    (hMA : ∀ x, IsPVMIn (MA x).op) (hR : IsPVMIn R.op) (x : X) :
    IsPVMIn (replaceExtended MA q R x).op := by
  by_cases hx : x = q
  · simpa only [hx, replaceExtended_at] using hR
  · rw [replaceExtended_other MA q x R hx]
    exact POVMIn.isPVMIn_ampA (hMA x)

/-- Adding an inert Alice ancilla preserves the whole game's value exactly. -/
theorem povmValue_expandA (G : Game X Y A B) (t₀ : T) (MA : X → POVMIn A 𝒜)
    (MB : Y → POVMIn B ℬ) :
    (Ψ.expandA t₀).povmValue G (fun x => POVMIn.ampA (MA x)) MB = Ψ.povmValue G MA MB := by
  unfold BipartiteModel.povmValue BipartiteModel.condWin
  simp only [POVMIn.ampA_op, BipartiteModel.bornProb_expandA, diagonal_apply_eq]

/-- Quantitative value preservation for the actual replacement family.
The fine outcomes may be relabelled by any function, including a constructor
in the common parsed-answer alphabet. -/
theorem replaceExtended_value (G : Game X Y A B) (hΨ : ‖Ψ.ψ‖ = 1) (t₀ : T)
    (MA : X → POVMIn A 𝒜) (MB : Y → POVMIn B ℬ)
    (q : X) (M : POVMIn C 𝒜) (R : POVMIn C (Matrix T T 𝒜)) (f : C → A)
    (hMA : MA q = M.map f) (hM : IsPVMIn M.op) (hR : IsPVMIn R.op)
    (hMB : ∀ y, IsPVMIn (MB y).op) {δ : ℝ}
    (hd : ∑ c, (Ψ.expandA t₀).stateSqNorm ((diagonal fun _ => M.op c) - R.op c) ≤ δ) :
    |Ψ.povmValue G MA MB -
      (Ψ.expandA t₀).povmValue G (replaceExtended MA q (R.map f)) MB| ≤ 2*Real.sqrt δ := by
  rw [← povmValue_expandA Ψ G t₀ MA MB]
  apply povmValue_stability_at (Ψ.expandA t₀) G (by rw [BipartiteModel.norm_expandA_ψ, hΨ])
    (fun x => POVMIn.ampA (MA x)) (replaceExtended MA q (R.map f)) MB q (POVMIn.ampA M) R f
  · rw [hMA, POVMIn.map_ampA]
  · exact replaceExtended_at MA q (R.map f)
  · intro x hx
    exact (replaceExtended_other MA q x (R.map f) hx).symm
  · exact POVMIn.isPVMIn_ampA hM
  · exact hR
  · exact hMB
  · exact hd

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.ConditionalNormalizerTests -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Conditional ideal replacement from an actual tested relation

The conditional approximation is derived from the acceptance probability and
concrete answer maps. It is not an additional rigidity premise.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`).
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical

set_option linter.unusedSectionVars false

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
variable {I O Y Z : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- Replace the actual marginal in a tested conditional relation by its ideal
commuting prefix, with constant six on the test's conditional failure. -/
theorem conditional_coarse_ideal_of_test (hΨ : ‖Ψ.ψ‖ = 1)
    (M : POVMIn I 𝒜) (N : POVMIn O ℬ)
    (P : I → ℬ) (Q : Y → ℬ)
    (f : Y → I → Z) (g : O → Y × Z) (test : I → O → Bool)
    (hM : IsPVMIn M.op) (hN : IsPVMIn N.op)
    (hP : IsPVMIn P) (hQ : IsPVMIn Q) (hc : ∀ y i, Commute (Q y) (P i))
    {δ η ε : ℝ}
    (hfine : ∑ i, Ψ.xSqNorm (M.op i) (P i) ≤ ε)
    (hnorm : ∑ y, Ψ.snorm (Ψ.πB ((∑ z, (N.map g).op (y, z)) - Q y)) ^ 2 ≤ η)
    (hwin : 1 - δ ≤ ∑ i, ∑ o,
      (if test i o = true then (1 : ℝ) else 0) * Ψ.bornProb (M.op i) (N.op o))
    (hcheck : ∀ i o, test i o = true → f (g o).1 i = (g o).2) :
    (∑ p : Y × Z, Ψ.snorm
      (Ψ.πB ((N.map g).op p) - Ψ.πB (conditionalIdeal P Q f p)) ^ 2) ≤
      6 * δ + 3 * η + 3 * ε := by
  have hconditional := conditional_coarse_consistency Ψ hΨ M N hN f g test hwin hcheck
  have hmapped (y : Y) (z : Z) : (M.map (f y)).op z = fibSumIn M.op (f y) z :=
    POVMIn.map_op (f y) M z
  have h := conditional_coarse_ideal_replacement Ψ hΨ M.op P Q (fun p => (N.map g).op p) f
    hM hP hQ hc hfine hnorm
    (by simpa only [conditionalCoarseDistance, hmapped] using hconditional)
  linarith

end MIPRE.Introspection

end
end

/- MIPRE.Foundations.Introspection.SourcePadding -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Padding the original CL source game without changing its strategy

Unused seed coordinates are ignored. On every sampled padded question pair,
the pulled-back questions have one common original seed. This suffices to
preserve perfect PCC play with exactly the original Hilbert-space dimension.
-/

noncomputable section
namespace MIPRE.Introspection.SourcePadding
open Matrix Finset Classical
set_option linter.unusedSectionVars false

variable {F I J A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  {ℓ : ℕ} (e : I ↪ J) (L : Bool → CL.CLFun F I ℓ)
  (D : (I → F) → (I → F) → A → A → Bool)

def family (w : Bool) : CL.CLFun F J ℓ := (L w).embed e
def decider (x y : J → F) : A → A → Bool := D (CL.pull e x) (CL.pull e y)

theorem supported_embed {k : ℕ} (P : CL.CLFun F I k) (S : Finset I)
    (hP : P.SupportedOn S) : (P.embed e).SupportedOn (S.map e) := by
  induction P generalizing S with
  | zero => trivial
  | cons U M next ih =>
    refine ⟨Finset.map_subset_map.mpr hP.1, fun x => ?_⟩
    rw [← Finset.map_sdiff]
    exact ih _ _ (hP.2 _)

theorem family_supported (hL : ∀ w, (L w).SupportedOn univ) (w : Bool) :
    (family e L w).SupportedOn univ :=
  (supported_embed e (L w) univ (hL w)).mono (Finset.subset_univ _)

theorem pull_family (w : Bool) (x : J → F) :
    CL.pull e ((family e L w).eval x) = (L w).eval (CL.pull e x) := by
  rw [family, CL.CLFun.eval_embed, CL.pull_push]

/-- Consume unused coordinates by the zero part of the existing first factor, preserving the
original depth. -/
def depthFamily (w : Bool) : CL.CLFun F J ℓ :=
  (family e L w).directSum (CL.CLFun.zeroOn (univ.map e)ᶜ ℓ)

theorem depthFamily_exactlyOn (hℓ : 0 < ℓ) (hL : ∀ w, (L w).ExactlyOn univ) (w : Bool) :
    (depthFamily e L w).ExactlyOn univ := by
  have hz := CL.CLFun.zeroOn_exactlyOn (F := F) (univ.map e)ᶜ ℓ (by omega)
  have hh := ((hL w).embed e).directSum hz (Finset.disjoint_left.mpr fun i hi hci => (Finset.mem_compl.mp hci) hi)
  simpa [depthFamily, family] using hh

theorem depthFamily_eval (hℓ : 0 < ℓ) (hL : ∀ w, (L w).SupportedOn univ)
    (w : Bool) (x : J → F) : (depthFamily e L w).eval x = (family e L w).eval x := by
  have hz := (CL.CLFun.zeroOn_exactlyOn (F := F) (univ.map e)ᶜ ℓ (by omega)).supportedOn
  rw [depthFamily, family, (supported_embed e (L w) univ (hL w)).eval_directSum hz
    (Finset.disjoint_left.mpr fun i hi hci => (Finset.mem_compl.mp hci) hi), CL.CLFun.eval_zeroOn, add_zero]

theorem sourceGame_depthFamily (hℓ : 0 < ℓ) (hL : ∀ w, (L w).SupportedOn univ) :
    Honest.sourceGame (depthFamily e L) (decider e D) =
      Honest.sourceGame (family e L) (decider e D) := by
  have hf (w : Bool) : (depthFamily e L w).eval = (family e L w).eval :=
    funext (depthFamily_eval e L hℓ hL w)
  change SampledGame.game (depthFamily e L false).eval (depthFamily e L true).eval _ = _
  rw [hf, hf]

variable (R : SyncStrategy (Honest.sourceGame L D).doubled)

/-- The common source measurement rule just restricts question coordinates. -/
def strategy : SyncStrategy (Honest.sourceGame (family e L) (decider e D)).doubled where
  d := R.d
  d_pos := R.d_pos
  P :=
    { M := fun q a => R.P.M (q.1, CL.pull e q.2) a
      selfAdjoint := fun q a => R.P.selfAdjoint (q.1, CL.pull e q.2) a
      projective := fun q a => R.P.projective (q.1, CL.pull e q.2) a
      normalized := fun q => R.P.normalized (q.1, CL.pull e q.2) }

set_option backward.isDefEq.respectTransparency false in
theorem positive_seed (q r : Bool × (J → F))
    (h : 0 < (Honest.sourceGame (family e L) (decider e D)).doubled.μ q r) :
    ∃ x : J → F, q = (false,(family e L false).eval x) ∧
      r = (true,(family e L true).eval x) := by
  have ht : q.1 = false ∧ r.1 = true := by
    by_contra hn
    simp only [Game.doubled_μ, if_neg hn] at h
    exact (lt_irrefl 0 h).elim
  have hs : 0 < SampledGame.dist (family e L false).eval (family e L true).eval q.2 r.2 := by
    simpa only [Game.doubled_μ, if_pos ht, Honest.sourceGame, SampledGame.game] using h
  rw [SampledGame.dist_eq_card, div_pos_iff_of_pos_right
    (by exact_mod_cast (Fintype.card_pos (α := J → F)))] at hs
  simp only [Nat.cast_pos, Finset.card_pos, Finset.nonempty_def, Finset.mem_filter,
    Finset.mem_univ, true_and] at hs
  obtain ⟨x,hx,hy⟩ := hs
  exact ⟨x,Prod.ext ht.1 hx.symm,Prod.ext ht.2 hy.symm⟩

theorem strategy_isPCC (hR : R.IsPCC) : (strategy e L D R).IsPCC := by
  intro q r h a b
  obtain ⟨x,rfl,rfl⟩ := positive_seed e L D q r h
  change R.P.M (false,CL.pull e ((family e L false).eval x)) a *
    R.P.M (true,CL.pull e ((family e L true).eval x)) b = _
  simp only [strategy, pull_family]
  exact (Honest.source_commute L D R hR false true (CL.pull e x) a b).eq

set_option backward.isDefEq.respectTransparency false in
theorem strategy_value (hR : R.IsPCC) (hv : R.value = 1) :
    (strategy e L D R).value = 1 := by
  rw [SyncStrategy.value_eq_tracialValue]
  apply tracialValue_eq_one_of_re_eq_zero
  intro q r h a b hr
  obtain ⟨x,rfl,rfl⟩ := positive_seed e L D q r h
  have hd : D ((L false).eval (CL.pull e x)) ((L true).eval (CL.pull e x)) a b = false := by
    simpa only [Game.doubled_D, Bool.false_eq_true, and_self, ↓reduceIte,
      Honest.sourceGame, SampledGame.game, decider, pull_family] using hr
  have hz : (strategy e L D R).P.M (false,(family e L false).eval x) a *
      (strategy e L D R).P.M (true,(family e L true).eval x) b = 0 := by
    simpa only [strategy, pull_family] using
      Honest.source_reject_zero L D R hR hv (CL.pull e x) a b hd
  rw [hz, normalizedTrace_apply, Matrix.trace_zero, mul_zero, Complex.zero_re]

/-- Padding does not cost auxiliary dimension or perfect PCC value. -/
theorem exists_perfectPCC (hR : R.IsPCC) (hv : R.value = 1) :
    ∃ Q : SyncStrategy (Honest.sourceGame (family e L) (decider e D)).doubled,
      Q.IsPCC ∧ Q.value = 1 ∧ Q.d = R.d :=
  ⟨strategy e L D R, strategy_isPCC e L D R hR, strategy_value e L D R hR hv, rfl⟩

end MIPRE.Introspection.SourcePadding
end

end

/- MIPRE.Foundations.Introspection.PauliAuxEstimates -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Actual Pauli/auxiliary edge probabilities and agreement estimates

The Pauli-X and Pauli-Z vertices have a fixed question. We state that property
explicitly: the generic Pauli CL family supplied to the typed construction
does not itself force their question to be zero. Both edge orientations have
exactly inverse ordered-edge-count probability.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`).
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical

set_option linter.unusedSectionVars false

variable {PauliType κ A B C : Type*}
  [Fintype PauliType] [DecidableEq PauliType]
  [Fintype κ] [DecidableEq κ] [Fintype A] [Fintype B]
  [Fintype C] [DecidableEq C]
  {ℓ : ℕ}

namespace TypedPresentation

/-- An edge whose two questions are constant has exactly its ordered-edge
probability; no injectivity of the sampler's seed map is needed. -/
theorem mu_constant_edge (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3)
    (D : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      CL.Detyping.Question (QuestionType PauliType ℓ) κ → A → B → Bool)
    (t u : QuestionType PauliType ℓ) (x y : κ → ZMod 2)
    (ht : ∀ z, (family P t).eval z = x) (hu : ∀ z, (family P u).eval z = y)
    (hedge : TypeGraph.Adj E X Z t u) :
    (game E X Z ℓ P D).μ (t, x) (u, y) = ((TypeGraph.edges E X Z ℓ).card : ℝ)⁻¹ := by
  let G := TypeGraph.Adj (ℓ := ℓ) E X Z
  let e₀ : CL.Detyping.Edge G := ⟨(t, u), by
    simp only [CL.Graph.edges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hedge⟩
  have heq (e : CL.Detyping.Edge G) (z : κ → ZMod 2) :
      (CL.Detyping.typedQuestion (fun _ => family P) false (e, z),
        CL.Detyping.typedQuestion (fun _ => family P) true (e, z)) = ((t, x), (u, y)) ↔ e = e₀ := by
    constructor
    · intro hh
      apply Subtype.ext
      exact congrArg (fun p => (p.1.1, p.2.1)) hh
    · rintro rfl
      simp [CL.Detyping.typedQuestion, e₀, ht, hu]
  unfold game CL.Detyping.typedGame SampledGame.game SampledGame.dist
  dsimp only
  simp only [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, heq,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  have hc : (Fintype.card (κ → ZMod 2) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [_root_.mul_inv_rev, mul_assoc, mul_left_comm, inv_mul_cancel₀ hc, mul_one]
  simp only [Fintype.card_coe, TypeGraph.edges]

theorem mu_pauli_aux (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3)
    (D : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      CL.Detyping.Question (QuestionType PauliType ℓ) κ → A → B → Bool)
    (p : PauliType) (q : κ → ZMod 2) (hq : ∀ z, (P p).eval z = q)
    (t : AuxType ℓ) (w : Bool) (hedge : TypeGraph.Adj E X Z (.inl p) (.inr (t, w))) :
    (game E X Z ℓ P D).μ (.inl p, q) (.inr (t, w), 0) =
      ((TypeGraph.edges E X Z ℓ).card : ℝ)⁻¹ :=
  mu_constant_edge E X Z P D _ _ q 0 hq (eval_aux P t w) hedge

theorem mu_aux_pauli (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3)
    (D : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      CL.Detyping.Question (QuestionType PauliType ℓ) κ → A → B → Bool)
    (t : AuxType ℓ) (w : Bool) (p : PauliType) (q : κ → ZMod 2)
    (hq : ∀ z, (P p).eval z = q) (hedge : TypeGraph.Adj E X Z (.inr (t, w)) (.inl p)) :
    (game E X Z ℓ P D).μ (.inr (t, w), 0) (.inl p, q) =
      ((TypeGraph.edges E X Z ℓ).card : ℝ)⁻¹ :=
  mu_constant_edge E X Z P D _ _ 0 q (eval_aux P t w) hq hedge

end TypedPresentation

namespace TypedEstimates

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- Project the tested Pauli answer, retaining all wrong constructors as a
separate malformed outcome. -/
def pauliProjection {V A PA : Type*} (projectPauli : PA → V) :
    ParsedAnswer V A PA → Option V
  | .pauli a => some (projectPauli a)
  | _ => none

/-- On an edge whose two questions are constant, the coarsened cross-party distance costs
twice the ordered-edge count times the game's failure. -/
theorem constant_edge_agreement_estimate (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3)
    (D : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      CL.Detyping.Question (QuestionType PauliType ℓ) κ → A → B → Bool)
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ → POVMIn A 𝒜)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ → POVMIn B ℬ)
    {ε : ℝ} (hfail : 1 - Ψ.povmValue (TypedPresentation.game E X Z ℓ P D) MA MB ≤ ε)
    (t u : QuestionType PauliType ℓ) (x y : κ → ZMod 2)
    (ht : ∀ z, (TypedPresentation.family P t).eval z = x)
    (hu : ∀ z, (TypedPresentation.family P u).eval z = y)
    (hedge : TypeGraph.Adj E X Z t u) (f : A → C) (g : B → C)
    (hcheck : ∀ a b, D (t, x) (u, y) a b = true → f a = g b) :
    (∑ z, Ψ.xSqNorm (((MA (t, x)).map f).op z) (((MB (u, y)).map g).op z)) ≤
      2 * (TypeGraph.edges E X Z ℓ).card * ε := by
  let G := TypedPresentation.game E X Z ℓ P D
  have hterm := Ψ.sum_mul_condFail_le (G := G) (MA := MA) (MB := MB) hΨ hfail
    {((t, x), (u, y))}
  simp only [sum_singleton] at hterm
  change G.μ (t, x) (u, y) * Ψ.condFail G MA MB (t, x) (u, y) ≤ ε at hterm
  rw [TypedPresentation.mu_constant_edge E X Z P D t u x y ht hu hedge,
    inv_mul_eq_div] at hterm
  have hc : (0 : ℝ) < (TypeGraph.edges E X Z ℓ).card := by
    exact_mod_cast (TypeGraph.edges_nonempty E X Z ℓ).card_pos
  have hcond := (div_le_iff₀ hc).mp hterm
  have hdist := Ψ.xSqNorm_sum_le_condFail (G := G) (MA := MA) (MB := MB)
    (x := (t, x)) (y := (u, y)) hΨ f g hcheck
  calc
    _ ≤ 2 * Ψ.condFail G MA MB (t, x) (u, y) := hdist
    _ ≤ 2 * (ε * (TypeGraph.edges E X Z ℓ).card) :=
      mul_le_mul_of_nonneg_left hcond (by norm_num)
    _ = _ := by ring

theorem pauli_aux_agreement_estimate (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3)
    (D : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      CL.Detyping.Question (QuestionType PauliType ℓ) κ → A → B → Bool)
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ → POVMIn A 𝒜)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ → POVMIn B ℬ)
    {ε : ℝ} (hfail : 1 - Ψ.povmValue (TypedPresentation.game E X Z ℓ P D) MA MB ≤ ε)
    (p : PauliType) (q : κ → ZMod 2) (hq : ∀ z, (P p).eval z = q)
    (t : AuxType ℓ) (w : Bool) (hedge : TypeGraph.Adj E X Z (.inl p) (.inr (t, w)))
    (f : A → C) (g : B → C)
    (hcheck : ∀ a b, D (.inl p, q) (.inr (t, w), 0) a b = true → f a = g b) :
    (∑ z, Ψ.xSqNorm (((MA (.inl p, q)).map f).op z)
      (((MB (.inr (t, w), 0)).map g).op z)) ≤
        2 * (TypeGraph.edges E X Z ℓ).card * ε :=
  constant_edge_agreement_estimate E X Z P D Ψ hΨ MA MB hfail (.inl p) (.inr (t, w)) q 0 hq
    (TypedPresentation.eval_aux P t w) hedge f g hcheck

theorem aux_pauli_agreement_estimate (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3)
    (D : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      CL.Detyping.Question (QuestionType PauliType ℓ) κ → A → B → Bool)
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ → POVMIn A 𝒜)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ → POVMIn B ℬ)
    {ε : ℝ} (hfail : 1 - Ψ.povmValue (TypedPresentation.game E X Z ℓ P D) MA MB ≤ ε)
    (t : AuxType ℓ) (w : Bool) (p : PauliType) (q : κ → ZMod 2)
    (hq : ∀ z, (P p).eval z = q) (hedge : TypeGraph.Adj E X Z (.inr (t, w)) (.inl p))
    (f : A → C) (g : B → C)
    (hcheck : ∀ a b, D (.inr (t, w), 0) (.inl p, q) a b = true → f a = g b) :
    (∑ z, Ψ.xSqNorm (((MA (.inr (t, w), 0)).map f).op z)
      (((MB (.inl p, q)).map g).op z)) ≤
        2 * (TypeGraph.edges E X Z ℓ).card * ε :=
  constant_edge_agreement_estimate E X Z P D Ψ hΨ MA MB hfail (.inr (t, w)) (.inl p) 0 q
    (TypedPresentation.eval_aux P t w) hq hedge f g hcheck

end TypedEstimates

end MIPRE.Introspection

end
end

/- MIPRE.Foundations.Introspection.HonestReading -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The full honest Read measurement and the reading edge

The auxiliary answer is measured using the original strategy at the question
reported by the adaptive register measurement. Its marginal is exactly the
honest Introspect measurement, on the full answer alphabet.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F ι A : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] {ℓ : ℕ}
  (L : Bool → CL.CLFun F ι ℓ) (D : (ι → F) → (ι → F) → A → A → Bool)
  (R : SyncStrategy (sourceGame L D).doubled)

/-- The complete honest Read operator: adaptive register data and the original answer. -/
def fullReadOp (w : Bool) (h : (L w).SupportedOn Finset.univ) (a : ReadLabel F ι × A) :
    Matrix ((ι → F) × Fin R.d) ((ι → F) × Fin R.d) ℂ :=
  readOp (L w) h a.1 ⊗ₖ R.P.M (w, a.1.1) a.2

theorem fullReadOp_isPVM (w : Bool) (h : (L w).SupportedOn Finset.univ) :
    IsPVM (fullReadOp L D R w h) :=
  adaptiveTensor_isPVM _ _ (readOp_isPVM _ h) (fun a => source_isPVM L D R w a.1)

/-- Forgetting only the dual output gives the original honest Introspect operator exactly. -/
theorem fullReadOp_marginal (w : Bool) (h : (L w).SupportedOn Finset.univ)
    (y : ι → F) (a : A) :
    (∑ yp, fullReadOp L D R w h ((y, yp), a)) = coreOp L D R (false, w) (y, a) := by
  simp only [fullReadOp, ← sum_kronecker_left, readOp_marginal]
  rfl

/-- The Introspect/Read product selects exactly equal questions and original answers. -/
theorem introspect_read_mul (w : Bool) (h : (L w).SupportedOn Finset.univ)
    (ya : (ι → F) × A) (v : ReadLabel F ι × A) :
    coreOp L D R (false, w) ya * fullReadOp L D R w h v =
      if ya = (v.1.1, v.2) then fullReadOp L D R w h v else 0 := by
  change (readout (L w).eval ya.1 ⊗ₖ R.P.M (w, ya.1) ya.2) *
    (readOp (L w) h v.1 ⊗ₖ R.P.M (w, v.1.1) v.2) = _
  rw [← Matrix.mul_kronecker_mul, readout_mul_readOp]
  by_cases hy : ya.1 = v.1.1
  · rw [if_pos hy, hy, (source_isPVM L D R w _).mul_eq_ite]
    by_cases ha : ya.2 = v.2
    · have he : ya = (v.1.1, v.2) := Prod.ext hy ha
      simp [he, fullReadOp]
    · have hn : ya ≠ (v.1.1, v.2) := fun he => ha (congrArg Prod.snd he)
      simp [ha, hn]
  · have hn : ya ≠ (v.1.1, v.2) := fun he => hy (congrArg Prod.fst he)
    simp [hy, hn]

theorem read_introspect_mul (w : Bool) (h : (L w).SupportedOn Finset.univ)
    (ya : (ι → F) × A) (v : ReadLabel F ι × A) :
    fullReadOp L D R w h v * coreOp L D R (false, w) ya =
      if ya = (v.1.1, v.2) then fullReadOp L D R w h v else 0 := by
  have he := congrArg Matrix.conjTranspose (introspect_read_mul L D R w h ya v)
  rw [Matrix.conjTranspose_mul, (coreOp_isPVM L D R (false, w)).isSelfAdjoint,
    (fullReadOp_isPVM L D R w h).isSelfAdjoint] at he
  by_cases hy : ya = (v.1.1, v.2) <;>
    simpa [hy, (fullReadOp_isPVM L D R w h).isSelfAdjoint] using he

/-- Honest Introspect and Read commute for every label, without needing source PCC. -/
theorem introspect_read_commute (w : Bool) (h : (L w).SupportedOn Finset.univ)
    (ya : (ι → F) × A) (v : ReadLabel F ι × A) :
    Commute (coreOp L D R (false, w) ya) (fullReadOp L D R w h v) := by
  show _ * _ = _ * _
  rw [introspect_read_mul, read_introspect_mul]

theorem read_typed_check {P PA : Type*} (X Z : P) (projectPauli : PA → ι → F)
    (DP : P → P → PA → PA → Bool) (w : Bool)
    (ya : (ι → F) × A) (v : ReadLabel F ι × A) :
    TypedPredicate.check L X Z projectPauli D DP (.inr (.introspect, w)) (.inr (.read, w))
      (.pair ya.1 ya.2) (.read v.1.1 v.1.2 v.2) = decide (ya = (v.1.1, v.2)) := by
  by_cases hy : ya.1 = v.1.1 <;> by_cases ha : ya.2 = v.2 <;>
    simp [TypedPredicate.check, TypedPredicate.fits, TypedPredicate.directed,
      CLChecks.reading, Prod.ext_iff, hy, ha]

/-- Rejection on the actual parsed Introspect/Read edge has zero honest operator product. -/
theorem read_typed_reject_zero {P PA : Type*} (X Z : P) (projectPauli : PA → ι → F)
    (DP : P → P → PA → PA → Bool) (w : Bool) (h : (L w).SupportedOn Finset.univ)
    (ya : (ι → F) × A) (v : ReadLabel F ι × A)
    (hr : TypedPredicate.check L X Z projectPauli D DP
      (.inr (.introspect, w)) (.inr (.read, w))
      (.pair ya.1 ya.2) (.read v.1.1 v.1.2 v.2) = false) :
    coreOp L D R (false, w) ya * fullReadOp L D R w h v = 0 := by
  rw [read_typed_check L D X Z projectPauli DP w ya v] at hr
  rw [introspect_read_mul, if_neg (of_decide_eq_false hr)]

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.HonestCoreGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Perfect PCC completeness of the four-type introspection core

This is the actual induced subgraph on the two Introspect and two Sample
types, with the restriction of the parsed typed predicate. The constructed
strategy is a concrete seed-register extension of the original PCC strategy.
Read, Hide, and Pauli vertices are not part of this intermediate theorem.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F ι A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] {ℓ : ℕ}

def CoreAdj (t u : CoreType) : Prop := t.2 = u.2 ∨ t.1 = false ∧ u.1 = false

variable (L : Bool → CL.CLFun F ι ℓ) (D : (ι → F) → (ι → F) → A → A → Bool)

/-- Restrict the actual parsed predicate to core types and pair-format answers. -/
def coreCheck (t u : CoreType) (a b : (ι → F) × A) : Bool :=
  TypedPredicate.check L () () (fun _ : Unit => 0) D (fun _ _ _ _ => true)
    (coreType t) (coreType u) (.pair a.1 a.2) (.pair b.1 b.2)

/-- The Pauli parameters have no effect on this restriction. -/
theorem coreCheck_eq {P PA : Type*} (X Z : P) (projectPauli : PA → ι → F)
    (DP : P → P → PA → PA → Bool) (t u : CoreType) (a b : (ι → F) × A) :
    coreCheck L D t u a b = TypedPredicate.check L X Z projectPauli D DP
      (coreType t) (coreType u) (.pair a.1 a.2) (.pair b.1 b.2) := by
  rcases t with ⟨s, w⟩; rcases u with ⟨t, v⟩
  cases s <;> cases t <;> cases w <;> cases v <;>
    simp [coreCheck, coreType, TypedPredicate.check, TypedPredicate.fits, TypedPredicate.directed]

variable (R : SyncStrategy (sourceGame L D).doubled)

/-- A nonzero honest seed block always produces an accepted core answer pair. -/
theorem coreCheck_common (hR : R.IsPCC) (hval : R.value = 1)
    (t u : CoreType) (z : ι → F) (a b : A)
    (hNZ : R.P.M (t.2, (L t.2).eval z) a * R.P.M (u.2, (L u.2).eval z) b ≠ 0) :
    coreCheck L D t u (displayed L t z, a) (displayed L u z, b) = true := by
  have hab : t.2 = u.2 → a = b := by
    intro hw
    by_contra hn
    apply hNZ
    rw [hw]
    exact R.orthogonal _ hn
  have hforward : t.2 = false → u.2 = true →
      D ((L false).eval z) ((L true).eval z) a b = true := by
    intro ht hu
    cases hd : D ((L false).eval z) ((L true).eval z) a b with
    | true => rfl
    | false => exact False.elim (hNZ (by simpa [ht, hu] using source_reject_zero L D R hR hval z a b hd))
  have hreverse : t.2 = true → u.2 = false →
      D ((L false).eval z) ((L true).eval z) b a = true := by
    intro ht hu
    cases hd : D ((L false).eval z) ((L true).eval z) b a with
    | true => rfl
    | false =>
      apply False.elim
      apply hNZ
      rw [(source_commute L D R hR t.2 u.2 z a b).eq]
      simpa [ht, hu] using source_reject_zero L D R hR hval z b a hd
  rcases t with ⟨s, w⟩; rcases u with ⟨t, v⟩
  cases w <;> cases v
  · have he := hab rfl; subst b
    cases s <;> cases t <;> simp [coreCheck, coreType, displayed, TypedPredicate.check,
      TypedPredicate.fits, TypedPredicate.directed, CLChecks.sampling]
  · have hd := hforward rfl rfl
    cases s <;> cases t <;> simp [coreCheck, coreType, displayed, TypedPredicate.check,
      TypedPredicate.fits, TypedPredicate.directed, hd]
  · have hd := hreverse rfl rfl
    cases s <;> cases t <;> simp [coreCheck, coreType, displayed, TypedPredicate.check,
      TypedPredicate.fits, TypedPredicate.directed, hd]
  · have he := hab rfl; subst b
    cases s <;> cases t <;> simp [coreCheck, coreType, displayed, TypedPredicate.check,
      TypedPredicate.fits, TypedPredicate.directed, CLChecks.sampling]

/-- Rejected answers have zero operator product, for every core question pair. -/
theorem coreOp_reject_zero (hR : R.IsPCC) (hval : R.value = 1)
    (t u : CoreType) (ya zb : (ι → F) × A) (hD : coreCheck L D t u ya zb = false) :
    coreOp L D R t ya * coreOp L D R u zb = 0 := by
  ext ⟨s, i⟩ ⟨s', j⟩
  rw [coreOp_mul_apply]
  split_ifs with h
  · by_cases hz : R.P.M (t.2, (L t.2).eval s) ya.2 * R.P.M (u.2, (L u.2).eval s) zb.2 = 0
    · simp [hz]
    · have hc := coreCheck_common L D R hR hval t u s ya.2 zb.2 hz
      rw [h.2.1, h.2.2] at hc
      have hh : coreCheck L D t u ya zb = true := hc
      rw [hD] at hh
      cases hh
  · rfl

/-- The uniform ordered-edge game on the induced core graph. -/
def coreGame : Game CoreType CoreType ((ι → F) × A) ((ι → F) × A) := by
  let Edge := {p : CoreType × CoreType // CoreAdj p.1 p.2}
  letI : Nonempty Edge := ⟨⟨((false, false), (false, false)), Or.inl rfl⟩⟩
  exact SampledGame.game (fun e : Edge => e.val.1) (fun e : Edge => e.val.2) (coreCheck L D)

/-- A concrete synchronous honest strategy; the outer doubling tag is ignored. -/
def coreStrategy : SyncStrategy (coreGame L D).doubled where
  d := Fintype.card ((ι → F) × Fin R.d)
  d_pos := by
    let : Nonempty (Fin R.d) := Fin.pos_iff_nonempty.mp R.d_pos
    exact Fintype.card_pos
  P :=
    { M := fun p a => registerOp (Fintype.equivFin ((ι → F) × Fin R.d)).symm (coreOp L D R p.2 a)
      selfAdjoint := fun p a => by
        rw [Matrix.star_eq_conjTranspose]
        exact (registerOp_isPVM _ (coreOp_isPVM L D R p.2)).isSelfAdjoint a
      projective := fun p a => (registerOp_isPVM _ (coreOp_isPVM L D R p.2)).idem a
      normalized := fun p => (registerOp_isPVM _ (coreOp_isPVM L D R p.2)).sum_eq_one }

theorem coreStrategy_dimension : (coreStrategy L D R).d = Fintype.card (ι → F) * R.d := by
  simp [coreStrategy, Fintype.card_prod]

set_option backward.isDefEq.respectTransparency false in
theorem coreStrategy_isPCC (hR : R.IsPCC) : (coreStrategy L D R).IsPCC := by
  intro p q _ a b
  have h := congrArg (registerOp (Fintype.equivFin ((ι → F) × Fin R.d)).symm)
    (coreOp_commute L D R hR p.2 q.2 a b).eq
  simpa only [coreStrategy, registerOp_mul] using h

set_option backward.isDefEq.respectTransparency false in
theorem coreStrategy_value (hR : R.IsPCC) (hval : R.value = 1) :
    (coreStrategy L D R).value = 1 := by
  rw [SyncStrategy.value_eq_tracialValue]
  apply tracialValue_eq_one_of_re_eq_zero
  intro p q hμ a b hrej
  have htags : p.1 = false ∧ q.1 = true := by
    by_contra hn
    simp only [Game.doubled_μ, if_neg hn] at hμ
    exact (lt_irrefl 0) hμ
  have hd : coreCheck L D p.2 q.2 a b = false := by
    change (if p.1 = false ∧ q.1 = true then coreCheck L D p.2 q.2 a b else false) = false at hrej
    simpa only [if_pos htags] using hrej
  have hz : (coreStrategy L D R).P.M p a * (coreStrategy L D R).P.M q b = 0 := by
    have h := congrArg (registerOp (Fintype.equivFin ((ι → F) × Fin R.d)).symm)
      (coreOp_reject_zero L D R hR hval p.2 q.2 a b hd)
    rw [show registerOp (Fintype.equivFin ((ι → F) × Fin R.d)).symm
      (0 : Matrix ((ι → F) × Fin R.d) ((ι → F) × Fin R.d) ℂ) = 0 from rfl] at h
    simpa only [coreStrategy, registerOp_mul] using h
  rw [hz, normalizedTrace_apply, Matrix.trace_zero, mul_zero, Complex.zero_re]

/-- Perfect PCC completeness for all four honest core types and every source CL depth. -/
theorem exists_corePerfectPCC (hR : R.IsPCC) (hval : R.value = 1) :
    ∃ Q : SyncStrategy (coreGame L D).doubled,
      Q.IsPCC ∧ Q.value = 1 ∧ Q.d = Fintype.card (ι → F) * R.d :=
  ⟨coreStrategy L D R, coreStrategy_isPCC L D R hR, coreStrategy_value L D R hR hval,
    coreStrategy_dimension L D R⟩

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.TypedExtraction -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Final extraction from the actual typed introspection game

This is the last game calculation in `introspection.tex`: the cross-introspection
edge has probability exactly `1 / |E|`, accepts precisely the original predicate
on pair answers, and rejects all other constructors. Consequently terminal
readout measurements yield an actual original-game strategy with failure at
most `|E|` times the typed-game failure. The tensor-product form is the output
required of the hiding induction; no separate acceptance premise is assumed.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the typed game is played in a
model `Ψ`, the terminal measurements in the register model `Ξ.reg (ι → F)`, where the product form
of a readout is `conditionalReadout` (`smulKron` of the auxiliary operator and the question
readout). The extracted strategy is a projective strategy of the auxiliary model `Ξ` itself, which
replaces the matrix statement's equality of local dimensions; the actual state of the last theorem
is a unit vector `φ` of the register model's space, played in `(Ξ.reg (ι → F)).withState φ`.
-/

noncomputable section

namespace MIPRE.Introspection.TypedExtraction

open Finset Matrix Classical

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype A] [DecidableEq A]
  [Fintype PauliAnswer] {ℓ : ℕ}

set_option linter.unusedSectionVars false

/-- An accepted cross-introspection answer has the pair constructor on each side. -/
theorem cross_check (L : Bool → CL.CLFun F ι ℓ) (X Z : PauliType)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → PauliAnswer → PauliAnswer → Bool)
    (a b : ParsedAnswer (ι → F) A PauliAnswer) :
    TypedPredicate.check L X Z projectPauli D DP
      (QuestionType.introspect false) (QuestionType.introspect true) a b =
        match a, b with
        | .pair x a, .pair y b => D x y a b
        | _, _ => false := by
  cases a <;> cases b <;>
    simp [TypedPredicate.check, TypedPredicate.fits, TypedPredicate.directed,
      QuestionType.introspect]

/-- A sum supported on the pair answers is exactly a sum over their two components. -/
theorem sum_pairs {R : Type*} [AddCommMonoid R]
    (f : ParsedAnswer (ι → F) A PauliAnswer → R)
    (hp : ∀ p, f (.pauli p) = 0) (hr : ∀ x y a, f (.read x y a) = 0)
    (hh : ∀ x y z, f (.hide x y z) = 0) :
    ∑ a, f a = ∑ xa : (ι → F) × A, f (.pair xa.1 xa.2) := by
  symm
  refine Fintype.sum_of_injective (fun xa : (ι → F) × A =>
    (ParsedAnswer.pair xa.1 xa.2 : ParsedAnswer (ι → F) A PauliAnswer)) ?_ _ f ?_ ?_
  · intro x y h
    cases x; cases y
    simpa using h
  · intro a ha
    cases a with
    | pauli p => exact hp p
    | read x y a => exact hr x y a
    | hide x y z => exact hh x y z
    | pair x a => exact (ha ⟨(x, a), rfl⟩).elim
  · intro xa
    rfl

/-- Embed the terminal question/answer PVM into the full parsed alphabet. -/
def pairReadout {R : Type*} [Ring R] [Algebra ℂ R] (f : (ι → F) → (ι → F))
    (Q : (ι → F) → A → R) : ParsedAnswer (ι → F) A PauliAnswer → Matrix (ι → F) (ι → F) R
  | .pair y a => conditionalReadout f Q (y, a)
  | _ => 0

/-- The terminal pair effects and zero effects on other constructors form a genuine PVM. -/
theorem pairReadout_isPVM {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    (f : (ι → F) → (ι → F)) (Q : (ι → F) → A → R) (hQ : ∀ y, IsPVMIn (Q y)) :
    IsPVMIn (pairReadout (PauliAnswer := PauliAnswer) f Q) where
  star_eq a := by
    cases a <;> simp only [pairReadout, star_zero]
    exact (conditionalReadout_isPVM f Q hQ).star_eq _
  idem a := by
    cases a <;> simp only [pairReadout, zero_mul]
    exact (conditionalReadout_isPVM f Q hQ).idem _
  sum_eq_one := by
    rw [sum_pairs _ (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
    exact (conditionalReadout_isPVM f Q hQ).sum_eq_one
  orthogonal {a b} h := by
    cases a <;> cases b <;> simp only [pairReadout, zero_mul, mul_zero]
    refine (conditionalReadout_isPVM f Q hQ).orthogonal fun he => h ?_
    simp only [Prod.mk.injEq] at he
    rw [he.1, he.2]

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

variable (E : PauliType → PauliType → Bool) (X Z : PauliType)
  (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
  (projectPauli : PauliAnswer → ι → F)
  (D : (ι → F) → (ι → F) → A → A → Bool)
  (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
    PauliAnswer → PauliAnswer → Bool)

/-- On the concrete game edge, only pair answers contribute to the conditional value. -/
theorem condWin_cross_eq (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ) :
    Ψ.condWin (TypedEstimates.parsedGame E X Z P L projectPauli D DP) MA MB
      (QuestionType.introspect false, 0) (QuestionType.introspect true, 0) =
        ∑ xa : (ι → F) × A, ∑ yb : (ι → F) × A,
          (if D xa.1 yb.1 xa.2 yb.2 then 1 else 0) *
            Ψ.bornProb ((MA (QuestionType.introspect false, 0)).op (.pair xa.1 xa.2))
              ((MB (QuestionType.introspect true, 0)).op (.pair yb.1 yb.2)) := by
  unfold BipartiteModel.condWin
  change (∑ a, ∑ b, (if TypedPredicate.check L X Z projectPauli D
    (fun p s => DP p s 0 0) (QuestionType.introspect false)
      (QuestionType.introspect true) a b then (1 : ℝ) else 0) * _) = _
  simp_rw [cross_check]
  rw [sum_pairs]
  · apply sum_congr rfl
    intro xa _
    rw [sum_pairs]
    all_goals simp
  · intro p
    simp
  · intro x y a
    simp
  · intro x y z
    simp

/-- The actual typed game's success bounds the conditional cross-test failure. -/
theorem cross_failure_le (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ)
    {ε : ℝ}
    (hfail : 1 - Ψ.povmValue (TypedEstimates.parsedGame E X Z P L projectPauli D DP)
      MA MB ≤ ε) :
    Ψ.condFail (TypedEstimates.parsedGame E X Z P L projectPauli D DP) MA MB
      (QuestionType.introspect false, 0) (QuestionType.introspect true, 0) ≤
        (TypeGraph.edges E X Z ℓ).card * ε := by
  have hμ := TypedPresentation.mu_cross_introspect E X Z P
    (TypedEstimates.questionCheck L X Z projectPauli D DP)
  have hc : (0 : ℝ) < (TypeGraph.edges E X Z ℓ).card := by
    exact_mod_cast (TypeGraph.edges_nonempty E X Z ℓ).card_pos
  have hpos : 0 < (TypedEstimates.parsedGame E X Z P L projectPauli D DP).μ
      (QuestionType.introspect false, 0) (QuestionType.introspect true, 0) := by
    rw [TypedEstimates.parsedGame, hμ]
    positivity
  have h := Ψ.condFail_le_div hΨ hfail hpos
  change _ ≤ ε / (TypedPresentation.game E X Z ℓ P
    (TypedEstimates.questionCheck L X Z projectPauli D DP)).μ _ _ at h
  rw [hμ, div_inv_eq_mul, mul_comm] at h
  exact h

variable [StarProper 𝒜] [StarProper ℬ]

/-- Terminal pair effects of product form identify the conditional value exactly, in the
register model. No premise about the other parsed constructors is needed: the decider rejects
them. -/
theorem condWin_cross_readout (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (QA : (ι → F) → A → 𝒜) (QB : (ι → F) → A → ℬ)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    (hA : ∀ y a, (MA (QuestionType.introspect false, 0)).op (.pair y a) =
      conditionalReadout (L false).eval QA (y, a))
    (hB : ∀ y a, (MB (QuestionType.introspect true, 0)).op (.pair y a) =
      conditionalReadout (L true).eval QB (y, a)) :
    (Ξ.reg (ι → F)).condWin (TypedEstimates.parsedGame E X Z P L projectPauli D DP) MA MB
      (QuestionType.introspect false, 0) (QuestionType.introspect true, 0) =
        readoutAcceptance (L false).eval (L true).eval Ξ QA QB D := by
  rw [condWin_cross_eq]
  simp_rw [hA, hB]
  rfl

/-- **The final extraction step from the actual game.** Given the product forms
produced by the hiding induction, near-perfect typed play constructs a legal
original strategy in exactly the auxiliary model, with explicit loss `|E| ε`. -/
theorem exists_strategy_of_terminal_form
    (G : Game (ι → F) (ι → F) A A)
    (hμ : ∀ x y, G.μ x y = CL.clDist (L false).eval (L true).eval x y)
    (hD : G.D = D) (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (QA : (ι → F) → A → 𝒜) (QB : (ι → F) → A → ℬ)
    (hQA : ∀ x, IsPVMIn (QA x)) (hQB : ∀ y, IsPVMIn (QB y))
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    (hA : ∀ y a, (MA (QuestionType.introspect false, 0)).op (.pair y a) =
      conditionalReadout (L false).eval QA (y, a))
    (hB : ∀ y a, (MB (QuestionType.introspect true, 0)).op (.pair y a) =
      conditionalReadout (L true).eval QB (y, a))
    {ε : ℝ} (hfail :
      1 - (Ξ.reg (ι → F)).povmValue (TypedEstimates.parsedGame E X Z P L projectPauli D DP)
        MA MB ≤ ε) :
    ∃ S : Ξ.ProjStrat G, 1 - (TypeGraph.edges E X Z ℓ).card * ε ≤ S.value := by
  have hstate : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  have hfail' := cross_failure_le E X Z P L projectPauli D DP
    (Ξ.reg (ι → F)) hstate MA MB hfail
  rw [BipartiteModel.condFail,
    condWin_cross_readout E X Z P L projectPauli D DP Ξ QA QB MA MB hA hB] at hfail'
  obtain ⟨S, hval⟩ := exists_strategy_of_readoutAcceptance G
    (L false).eval (L true).eval
    (fun x y => (hμ x y).trans (sampled_dist_eq_clDist _ _ x y).symm)
    Ξ hΞ QA QB hQA hQB
  refine ⟨S, ?_⟩
  rw [hval, hD]
  linarith

variable [StarModule ℂ 𝒜] [StarModule ℂ ℬ]

/-- **Quantitative terminal extraction.** The induction need only approximate
the pair readouts in summed squared state distance. Its two errors cost exactly
`2 sqrt(deltaA) + 2 sqrt(deltaB)` after the cross-test's `|E| epsilon` loss.
The actual measurements may have effects on all malformed constructors. -/
theorem exists_strategy_of_approx_terminal_form
    (G : Game (ι → F) (ι → F) A A)
    (hμ : ∀ x y, G.μ x y = CL.clDist (L false).eval (L true).eval x y)
    (hD : G.D = D) (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (QA : (ι → F) → A → 𝒜) (QB : (ι → F) → A → ℬ)
    (hQA : ∀ x, IsPVMIn (QA x)) (hQB : ∀ y, IsPVMIn (QB y))
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    (hMA : IsPVMIn (MA (QuestionType.introspect false, 0)).op)
    (hMB : IsPVMIn (MB (QuestionType.introspect true, 0)).op)
    {ε δA δB : ℝ} (hfail :
      1 - (Ξ.reg (ι → F)).povmValue (TypedEstimates.parsedGame E X Z P L projectPauli D DP)
        MA MB ≤ ε)
    (hA : ∑ a, (Ξ.reg (ι → F)).stateSqNorm
      ((MA (QuestionType.introspect false, 0)).op a - pairReadout (L false).eval QA a) ≤ δA)
    (hB : ∑ b, (Ξ.reg (ι → F)).swap.stateSqNorm
      ((MB (QuestionType.introspect true, 0)).op b - pairReadout (L true).eval QB b) ≤ δB) :
    ∃ S : Ξ.ProjStrat G,
      1 - ((TypeGraph.edges E X Z ℓ).card * ε +
        2 * Real.sqrt δA + 2 * Real.sqrt δB) ≤ S.value := by
  have hn : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  let Dt := TypedEstimates.questionCheck L X Z projectPauli D DP
    (QuestionType.introspect false, (0 : κ → ZMod 2)) (QuestionType.introspect true, 0)
  let IA := pairReadout (PauliAnswer := PauliAnswer) (L false).eval QA
  let IB := pairReadout (PauliAnswer := PauliAnswer) (L true).eval QB
  have hIA : IsPVMIn IA := pairReadout_isPVM _ _ hQA
  have hIB : IsPVMIn IB := pairReadout_isPVM _ _ hQB
  have hid : testAcceptance (Ξ.reg (ι → F)) Dt IA IB =
      readoutAcceptance (L false).eval (L true).eval Ξ QA QB D := by
    exact condWin_cross_readout E X Z P L projectPauli D DP Ξ QA QB
      (fun _ => hIA.toPOVMIn) (fun _ => hIB.toPOVMIn) (fun _ _ => rfl) (fun _ _ => rfl)
  have hc := testAcceptance_stability (Ξ.reg (ι → F)) hn Dt
    (fun a => (MA (QuestionType.introspect false, 0)).op a) IA
    (fun b => (MB (QuestionType.introspect true, 0)).op b) IB
    hMA hIA hMB hIB hA hB
  rw [hid] at hc
  have hf := cross_failure_le E X Z P L projectPauli D DP (Ξ.reg (ι → F)) hn MA MB hfail
  change 1 - testAcceptance (Ξ.reg (ι → F)) Dt _ _ ≤ _ at hf
  obtain ⟨S, hval⟩ := exists_strategy_of_readoutAcceptance G
    (L false).eval (L true).eval
    (fun x y => (hμ x y).trans (sampled_dist_eq_clDist _ _ x y).symm)
    Ξ hΞ QA QB hQA hQB
  refine ⟨S, ?_⟩
  rw [hval, hD]
  have hc' := (abs_le.mp hc).2
  linarith

/-- The complete final extraction calculation after Pauli state approximation
and hiding measurement approximation. All three errors are paid explicitly. -/
theorem exists_strategy_of_state_and_terminal_approx
    (G : Game (ι → F) (ι → F) A A)
    (hμ : ∀ x y, G.μ x y = CL.clDist (L false).eval (L true).eval x y)
    (hD : G.D = D) (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (φ : (Ξ.reg (ι → F)).H) (hφ : ‖φ‖ = 1)
    (QA : (ι → F) → A → 𝒜) (QB : (ι → F) → A → ℬ)
    (hQA : ∀ x, IsPVMIn (QA x)) (hQB : ∀ y, IsPVMIn (QB y))
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    (hMA : ∀ q, IsPVMIn (MA q).op) (hMB : ∀ q, IsPVMIn (MB q).op)
    {ε η δA δB : ℝ} (hfail :
      1 - ((Ξ.reg (ι → F)).withState φ).povmValue
        (TypedEstimates.parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (hstate : ‖φ - (Ξ.reg (ι → F)).ψ‖ ^ 2 ≤ η)
    (hA : ∑ a, (Ξ.reg (ι → F)).stateSqNorm
      ((MA (QuestionType.introspect false, 0)).op a - pairReadout (L false).eval QA a) ≤ δA)
    (hB : ∑ b, (Ξ.reg (ι → F)).swap.stateSqNorm
      ((MB (QuestionType.introspect true, 0)).op b - pairReadout (L true).eval QB b) ≤ δB) :
    ∃ S : Ξ.ProjStrat G,
      1 - ((TypeGraph.edges E X Z ℓ).card * (ε + 2 * Real.sqrt η) +
        2 * Real.sqrt δA + 2 * Real.sqrt δB) ≤ S.value := by
  have hn : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  have hfail' := povmValue_failure_transfer ((Ξ.reg (ι → F)).withState φ)
    (TypedEstimates.parsedGame E X Z P L projectPauli D DP) (Ξ.reg (ι → F)).ψ hφ hn
    MA MB hMA hMB hfail hstate
  exact exists_strategy_of_approx_terminal_form E X Z P L projectPauli D DP
    G hμ hD Ξ hΞ QA QB hQA hQB MA MB (hMA _) (hMB _) hfail' hA hB

end MIPRE.Introspection.TypedExtraction

end

end

/- MIPRE.Foundations.Introspection.ConditionalNormalizerMirror -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Exact mirror transfer for the conditional ideal family

Primitive fine and prefix mirrors imply the mirror identity for the keyed
conditional ideal family. Consequently the one-party replacement estimate is
also the cross-party error needed by the hiding induction.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): an exact mirror of the first
player's operator `P` by the second player's `R` is the identity of vectors
`π (πA P) ψ = π (πB R) ψ`, the form in which the register model supplies it
(`BipartiteModel.reg_mirror`, `mirror_expand`); in the tensor-product model it is
`aOp P *ᵥ ψ = bOp R *ᵥ ψ`. Coarse-graining is `fibSumIn`, and `A ⊗ B` is `πA A * πB B`.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Classical

set_option linter.unusedSectionVars false

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
variable {I Y Z : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

/-- Exact mirrors are preserved by coarse-graining both families along the same map. -/
theorem fibSum_mirror (P : I → 𝒜) (R : I → ℬ)
    (h : ∀ i, Ψ.π (Ψ.πA (P i)) Ψ.ψ = Ψ.π (Ψ.πB (R i)) Ψ.ψ) (f : I → Z) (z : Z) :
    Ψ.π (Ψ.πA (fibSumIn P f z)) Ψ.ψ = Ψ.π (Ψ.πB (fibSumIn R f z)) Ψ.ψ := by
  simp only [fibSumIn, map_sum, _root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => h i

/-- Mirrors reverse multiplication order; commutation of the ideal prefix and
fine projectors restores the order defining the conditional ideal. -/
theorem conditionalIdeal_mirror (P : I → 𝒜) (R : I → ℬ) (Q : Y → 𝒜) (S : Y → ℬ)
    (f : Y → I → Z)
    (hP : ∀ i, Ψ.π (Ψ.πA (P i)) Ψ.ψ = Ψ.π (Ψ.πB (R i)) Ψ.ψ)
    (hQ : ∀ y, Ψ.π (Ψ.πA (Q y)) Ψ.ψ = Ψ.π (Ψ.πB (S y)) Ψ.ψ)
    (hc : ∀ y i, Commute (S y) (R i)) (p : Y × Z) :
    Ψ.π (Ψ.πA (conditionalIdeal P Q f p)) Ψ.ψ =
      Ψ.π (Ψ.πB (conditionalIdeal R S f p)) Ψ.ψ := by
  have hAB (a : 𝒜) (b : ℬ) (v : Ψ.H) :
      Ψ.π (Ψ.πA a) (Ψ.π (Ψ.πB b) v) = Ψ.π (Ψ.πB b) (Ψ.π (Ψ.πA a) v) := by
    rw [← mul_apply_eq_comp, ← map_mul, (Ψ.commute a b).eq, map_mul,
      mul_apply_eq_comp]
  unfold conditionalIdeal
  rw [(commute_fibSum_right R S hc (f p.1) p.1 p.2).eq]
  simp only [map_mul, mul_apply_eq_comp]
  rw [fibSum_mirror Ψ P R hP, hAB, hQ]

/-- An exact mirror changes a cross-party distance into a same-party distance. -/
theorem xSqNorm_eq_bOp_distance_of_mirror (P : 𝒜) (Q B : ℬ)
    (h : Ψ.π (Ψ.πA P) Ψ.ψ = Ψ.π (Ψ.πB Q) Ψ.ψ) :
    Ψ.xSqNorm P B = Ψ.snorm (Ψ.πB B - Ψ.πB Q) ^ 2 := by
  rw [BipartiteModel.xSqNorm, BipartiteModel.xNorm, StateModel.snorm, StateModel.snorm, Op.snorm,
    Op.snorm, map_sub, map_sub, _root_.sub_apply, _root_.sub_apply, h,
    norm_sub_rev]

/-- The conditional replacement gives the cross-party ideal estimate whenever
the primitive ideal families have their exact EPR mirrors. -/
theorem conditional_coarse_ideal_replacement_mirror [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    [PartialOrder ℬ] [StarOrderedRing ℬ] (hΨ : ‖Ψ.ψ‖ = 1)
    (M P : I → 𝒜) (R : I → ℬ) (Q : Y → 𝒜) (S : Y → ℬ)
    (B : Y × Z → ℬ) (f : Y → I → Z)
    (hM : IsPVMIn M) (hR : IsPVMIn R) (hS : IsPVMIn S)
    (hc : ∀ y i, Commute (S y) (R i))
    (hP : ∀ i, Ψ.π (Ψ.πA (P i)) Ψ.ψ = Ψ.π (Ψ.πB (R i)) Ψ.ψ)
    (hQ : ∀ y, Ψ.π (Ψ.πA (Q y)) Ψ.ψ = Ψ.π (Ψ.πB (S y)) Ψ.ψ)
    {α η ε : ℝ}
    (hfine : ∑ i, Ψ.xSqNorm (M i) (R i) ≤ ε)
    (hnorm : ∑ y, Ψ.xSqNorm (Q y) (∑ z, B (y, z)) ≤ η)
    (hconditional : ∑ p : Y × Z, Ψ.snorm
      (Ψ.πB (B p) - Ψ.πA (fibSumIn M (f p.1) p.2) * Ψ.πB (∑ z, B (p.1, z))) ^ 2 ≤ α) :
    (∑ p : Y × Z, Ψ.xSqNorm (conditionalIdeal P Q f p) (B p)) ≤
      3 * α + 3 * η + 3 * ε := by
  have hnorm' : ∑ y, Ψ.snorm (Ψ.πB ((∑ z, B (y, z)) - S y)) ^ 2 ≤ η := by
    simpa only [xSqNorm_eq_bOp_distance_of_mirror Ψ _ _ _ (hQ _), map_sub] using hnorm
  have h := conditional_coarse_ideal_replacement Ψ hΨ M R S B f hM hR hS hc
    hfine hnorm' hconditional
  simpa only [xSqNorm_eq_bOp_distance_of_mirror Ψ _ _ _
    (conditionalIdeal_mirror Ψ P R Q S f hP hQ hc _)] using h

end MIPRE.Introspection

end
end

/- MIPRE.Foundations.Introspection.StrategyReplacementRegister -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Reassembly in the original EPR-register ordering

The added register belongs to Alice's auxiliary space. The shared state is
exactly the original EPR factor tensored with that extended auxiliary state.
These definitions construct the actual strategy on finite registers and
preserve all nonselected measurements under the displayed reassociation.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the replacement lives on the
one-sided extension `(Ξ.reg I).expandA t₀` of the register model, and the reassociation is the
local isometry `regExchange` onto `(Ξ.expandA t₀).reg I`, which exchanges the fresh ancilla with
the register on the first player's side (`BipartiteModel.exchange`).
-/

noncomputable section
namespace MIPRE.Introspection

open Finset Matrix Classical
set_option linter.unusedSectionVars false

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜]
  [StarOrderedRing 𝒜] [StarProper 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ ℬ]
  [StarProper ℬ]
  (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
variable {X Y A B C I T : Type*}
  [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]
  [Fintype I] [DecidableEq I]
  [Fintype T] [DecidableEq T]

/-- The reassociation: the fresh ancilla of the register model, exchanged with the register, is
an ancilla of the auxiliary model. -/
abbrev regExchange (t₀ : T) : BipartiteModel.LocalIsometry ((Ξ.reg I).expandA t₀) ((Ξ.expandA t₀).reg I) :=
  Ξ.exchange t₀ (registerEPR I)

/-- Reassociation places the fresh fixed ancilla entirely in the auxiliary
state and leaves the EPR factor literally unchanged. -/
theorem regExchange_W_ψ (t₀ : T) :
    (regExchange (I := I) Ξ t₀).W ((Ξ.reg I).expandA t₀).ψ = ((Ξ.expandA t₀).reg I).ψ :=
  Ξ.exchange_W_ψ t₀ (registerEPR I)

/-- The new actual question-indexed family in the original register-first
ordering. -/
def registeredReplacement (MA : X → POVMIn A (Matrix I I 𝒜)) (q : X)
    (R : POVMIn A (Matrix T T (Matrix I I 𝒜))) : X → POVMIn A (Matrix I I (Matrix T T 𝒜)) :=
  fun x => (replaceExtended MA q R x).pushforward BipartiteModel.layerSwap BipartiteModel.layerSwap_one

@[simp] theorem registeredReplacement_at (MA : X → POVMIn A (Matrix I I 𝒜)) (q : X)
    (R : POVMIn A (Matrix T T (Matrix I I 𝒜))) :
    registeredReplacement MA q R q = R.pushforward BipartiteModel.layerSwap BipartiteModel.layerSwap_one := by
  simp only [registeredReplacement, replaceExtended_at]

theorem registeredReplacement_other (MA : X → POVMIn A (Matrix I I 𝒜)) (q x : X)
    (R : POVMIn A (Matrix T T (Matrix I I 𝒜))) (hx : x ≠ q) :
    registeredReplacement MA q R x =
      (POVMIn.ampA (T := T) (MA x)).pushforward BipartiteModel.layerSwap BipartiteModel.layerSwap_one := by
  simp only [registeredReplacement, replaceExtended_other MA q x R hx]

theorem registeredReplacement_isPVM (MA : X → POVMIn A (Matrix I I 𝒜)) (q : X)
    (R : POVMIn A (Matrix T T (Matrix I I 𝒜)))
    (hMA : ∀ x, IsPVMIn (MA x).op) (hR : IsPVMIn R.op) (x : X) :
    IsPVMIn (registeredReplacement MA q R x).op :=
  POVMIn.isPVMIn_pushforward _ _ (replaceExtended_isPVM MA q R hMA hR x)

/-- The registered replacement and its unreassociated version have exactly
the same value, for every game. -/
theorem registeredReplacement_value_eq (G : Game X Y A B) (t₀ : T)
    (MA : X → POVMIn A (Matrix I I 𝒜)) (MB : Y → POVMIn B (Matrix I I ℬ)) (q : X)
    (R : POVMIn A (Matrix T T (Matrix I I 𝒜))) :
    ((Ξ.expandA t₀).reg I).povmValue G (registeredReplacement MA q R) MB =
      ((Ξ.reg I).expandA t₀).povmValue G (replaceExtended MA q R) MB := by
  have h := BipartiteModel.LocalIsometry.povmValue_pushforward (regExchange_W_ψ Ξ t₀)
    BipartiteModel.layerSwap_one rfl G (replaceExtended MA q R) MB
  refine Eq.trans ?_ h
  congr 1

variable [Nonempty I]

/-- The fixed auxiliary extension is normalized, hence gives the actual
normalized EPR-plus-auxiliary state of the next strategy. -/
theorem norm_reg_expandA_ψ (hΞ : ‖Ξ.ψ‖ = 1) (t₀ : T) : ‖((Ξ.expandA t₀).reg I).ψ‖ = 1 := by
  rw [BipartiteModel.norm_reg_ψ, BipartiteModel.norm_expandA_ψ, hΞ]

/-- A concrete legal strategy on the new register state. -/
def registeredReplacementStrategy (G : Game X Y A B) (hΞ : ‖Ξ.ψ‖ = 1) (t₀ : T)
    (MA : X → POVMIn A (Matrix I I 𝒜)) (MB : Y → POVMIn B (Matrix I I ℬ)) (q : X)
    (R : POVMIn A (Matrix T T (Matrix I I 𝒜)))
    (hMA : ∀ x, IsPVMIn (MA x).op) (hMB : ∀ y, IsPVMIn (MB y).op) (hR : IsPVMIn R.op) :
    ((Ξ.expandA t₀).reg I).ProjStrat G where
  PA := registeredReplacement MA q R
  PB := MB
  projA := registeredReplacement_isPVM MA q R hMA hR
  projB := hMB
  ψ_unit := norm_reg_expandA_ψ Ξ hΞ t₀

theorem registeredReplacementStrategy_value (G : Game X Y A B) (hΞ : ‖Ξ.ψ‖ = 1) (t₀ : T)
    (MA : X → POVMIn A (Matrix I I 𝒜)) (MB : Y → POVMIn B (Matrix I I ℬ)) (q : X)
    (R : POVMIn A (Matrix T T (Matrix I I 𝒜)))
    (hMA : ∀ x, IsPVMIn (MA x).op) (hMB : ∀ y, IsPVMIn (MB y).op) (hR : IsPVMIn R.op) :
    (registeredReplacementStrategy Ξ G hΞ t₀ MA MB q R hMA hMB hR).value =
      ((Ξ.reg I).expandA t₀).povmValue G (replaceExtended MA q R) MB :=
  registeredReplacement_value_eq Ξ G t₀ MA MB q R

/-- Quantitative value preservation of the actual registered strategy,
including its finite-dimensional packaging. -/
theorem registeredReplacementStrategy_value_loss (G : Game X Y A B) (hΞ : ‖Ξ.ψ‖ = 1) (t₀ : T)
    (MA : X → POVMIn A (Matrix I I 𝒜)) (MB : Y → POVMIn B (Matrix I I ℬ)) (q : X)
    (M : POVMIn C (Matrix I I 𝒜)) (R : POVMIn C (Matrix T T (Matrix I I 𝒜))) (f : C → A)
    (hMA : ∀ x, IsPVMIn (MA x).op) (hMB : ∀ y, IsPVMIn (MB y).op)
    (hselected : MA q = M.map f) (hM : IsPVMIn M.op) (hR : IsPVMIn R.op) {δ : ℝ}
    (hd : ∑ c, ((Ξ.reg I).expandA t₀).stateSqNorm ((diagonal fun _ => M.op c) - R.op c) ≤ δ) :
    |(Ξ.reg I).povmValue G MA MB -
      (registeredReplacementStrategy Ξ G hΞ t₀ MA MB q (R.map f) hMA hMB
        (POVMIn.isPVMIn_map hR f)).value| ≤ 2*Real.sqrt δ := by
  rw [registeredReplacementStrategy_value]
  exact replaceExtended_value (Ξ.reg I) G (by rw [BipartiteModel.norm_reg_ψ, hΞ]) t₀ MA MB q
    M R f hselected hM hR hMB hd

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.SourcePaddingQueries -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Queries for source padding at unchanged depth

The extra zero register is consumed at the first factor. Linear queries are
the original queries extended by zero; subsequent factor queries have no
extra coordinates. These equations hold for arbitrary prefixes.
-/

noncomputable section
namespace MIPRE.Introspection.SourcePadding
open Finset Classical CL

variable {F I J : Type*} [Field F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem pull_proj_union_compl (e : I ↪ J) (S : Finset I) (O : Finset J)
    (hO : Disjoint (univ.map e) O) (x : J → F) :
    pull e (proj (S.map e ∪ O)ᶜ x) = proj Sᶜ (pull e x) := by
  funext i
  have hi : e i ∉ O := Finset.disjoint_left.mp hO (by simp)
  simp [pull, hi]

/-- Every padded marginal is the original marginal extended by zero. -/
theorem eval_truncate_embed_zeroOn (e : I ↪ J) {ℓ : ℕ} (P : CLFun F I ℓ)
    (O : Finset J) (hO : Disjoint (univ.map e) O) (j : ℕ) (x : J → F) :
    (((P.embed e).directSum (CLFun.zeroOn O ℓ)).truncate j).eval x =
      push e ((P.truncate j).eval (pull e x)) := by
  induction j generalizing ℓ P O x with
  | zero => simp
  | succ j ih =>
    cases P with
    | zero => simp [CLFun.embed, CLFun.zeroOn, CLFun.eval_truncate_zero]
    | cons S L next =>
      simp only [CLFun.embed, CLFun.zeroOn, CLFun.directSum_cons,
        CLFun.truncate_succ_cons, CLFun.eval_cons, RegLinear.directSum_apply,
        RegLinear.zero_apply, add_zero, RegLinear.embed_apply]
      rw [proj_push, L.proj_apply, pull_push,
        ih _ ∅ (by simp), pull_proj_union_compl e S O hO, push_add]

theorem depthFamily_eval_truncate {ℓ : ℕ} (e : I ↪ J) (L : Bool → CLFun F I ℓ)
    (w : Bool) (j : ℕ) (x : J → F) :
    ((depthFamily e L w).truncate j).eval x =
      push e (((L w).truncate j).eval (pull e x)) :=
  eval_truncate_embed_zeroOn e (L w) _
    (Finset.disjoint_left.mpr fun i hi hci => (Finset.mem_compl.mp hci) hi) j x

theorem pull_attained_prefix {ℓ : ℕ} (e : I ↪ J) (L : Bool → CLFun F I ℓ)
    (w : Bool) (j : ℕ) (u : J → F)
    (hu : ∃ x, u = ((depthFamily e L w).truncate j).eval x) :
    ∃ x, pull e u = ((L w).truncate j).eval x := by
  obtain ⟨x, rfl⟩ := hu
  refine ⟨pull e x, ?_⟩
  rw [depthFamily_eval_truncate, pull_push]

/-- Zero padding does not change any source linear map query. -/
theorem mapOfPrefix_embed_zeroOn (e : I ↪ J) {ℓ : ℕ} (P : CLFun F I ℓ)
    (O : Finset J) (hO : Disjoint (univ.map e) O) (j : ℕ) (u y : J → F) :
    ((P.embed e).directSum (CLFun.zeroOn O ℓ)).mapOfPrefix j u y =
      push e (P.mapOfPrefix j (pull e u) (pull e y)) := by
  induction P generalizing O j u with
  | zero => simp [CLFun.embed, CLFun.zeroOn]
  | cons S L next ih =>
    cases j with
    | zero =>
      simp [CLFun.embed, CLFun.zeroOn, RegLinear.directSum_apply]
    | succ j =>
      simp only [CLFun.embed, CLFun.zeroOn, CLFun.directSum_cons,
        CLFun.mapOfPrefix_cons_succ]
      rw [proj_proj_of_subset Finset.subset_union_left, pull_proj,
        ih _ ∅ (by simp), pull_proj_union_compl e S O hO]

/-- Only the first source factor also consumes the unused coordinates. -/
theorem factorOfPrefix_embed_zeroOn (e : I ↪ J) {ℓ : ℕ} (P : CLFun F I ℓ)
    (O : Finset J) (hO : Disjoint (univ.map e) O) (j : ℕ) (u : J → F) :
    ((P.embed e).directSum (CLFun.zeroOn O ℓ)).factorOfPrefix j u =
      (P.factorOfPrefix j (pull e u)).map e ∪ (if ℓ = 0 ∨ j ≠ 0 then ∅ else O) := by
  induction P generalizing O j u with
  | zero => simp [CLFun.embed, CLFun.zeroOn]
  | cons S L next ih =>
    cases j with
    | zero => simp [CLFun.embed, CLFun.zeroOn]
    | succ j =>
      simp only [CLFun.embed, CLFun.zeroOn, CLFun.directSum_cons,
        CLFun.factorOfPrefix_cons_succ]
      rw [proj_proj_of_subset Finset.subset_union_left, pull_proj,
        ih _ ∅ (by simp), pull_proj_union_compl e S O hO]
      simp

theorem depthFamily_mapOfPrefix {ℓ : ℕ} (e : I ↪ J) (L : Bool → CLFun F I ℓ)
    (w : Bool) (j : ℕ) (u y : J → F) :
    (depthFamily e L w).mapOfPrefix j u y =
      push e ((L w).mapOfPrefix j (pull e u) (pull e y)) := by
  exact mapOfPrefix_embed_zeroOn e (L w) _
    (Finset.disjoint_left.mpr fun i hi hci => (Finset.mem_compl.mp hci) hi) j u y

theorem depthFamily_factorOfPrefix {ℓ : ℕ} (e : I ↪ J) (L : Bool → CLFun F I ℓ)
    (hℓ : 0 < ℓ) (w : Bool) (j : ℕ) (u : J → F) :
    (depthFamily e L w).factorOfPrefix j u =
      ((L w).factorOfPrefix j (pull e u)).map e ∪
        (if j = 0 then (univ.map e)ᶜ else ∅) := by
  rw [depthFamily, family, factorOfPrefix_embed_zeroOn e (L w) _
    (Finset.disjoint_left.mpr fun i hi hci => (Finset.mem_compl.mp hci) hi)]
  by_cases hj : j = 0 <;> simp [hj, Nat.ne_of_gt hℓ]

end MIPRE.Introspection.SourcePadding
end

end

/- MIPRE.Foundations.Introspection.AdaptiveDilationTransport -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Conditional Naimark projectors in adaptive register coordinates

A residual dilation is pulled back through the actual coordinate split.
Compression and reassociation are exact, and the next linear-map readout is
retained as an explicit tensor factor of the new projective measurement.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the coordinate split is the
local isometry `regSplit e` extended along the one-sided ancilla (`LocalIsometry.expandA`), the
compression is the entry at the fixed ancilla state, and the reassociation is `regExchange`.
-/

noncomputable section
namespace MIPRE

open Finset Matrix Classical
set_option linter.unusedSectionVars false

namespace Introspection

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
variable {V I R Y A T : Type*}
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]
  [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]

theorem map_regSplitHom_one (e : V ≃ I × R) :
    (1 : Matrix T T (Matrix I I (Matrix R R 𝒜))).map (regSplitHom e) = 1 :=
  Matrix.map_one _ (map_zero _) (regSplitHom_one e)

/-- The conditional joint PVM on the original remaining register plus one
fixed ancilla. -/
def transportedConditionalDilation (e : V ≃ I × R) (Z : Y → Matrix I I ℂ)
    (P : Y → A → Matrix T T (Matrix R R 𝒜)) (p : Y × A) : Matrix T T (Matrix V V 𝒜) :=
  (conditionalDilationOp Z P p).map (regSplitHom e)

theorem transportedConditionalDilation_isPVM (e : V ≃ I × R)
    (Z : Y → Matrix I I ℂ) (hZ : IsPVM Z)
    (P : Y → A → Matrix T T (Matrix R R 𝒜))
    (hP : ∀ y, IsPVMIn (P y)) : IsPVMIn (transportedConditionalDilation e Z P) := by
  have h1 : BipartiteModel.mapMatrixHom (regSplitHom e)
      (1 : Matrix T T (Matrix I I (Matrix R R 𝒜))) = 1 := map_regSplitHom_one e
  exact (conditionalDilationOp_isPVM Z hZ P hP).pushforward h1

theorem transportedConditionalDilation_compress (e : V ≃ I × R) (t₀ : T)
    (Z : Y → Matrix I I ℂ) (P : Y → A → Matrix T T (Matrix R R 𝒜)) (Q : Y → A → Matrix R R 𝒜)
    (hk : ∀ y a, P y a t₀ t₀ = Q y a) (p : Y × A) :
    transportedConditionalDilation e Z P p t₀ t₀ = regSplitHom e (smulKron (Q p.1 p.2) (Z p.1)) := by
  rw [transportedConditionalDilation, map_apply, conditionalDilationOp_compress t₀ Z P Q hk]

/-- The same PVM with the fresh ancilla absorbed into the auxiliary register. -/
def reassociatedConditionalDilation (e : V ≃ I × R) (Z : Y → Matrix I I ℂ)
    (P : Y → A → Matrix T T (Matrix R R 𝒜)) (p : Y × A) : Matrix V V (Matrix T T 𝒜) :=
  BipartiteModel.layerSwap (transportedConditionalDilation e Z P p)

theorem reassociatedConditionalDilation_isPVM (e : V ≃ I × R)
    (Z : Y → Matrix I I ℂ) (hZ : IsPVM Z)
    (P : Y → A → Matrix T T (Matrix R R 𝒜))
    (hP : ∀ y, IsPVMIn (P y)) : IsPVMIn (reassociatedConditionalDilation e Z P) :=
  (transportedConditionalDilation_isPVM e Z hZ P hP).pushforward BipartiteModel.layerSwap_one

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜] [PartialOrder ℬ]
  [StarOrderedRing ℬ] [StarModule ℂ ℬ] [StarProper ℬ] (Ξ : BipartiteModel 𝒞 𝒜 ℬ)

/-- Reassociation transports the squared error exactly to the new register
state, with no state replacement or dimension factor. -/
theorem stateSqNorm_reassociated_extVecA (t₀ : T) (M : Matrix T T (Matrix V V 𝒜)) :
    ((Ξ.expandA t₀).reg V).stateSqNorm (BipartiteModel.layerSwap M) =
      ((Ξ.reg V).expandA t₀).stateSqNorm M :=
  BipartiteModel.LocalIsometry.stateSqNorm_of_W_ψ (regExchange_W_ψ Ξ t₀) M

end Introspection

end MIPRE
end

end


