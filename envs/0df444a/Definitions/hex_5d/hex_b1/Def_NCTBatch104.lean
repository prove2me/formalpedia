-- Prove2me | Definitions.hex_5d.hex_b1.Def_NCTBatch104
-- name    : NCTBatch104
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:26:03.912861+00:00
-- url     : https://prove2.me/theorems/5db13db7-6bd5-5a7d-9c1b-2fecca75e89b
-- title:
--   Circuit case analysis and the repeated sampler
-- statement:
--   Finite Boolean functions admit circuits. The gate cases are computable in polynomial time. These routines and the cost accounting of the repeated sampler allow the repetition procedure to be implemented by verifier programs.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Repeat/SamplerCost.lean
--   Companion modules in the same revision include MIPRE.Foundations.SAT.Table, MIPRE.Foundations.SAT.GateProg, MIPRE.Foundations.Repeat.RepSampler.

import Definitions.hex_6e.hex_54.Def_NCTBatch083
import Definitions.hex_b5.hex_c5.Def_NCTBatch081
import Definitions.hex_10.hex_86.Def_NCTBatch093
import Definitions.hex_0b.hex_39.Def_NCTSof11
import Definitions.hex_3e.hex_2b.Def_NCTCompose01
import Definitions.hex_26.hex_f0.Def_NCTBatch028
import Definitions.hex_d5.hex_51.Def_NCTSof14

/- MIPRE.Foundations.SAT.Table -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Every Boolean function has a circuit

The formula of a Boolean function on `N` bits from its truth table (`Fml.table`): a mux tree
on the bits, of size at most `7 · 2^N`. Its circuit is well-formed (`Fml.toCircuit_wellFormed`)
and computes the function (`Fml.eval_table`). This is how the check circuit of the
Cook–Levin tableau of the interpreter machine is obtained: from the truth table of the
local check predicate, as in the paper's `lem:pack-check-size`
(`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.SAT

namespace Fml

/-- The formula of a Boolean function on `N` bits: a mux tree on the bits, the leaves being
the entries of the truth table. -/
def table : (N : ℕ) → ((Fin N → Bool) → Bool) → Fml
  | 0, f => const (f Fin.elim0)
  | N + 1, f =>
    or (and (inp N) (table N fun x => f (Fin.snoc x true)))
      (and (not (inp N)) (table N fun x => f (Fin.snoc x false)))

theorem eval_table : ∀ (N : ℕ) (f : (Fin N → Bool) → Bool) (x : ℕ → Bool),
    (table N f).eval x = f fun i => x i
  | 0, f, x => by
    simp only [table, eval]
    congr
    funext i
    exact i.elim0
  | N + 1, f, x => by
    simp only [table, eval, eval_table N]
    have hsnoc : ∀ b : Bool, x N = b →
        (Fin.snoc (fun i : Fin N => x i) b : Fin (N + 1) → Bool) = fun i : Fin (N + 1) => x i := by
      intro b hb
      funext i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simp [Fin.snoc_castSucc]
      · simp [Fin.snoc_last, hb]
    cases hx : x N with
    | false => simp [hsnoc false hx]
    | true => simp [hsnoc true hx]

theorem table_inputsLt : ∀ (N : ℕ) (f : (Fin N → Bool) → Bool), (table N f).InputsLt N
  | 0, _ => trivial
  | N + 1, f => by
    refine ⟨⟨Nat.lt_succ_self N, (table_inputsLt N _).mono (Nat.le_succ N)⟩,
      Nat.lt_succ_self N, (table_inputsLt N _).mono (Nat.le_succ N)⟩

theorem size_table : ∀ (N : ℕ) (f : (Fin N → Bool) → Bool), (table N f).size + 6 ≤ 7 * 2 ^ N
  | 0, _ => by simp [table, size]
  | N + 1, f => by
    simp only [table, size]
    have h1 := size_table N fun x => f (Fin.snoc x true)
    have h2 := size_table N fun x => f (Fin.snoc x false)
    rw [Nat.pow_succ]
    omega

/-- **Every Boolean function on `N` bits is computed by a well-formed circuit on `N` inputs**
of at most `7 · 2^N` gates. -/
theorem exists_circuit (N : ℕ) (f : (Fin N → Bool) → Bool) :
    ∃ C : Circuit, C.WellFormed ∧ C.inputs = N ∧ C.size ≤ 7 * 2 ^ N ∧
      ∀ x : Fin N → Bool, C.evalBits (List.ofFn x) = f x := by
  refine ⟨(table N f).toCircuit N, toCircuit_wellFormed _ (table_inputsLt N f), rfl,
    by rw [toCircuit_size]; have := size_table N f; omega, fun x => ?_⟩
  rw [evalBits_toCircuit, eval_table]
  congr
  funext i
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt]
  rfl

end Fml

end MIPRE.SAT

end

/- MIPRE.Foundations.SAT.GateProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-!
# Polynomial-time case analysis on circuit gates

Unlike formula nodes, AND and OR gates carry two binary wire indices and NOT
carries one. Dispatch retains those payloads and charges for copying them.
-/

namespace MIPRE.SAT

open Cost Polynomial

namespace GateDispatch

def callPayload (d : ℕ) (F : Prog) : Prog :=
  .let_ (.cons (.var (d + 2)) (.var (d + 1))) F
def rest4 (Fn : Prog) : Prog := .elim 1 (callPayload 8 Fn) .nil
def rest3 (Fo Fn : Prog) : Prog := .elim 1 (callPayload 6 Fo) (rest4 Fn)
def rest2 (Fa Fo Fn : Prog) : Prog := .elim 1 (callPayload 4 Fa) (rest3 Fo Fn)
def rest1 (Fc Fa Fo Fn : Prog) : Prog := .elim 1 (callPayload 2 Fc) (rest2 Fa Fo Fn)
def tag (Fi Fc Fa Fo Fn : Prog) : Prog := .elim 0 (callPayload 0 Fi) (rest1 Fc Fa Fo Fn)

def program (Fi Fc Fa Fo Fn : Prog) : Prog :=
  .elim 0 .nil (.elim 1 .nil (tag Fi Fc Fa Fo Fn))

theorem program_closed {Fi Fc Fa Fo Fn : Prog} (hi : Fi.WellScoped 1)
    (hc : Fc.WellScoped 1) (ha : Fa.WellScoped 1) (ho : Fo.WellScoped 1) (hn : Fn.WellScoped 1) :
    (program Fi Fc Fa Fo Fn).WellScoped 1 := by
  simp [program, tag, rest1, rest2, rest3, rest4, callPayload, Prog.WellScoped,
    hi.mono (show 1 ≤ 6 by omega) _, hc.mono (show 1 ≤ 8 by omega) _,
    ha.mono (show 1 ≤ 10 by omega) _, ho.mono (show 1 ≤ 12 by omega) _,
    hn.mono (show 1 ≤ 14 by omega) _]

variable {Fi Fc Fa Fo Fn : Prog}

theorem program_input (hf : Fi.WellScoped 1) (ea : Data) (i : ℕ) {r : Data} {t : ℕ}
    (h : Eval [.cons ea (encode i)] Fi r t) :
    Eval [.cons ea (encode (Gate.input i))] (program Fi Fc Fa Fo Fn) r
      (ea.size + esize i + t + 7) := by
  have e := Eval.elim_cons (env := [Data.cons ea (encode (Gate.input i))]) (i := 0) (n := .nil)
    (a := ea) (b := encode (Gate.input i)) (by simp)
    (Eval.elim_cons (i := 1) (n := .nil) (a := .ofNat 0) (b := encode i)
      (by rfl)
      (Eval.elim_nil (i := 0) (c := rest1 Fc Fa Fo Fn) (by simp [Data.ofNat])
          (show Eval _ (callPayload 0 Fi) _ _ from
            Eval.let_ (Eval.cons (Eval.var_of_get (i := 2) (v := ea) (by simp))
              (Eval.var_of_get (i := 1) (v := encode i) (by simp)))
              (Eval.append_of_wellScoped h hf _))))
  exact e.cast_cost (by simp only [esize]; omega)

theorem program_const (hf : Fc.WellScoped 1) (ea : Data) (b : Bool) {r : Data} {t : ℕ}
    (h : Eval [.cons ea (encode b)] Fc r t) :
    Eval [.cons ea (encode (Gate.const b))] (program Fi Fc Fa Fo Fn) r
      (ea.size + esize b + t + 8) := by
  have e := Eval.elim_cons (env := [Data.cons ea (encode (Gate.const b))]) (i := 0) (n := .nil)
    (a := ea) (b := encode (Gate.const b)) (by simp)
    (Eval.elim_cons (i := 1) (n := .nil) (a := .ofNat 1) (b := encode b)
      (by rfl)
      (Eval.elim_cons (i := 0) (n := callPayload 0 Fi)
          (a := .nil) (b := .ofNat 0) (by simp [Data.ofNat])
          (Eval.elim_nil (i := 1) (c := rest2 Fa Fo Fn) (by simp [Data.ofNat])
          (show Eval _ (callPayload 2 Fc) _ _ from
            Eval.let_ (Eval.cons (Eval.var_of_get (i := 4) (v := ea) (by simp))
              (Eval.var_of_get (i := 3) (v := encode b) (by simp)))
              (Eval.append_of_wellScoped h hf _)))))
  exact e.cast_cost (by simp only [esize]; omega)

theorem program_and (hf : Fa.WellScoped 1) (ea : Data) (u v : ℕ) {r : Data} {t : ℕ}
    (h : Eval [.cons ea (encode (u, v))] Fa r t) :
    Eval [.cons ea (encode (Gate.and u v))] (program Fi Fc Fa Fo Fn) r
      (ea.size + esize (u, v) + t + 9) := by
  have e := Eval.elim_cons (env := [Data.cons ea (encode (Gate.and u v))]) (i := 0) (n := .nil)
    (a := ea) (b := encode (Gate.and u v)) (by simp)
    (Eval.elim_cons (i := 1) (n := .nil) (a := .ofNat 2) (b := encode (u, v))
      (by rfl)
      (Eval.elim_cons (i := 0) (n := callPayload 0 Fi)
          (a := .nil) (b := .ofNat 1) (by simp [Data.ofNat])
          (Eval.elim_cons (i := 1) (n := callPayload 2 Fc)
          (a := .nil) (b := .ofNat 0) (by simp [Data.ofNat])
          (Eval.elim_nil (i := 1) (c := rest3 Fo Fn) (by simp [Data.ofNat])
          (show Eval _ (callPayload 4 Fa) _ _ from
            Eval.let_ (Eval.cons (Eval.var_of_get (i := 6) (v := ea) (by simp))
              (Eval.var_of_get (i := 5) (v := encode (u, v)) (by simp)))
              (Eval.append_of_wellScoped h hf _))))))
  exact e.cast_cost (by simp only [esize]; omega)

theorem program_or (hf : Fo.WellScoped 1) (ea : Data) (u v : ℕ) {r : Data} {t : ℕ}
    (h : Eval [.cons ea (encode (u, v))] Fo r t) :
    Eval [.cons ea (encode (Gate.or u v))] (program Fi Fc Fa Fo Fn) r
      (ea.size + esize (u, v) + t + 10) := by
  have e := Eval.elim_cons (env := [Data.cons ea (encode (Gate.or u v))]) (i := 0) (n := .nil)
    (a := ea) (b := encode (Gate.or u v)) (by simp)
    (Eval.elim_cons (i := 1) (n := .nil) (a := .ofNat 3) (b := encode (u, v))
      (by rfl)
      (Eval.elim_cons (i := 0) (n := callPayload 0 Fi)
          (a := .nil) (b := .ofNat 2) (by simp [Data.ofNat])
          (Eval.elim_cons (i := 1) (n := callPayload 2 Fc)
          (a := .nil) (b := .ofNat 1) (by simp [Data.ofNat])
          (Eval.elim_cons (i := 1) (n := callPayload 4 Fa)
          (a := .nil) (b := .ofNat 0) (by simp [Data.ofNat])
          (Eval.elim_nil (i := 1) (c := rest4 Fn) (by simp [Data.ofNat])
          (show Eval _ (callPayload 6 Fo) _ _ from
            Eval.let_ (Eval.cons (Eval.var_of_get (i := 8) (v := ea) (by simp))
              (Eval.var_of_get (i := 7) (v := encode (u, v)) (by simp)))
              (Eval.append_of_wellScoped h hf _)))))))
  exact e.cast_cost (by simp only [esize]; omega)

theorem program_not (hf : Fn.WellScoped 1) (ea : Data) (u : ℕ) {r : Data} {t : ℕ}
    (h : Eval [.cons ea (encode u)] Fn r t) :
    Eval [.cons ea (encode (Gate.not u))] (program Fi Fc Fa Fo Fn) r
      (ea.size + esize u + t + 11) := by
  have e := Eval.elim_cons (env := [Data.cons ea (encode (Gate.not u))]) (i := 0) (n := .nil)
    (a := ea) (b := encode (Gate.not u)) (by simp)
    (Eval.elim_cons (i := 1) (n := .nil) (a := .ofNat 4) (b := encode u)
      (by rfl)
      (Eval.elim_cons (i := 0) (n := callPayload 0 Fi)
          (a := .nil) (b := .ofNat 3) (by simp [Data.ofNat])
          (Eval.elim_cons (i := 1) (n := callPayload 2 Fc)
          (a := .nil) (b := .ofNat 2) (by simp [Data.ofNat])
          (Eval.elim_cons (i := 1) (n := callPayload 4 Fa)
          (a := .nil) (b := .ofNat 1) (by simp [Data.ofNat])
          (Eval.elim_cons (i := 1) (n := callPayload 6 Fo)
          (a := .nil) (b := .ofNat 0) (by simp [Data.ofNat])
          (Eval.elim_nil (i := 1) (c := .nil) (by simp [Data.ofNat])
          (show Eval _ (callPayload 8 Fn) _ _ from
            Eval.let_ (Eval.cons (Eval.var_of_get (i := 10) (v := ea) (by simp))
              (Eval.var_of_get (i := 9) (v := encode u) (by simp)))
              (Eval.append_of_wellScoped h hf _))))))))
  exact e.cast_cost (by simp only [esize]; omega)

end GateDispatch

namespace PolyTimeFun

variable {α β : Type*} [SizedEncoding α] [SizedEncoding β]

/-- The mathematical branch dispatcher, retaining every gate's payload. -/
def casesGateFun (Fi Fn : α × ℕ → β) (Fc : α × Bool → β)
    (Fa Fo : α × (ℕ × ℕ) → β) : α × Gate → β
  | (a, .input i) => Fi (a, i)
  | (a, .const b) => Fc (a, b)
  | (a, .and u v) => Fa (a, (u, v))
  | (a, .or u v) => Fo (a, (u, v))
  | (a, .not u) => Fn (a, u)

/-- Uniform ambient case analysis on a circuit gate. -/
noncomputable def casesGate (Fi : Cost.PolyTimeFun (α × ℕ) β)
    (Fc : Cost.PolyTimeFun (α × Bool) β) (Fa Fo : Cost.PolyTimeFun (α × (ℕ × ℕ)) β)
    (Fn : Cost.PolyTimeFun (α × ℕ) β) : Cost.PolyTimeFun (α × Gate) β where
  toFun := casesGateFun Fi Fn Fc Fa Fo
  code := GateDispatch.program Fi.code Fc.code Fa.code Fo.code Fn.code
  closed := GateDispatch.program_closed Fi.closed Fc.closed Fa.closed Fo.closed Fn.closed
  timeBound := X + Fi.timeBound + Fc.timeBound + Fa.timeBound + Fo.timeBound + Fn.timeBound + C 11
  computes p := by
    obtain ⟨a, g⟩ := p
    cases g with
    | input i =>
      obtain ⟨t, ht, e⟩ := Fi.computes (a, i)
      refine ⟨esize a + esize i + t + 7, ?_, GateDispatch.program_input Fi.closed _ i e⟩
      have hg : esize (Gate.input i) = esize i + 2 := by
        change (Data.cons (.ofNat 0) (encode i)).size = _
        simp [Data.ofNat, esize]
        omega
      have hm := polynomial_eval_mono Fi.timeBound
        (show esize (a, i) ≤ esize (a, Gate.input i) by simp only [esize_prod, hg]; omega)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod, hg] at hm ht ⊢
      omega
    | const b =>
      obtain ⟨t, ht, e⟩ := Fc.computes (a, b)
      refine ⟨esize a + esize b + t + 8, ?_, GateDispatch.program_const Fc.closed _ b e⟩
      have hg : esize (Gate.const b) = esize b + 4 := by
        change (Data.cons (.ofNat 1) (encode b)).size = _
        simp [Data.ofNat, esize]
        omega
      have hm := polynomial_eval_mono Fc.timeBound
        (show esize (a, b) ≤ esize (a, Gate.const b) by simp only [esize_prod, hg]; omega)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod, hg] at hm ht ⊢
      omega
    | and u v =>
      obtain ⟨t, ht, e⟩ := Fa.computes (a, (u, v))
      refine ⟨esize a + esize (u, v) + t + 9, ?_, GateDispatch.program_and Fa.closed _ u v e⟩
      have hg : esize (Gate.and u v) = esize (u, v) + 6 := by
        change (Data.cons (.ofNat 2) (encode (u, v))).size = _
        simp [Data.ofNat, esize]
        omega
      have hm := polynomial_eval_mono Fa.timeBound
        (show esize (a, (u, v)) ≤ esize (a, Gate.and u v) by simp only [esize_prod, hg]; omega)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod, hg] at hm ht ⊢
      omega
    | or u v =>
      obtain ⟨t, ht, e⟩ := Fo.computes (a, (u, v))
      refine ⟨esize a + esize (u, v) + t + 10, ?_, GateDispatch.program_or Fo.closed _ u v e⟩
      have hg : esize (Gate.or u v) = esize (u, v) + 8 := by
        change (Data.cons (.ofNat 3) (encode (u, v))).size = _
        simp [Data.ofNat, esize]
        omega
      have hm := polynomial_eval_mono Fo.timeBound
        (show esize (a, (u, v)) ≤ esize (a, Gate.or u v) by simp only [esize_prod, hg]; omega)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod, hg] at hm ht ⊢
      omega
    | not u =>
      obtain ⟨t, ht, e⟩ := Fn.computes (a, u)
      refine ⟨esize a + esize u + t + 11, ?_, GateDispatch.program_not Fn.closed _ u e⟩
      have hg : esize (Gate.not u) = esize u + 10 := by
        change (Data.cons (.ofNat 4) (encode u)).size = _
        simp [Data.ofNat, esize]
        omega
      have hm := polynomial_eval_mono Fn.timeBound
        (show esize (a, u) ≤ esize (a, Gate.not u) by simp only [esize_prod, hg]; omega)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod, hg] at hm ht ⊢
      omega

end PolyTimeFun

end MIPRE.SAT

end

/- MIPRE.Foundations.Repeat.RepSampler -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The repeated sampler

The sampler of `ComputeParrepVerifier` (`thm:parallel-repetition`) as a `CL.Sampler`: on an
`ℓ`-level sampler `S` with dimension `s(n)` and parameters `(λ, τ)`, the sampler of dimension
`k(n) s(n)`, `k(n) = 2^{τ(|λ| + |n|)}` (`MIPRE.Repetition.reps`), whose CL functions are the
`k(n)`-fold direct sums `CLFun.famSum` of those of `S`, and whose program is the fixed core
`Prog.repSampCore` of `MIPRE.Foundations.Repeat.Sampler`, run through the self-interpreter
`selfUniversal` and the s-m-n construction `hardcode` on `(S.prog, λ, τ)`
(`planning/repetition-verifier.md`, R3(b)).

The correctness clauses reduce to those of `S` on the blocks of the query (`Bits.lean`), the
halting clause to the case analysis `repSampCore_runs_any` on the shape of the query, which
also carries the explicit cost used by the time bound (`MIPRE.Foundations.Repeat.SamplerCost`).
-/

namespace MIPRE.Repeat

open Cost Cost.Data Cost.Prog CL

/-- A finite list of halting runs halts within a common bound. -/
theorem exists_uniform_bound {α : Type*} (L : List α) (Q : α → ℕ → Prop)
    (h : ∀ a ∈ L, ∃ t, Q a t) : ∃ T, ∀ a ∈ L, ∃ t ≤ T, Q a t := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨T, hT⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨t, ht⟩ := h a (List.mem_cons_self ..)
    refine ⟨max t T, fun b hb => ?_⟩
    rw [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨t, le_max_left _ _, ht⟩
    · obtain ⟨t', ht', hq⟩ := hT b hb
      exact ⟨t', ht'.trans (le_max_right _ _), hq⟩

/-! ## Halting on every query -/

/-- The block queries the core asks `S̄` on the query datum `d`, at dimension `s`: for a query
`(kind, w, j, u, y)` of nonzero kind and `s > 0`, the queries `(kind, w, j, blockU, blockY)` on
the pairs of blocks; none otherwise. -/
def blockQueries (s : ℕ) : Data → List Data
  | .cons (.cons k₀ k₁) (.cons wD (.cons jD (.cons uD yD))) =>
    if hs : 0 < s then
      (chunkPairs s hs (toList uD) (toList yD)).map fun p =>
        .cons (.cons k₀ k₁) (.cons wD (.cons jD (.cons (list p.1) (list p.2))))
    else []
  | _ => []

theorem lockProg_runs_malformed (univ : Prog) (sD nD sz kD qr : Data)
    (h : qr = .nil ∨ (∃ wD, qr = .cons wD .nil) ∨ ∃ wD jD, qr = .cons wD (.cons jD .nil)) :
    ∃ t ≤ 8, Eval [Data.cons sD (.cons nD (.cons sz (.cons kD qr)))] (lockProg univ) .nil t := by
  rcases h with rfl | ⟨wD, rfl⟩ | ⟨wD, jD, rfl⟩
  · exact ⟨6, by omega, Eval.elim_cons (i := 0) (n := .nil) (a := sD)
      (b := .cons nD (.cons sz (.cons kD .nil))) (by simp)
      (Eval.elim_cons (i := 1) (n := .nil) (a := nD) (b := .cons sz (.cons kD .nil)) (by simp)
        (Eval.elim_cons (i := 1) (n := .nil) (a := sz) (b := .cons kD .nil) (by simp)
          (Eval.elim_cons (i := 1) (n := .nil) (a := kD) (b := .nil) (by simp)
            (Eval.elim_nil (i := 1) (by simp) (Eval.nil _)))))⟩
  · exact ⟨7, by omega, Eval.elim_cons (i := 0) (n := .nil) (a := sD)
      (b := .cons nD (.cons sz (.cons kD (.cons wD .nil)))) (by simp)
      (Eval.elim_cons (i := 1) (n := .nil) (a := nD) (b := .cons sz (.cons kD (.cons wD .nil)))
        (by simp)
        (Eval.elim_cons (i := 1) (n := .nil) (a := sz) (b := .cons kD (.cons wD .nil)) (by simp)
          (Eval.elim_cons (i := 1) (n := .nil) (a := kD) (b := .cons wD .nil) (by simp)
            (Eval.elim_cons (i := 1) (n := .nil) (a := wD) (b := .nil) (by simp)
              (Eval.elim_nil (i := 1) (by simp) (Eval.nil _))))))⟩
  · exact ⟨8, by omega, Eval.elim_cons (i := 0) (n := .nil) (a := sD)
      (b := .cons nD (.cons sz (.cons kD (.cons wD (.cons jD .nil))))) (by simp)
      (Eval.elim_cons (i := 1) (n := .nil) (a := nD)
        (b := .cons sz (.cons kD (.cons wD (.cons jD .nil)))) (by simp)
        (Eval.elim_cons (i := 1) (n := .nil) (a := sz) (b := .cons kD (.cons wD (.cons jD .nil)))
          (by simp)
          (Eval.elim_cons (i := 1) (n := .nil) (a := kD) (b := .cons wD (.cons jD .nil)) (by simp)
            (Eval.elim_cons (i := 1) (n := .nil) (a := wD) (b := .cons jD .nil) (by simp)
              (Eval.elim_cons (i := 1) (n := .nil) (a := jD) (b := .nil) (by simp)
                (Eval.elim_nil (i := 1) (by simp) (Eval.nil _)))))))⟩

theorem lockCost_mono {s C C' U U' Y Y' Z : ℕ} (hC : C ≤ C') (hU : U ≤ U') (hY : Y ≤ Y') :
    lockCost s C U Y Z ≤ lockCost s C' U' Y' Z := by
  unfold lockCost
  have := Nat.mul_le_mul_right (mapIter Z) (Nat.add_le_add_right hU 1)
  omega

theorem encode_nat_zero : (encode (0 : ℕ) : Data) = .nil := rfl

/-- The dimension branch on `(s, λ, n, τ)`, `s` in binary: the numeral `2^{τ(|λ| + |n|)} s`. -/
theorem dimProg_runs_encode (lam tau n s : ℕ) :
    ∃ t ≤ dimCost tau (Nat.size lam + Nat.size n) (esize lam) (esize n) (esize s) + 3,
      Eval [Data.cons (encode s) (.cons (encode lam) (.cons (encode n) (encode tau)))] dimProg
        (encode (2 ^ (tau * (Nat.size lam + Nat.size n)) * s)) t := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [encode_nat_zero, mul_zero]
    exact ⟨3, by omega, dimProg_runs_nil _⟩
  · have hne : s.bits ≠ [] := by
      intro h
      have h1 := Nat.size_eq_bits_len s
      rw [h, List.length_nil] at h1
      have h2 := Nat.size_pos.mpr hs
      omega
    obtain ⟨h, l, hl⟩ := List.exists_cons_of_ne_nil hne
    have hs' : (encode s : Data) = list (ofBool h :: l.map ofBool) := by
      rw [encode_nat_eq_list, hl, List.map_cons]
    obtain ⟨t, ht, run⟩ := dimProg_runs tau (lam.bits.map ofBool) (n.bits.map ofBool) (ofBool h)
      (l.map ofBool)
    refine ⟨t, ?_, ?_⟩
    · refine le_trans ht ?_
      simp only [List.length_map, Nat.size_eq_bits_len]
      rw [← hs', ← encode_nat_eq_list, ← encode_nat_eq_list]
      exact Nat.le_add_right _ _
    · rw [← List.map_cons, ← hl, ← encode_nat_eq_list, ← encode_nat_eq_list,
        ← encode_nat_eq_list] at run
      convert run using 2
      rw [encode_nat_eq_list, Nat.bits_two_pow_mul _ hs.ne', List.map_append,
        replicate_nil_eq_map, List.length_map, List.length_map, Nat.size_eq_bits_len,
        Nat.size_eq_bits_len]

/-- A bound on the sizes in the block loop of the core on a query of size `D`. -/
def zBound (sD : Data) (n s D Tu : ℕ) : ℕ :=
  s + 3 * D + (sD.size + esize n + D + 4) + 1 + D * (Tu + 1) + Tu

/-- The cost of the core on a query of size `D` at index `n`, with the dimension query
answered in time `td` and each block query in time `Tu`: the sum of the branches' bounds. -/
def anyCost (lam tau n : ℕ) (sD : Data) (s D td Tu : ℕ) : ℕ :=
  td + 2 * (sD.size + esize n) + 40 +
    (2 * (esize s + esize lam + esize n + esize tau) + 20 +
      dimCost tau (Nat.size lam + Nat.size n) (esize lam) (esize n) (esize s)) +
    (2 * (sD.size + esize n + esize s + D) + 40 +
      lockCost s (sD.size + esize n + D + 4) D D (zBound sD n s D Tu) +
      esize 0 + toUnaryCost 0 + sD.size + esize n + 3 * D)

/-- **The core halts on every query**, within `anyCost`, given the dimension of `S̄` at `n`
and the answers of `S̄` on the block queries. -/
theorem repSampCore_runs_any {univ : Prog} (hU : univ.WellScoped 1) (sD : Data)
    (lam tau n s : ℕ) (d : Data) {td : ℕ}
    (hdim : Eval [Data.cons sD (.cons (encode n) (encode CL.Sampler.Query.dimension))] univ
      (encode s) td)
    (fq : Data → Data) (Tu : ℕ)
    (hq : ∀ q ∈ blockQueries s d,
      ∃ t ≤ Tu, Eval [Data.cons sD (.cons (encode n) q)] univ (fq q) t) :
    ∃ r t, t ≤ anyCost lam tau n sD s d.size td Tu ∧
      Eval [Data.cons (sampParams sD (encode lam) (encode tau)) (.cons (encode n) d)]
        (repSampCore univ) r t := by
  have hN : (encode n : Data).size = esize n := rfl
  rcases d with _ | ⟨_ | ⟨k₀, k₁⟩, qr⟩
  · refine ⟨.nil, _, ?_, repSampCore_prefix hU _ _ _ _ _ hdim (coreDispatch_nil univ _ _ _ _ _)⟩
    unfold anyCost; rw [hN]; omega
  · obtain ⟨t, ht, run⟩ := dimProg_runs_encode lam tau n s
    refine ⟨_, _, ?_, repSampCore_prefix hU _ _ _ _ _ hdim (coreDispatch_dim univ sD _ _ _ qr _ run)⟩
    have hL : (encode lam : Data).size = esize lam := rfl
    have hT : (encode tau : Data).size = esize tau := rfl
    have hS : (encode s : Data).size = esize s := rfl
    unfold anyCost; rw [hN, hL, hT, hS]; omega
  · set kD : Data := .cons k₀ k₁ with hkD
    have hlock : ∀ {r t}, Eval [Data.cons sD (.cons (encode n) (.cons (encode s) (.cons kD qr)))]
        (lockProg univ) r t →
        Eval [Data.cons (sampParams sD (encode lam) (encode tau)) (.cons (encode n) (.cons kD qr))]
          (repSampCore univ) r
          (t + 2 * (sD.size + esize n + esize s + k₀.size + k₁.size + qr.size) + 20 + td +
            2 * (sD.size + esize n) + 32) := fun h =>
      repSampCore_prefix hU _ _ _ _ _ hdim (coreDispatch_lock hU sD _ _ _ k₀ k₁ qr _ h)
    have hS : (encode s : Data).size = esize s := rfl
    rcases qr with _ | ⟨wD, _ | ⟨jD, _ | ⟨uD, yD⟩⟩⟩
    · obtain ⟨t, ht, run⟩ := lockProg_runs_malformed univ sD (encode n) (encode s) kD .nil (Or.inl rfl)
      refine ⟨_, _, ?_, hlock run⟩
      unfold anyCost; simp only [hkD, size_cons, size_nil]; omega
    · obtain ⟨t, ht, run⟩ := lockProg_runs_malformed univ sD (encode n) (encode s) kD _
        (Or.inr (Or.inl ⟨wD, rfl⟩))
      refine ⟨_, _, ?_, hlock run⟩
      unfold anyCost; simp only [hkD, size_cons, size_nil]; omega
    · obtain ⟨t, ht, run⟩ := lockProg_runs_malformed univ sD (encode n) (encode s) kD _
        (Or.inr (Or.inr ⟨wD, jD, rfl⟩))
      refine ⟨_, _, ?_, hlock run⟩
      unfold anyCost; simp only [hkD, size_cons, size_nil]; omega
    · rcases Nat.eq_zero_or_pos s with rfl | hs
      · obtain ⟨t, ht, run⟩ := lockProg_runs_zero univ sD (encode n) kD wD jD uD yD
        refine ⟨_, _, ?_, hlock run⟩
        unfold anyCost; simp only [hN, hkD, size_cons] at ht ⊢; omega
      · set D := (Data.cons kD (.cons wD (.cons jD (.cons uD yD)))).size with hD
        have hDeq : D = kD.size + wD.size + jD.size + uD.size + yD.size + 4 := by
          simp only [hD, size_cons]; omega
        have hkDsz : kD.size = k₀.size + k₁.size + 1 := by simp [hkD]
        set f : List Data → List Data → Data := fun cU cY =>
          fq (.cons kD (.cons wD (.cons jD (.cons (list cU) (list cY))))) with hf
        have hf' : ∀ p ∈ chunkPairs s hs (toList uD) (toList yD),
            ∃ t ≤ Tu, Eval [mapQuery sD (encode n) kD wD jD (list p.1) (list p.2)] univ (f p.1 p.2) t := by
          intro p hp
          refine hq _ ?_
          simp only [blockQueries, hkD, dif_pos hs, List.mem_map]
          exact ⟨p, hp, rfl⟩
        have hZ : s + (list (toList uD)).size + (list (toList yD)).size +
            (mapCtx sD (encode n) kD wD jD).size + 1 + (toList uD).length * (Tu + 1) + Tu ≤
            zBound sD n s D Tu := by
          have h1 : (toList uD).length ≤ D := by
            have := length_le_size_list' (toList uD)
            rw [list_toList] at this
            omega
          have h2 : (toList uD).length * (Tu + 1) ≤ D * (Tu + 1) := Nat.mul_le_mul_right _ h1
          simp only [list_toList, mapCtx, size_cons, zBound]
          omega
        obtain ⟨t, ht, run⟩ := lockProg_runs hU hs sD (encode n) kD wD jD (toList uD) (toList yD)
          f Tu (zBound sD n s D Tu) hf' hZ
        simp only [list_toList] at run
        refine ⟨_, _, ?_, hlock run⟩
        have hmono := lockCost_mono (s := s) (Z := zBound sD n s D Tu)
          (C := (mapCtx sD (encode n) kD wD jD).size) (C' := sD.size + esize n + D + 4)
          (U := uD.size) (U' := D) (Y := yD.size) (Y' := D)
          (by simp only [mapCtx, size_cons, hN]; omega) (by omega) (by omega)
        unfold anyCost
        simp only [hN, size_cons, mapCtx, list_toList] at ht hmono ⊢
        omega

/-! ## The sampler -/

/-- The program of the repeated sampler on `(S̄, λ, τ)`: the core, hardcoded. -/
noncomputable def repSamplerProg (sp : Prog) (lam tau : ℕ) : Prog :=
  hardcode (repSampCore selfUniversal.univ) (encode (sp, lam, tau))

theorem repSamplerProg_wellScoped (sp : Prog) (lam tau : ℕ) :
    (repSamplerProg sp lam tau).WellScoped 1 :=
  hardcode_wellScoped (repSampCore_wellScoped selfUniversal.closed) _

theorem repSamplerProg_runs (sp : Prog) (lam tau n : ℕ) (d : Data) {r : Data} {t : ℕ}
    (h : Eval [Data.cons (sampParams (encode sp) (encode lam) (encode tau)) (.cons (encode n) d)]
      (repSampCore selfUniversal.univ) r t) :
    (repSamplerProg sp lam tau).Runs (.cons (encode n) d) r
      (t + (encode (sp, lam, tau) : Data).size + (Data.cons (encode n) d).size + 3) :=
  hardcode_time (repSampCore_wellScoped selfUniversal.closed) h

variable {ℓ : ℕ} (S : CL.Sampler ℓ)

/-- The dimension query to `S`, through the universal machine. -/
theorem dim_call (n : ℕ) :
    ∃ td, Eval [Data.cons (encode S.prog) (.cons (encode n) (encode CL.Sampler.Query.dimension))]
      selfUniversal.univ (encode (S.dim n)) td := by
  obtain ⟨t, h⟩ := S.runs_dimension n
  obtain ⟨t', -, h'⟩ := selfUniversal.time_le _ _ _ _ h
  exact ⟨t', h'⟩

/-- Any block query to `S`, through the universal machine, halts with `S`'s own result. -/
theorem block_call (n : ℕ) (q : Data) :
    ∃ r t, Eval [Data.cons (encode S.prog) (.cons (encode n) q)] selfUniversal.univ r t := by
  obtain ⟨r, t, h⟩ := S.halts n q
  obtain ⟨t', -, h'⟩ := selfUniversal.time_le _ _ _ _ h
  exact ⟨r, t', h'⟩

/-- **The repeated sampler halts on every input.** -/
theorem repSampler_halts (lam tau n : ℕ) (d : Data) :
    Halts (repSamplerProg S.prog lam tau) (.cons (encode n) d) := by
  obtain ⟨td, hdim⟩ := dim_call S n
  classical
  let fq : Data → Data := fun q => (block_call S n q).choose
  have hfq : ∀ q, ∃ t, Eval [Data.cons (encode S.prog) (.cons (encode n) q)] selfUniversal.univ
      (fq q) t := fun q => (block_call S n q).choose_spec
  obtain ⟨Tu, hTu⟩ := exists_uniform_bound (blockQueries (S.dim n) d)
    (fun q t => Eval [Data.cons (encode S.prog) (.cons (encode n) q)] selfUniversal.univ (fq q) t)
    (fun q _ => hfq q)
  obtain ⟨r, t, -, run⟩ := repSampCore_runs_any selfUniversal.closed (encode S.prog) lam tau n
    (S.dim n) d hdim fq Tu hTu
  exact ⟨r, _, repSamplerProg_runs S.prog lam tau n d run⟩

/-- The universal machine on a block query, from `S`'s answer. -/
theorem univ_call (n : ℕ) (q r : Data) {t : ℕ} (h : S.prog.Runs (.cons (encode n) q) r t) :
    ∃ t', Eval [Data.cons (encode S.prog) (.cons (encode n) q)] selfUniversal.univ r t' := by
  obtain ⟨t', -, h'⟩ := selfUniversal.time_le _ _ _ _ h
  exact ⟨t', h'⟩

/-- **The dimension query.** -/
theorem repSampler_runs_dimension (lam tau n : ℕ) :
    ∃ t, (repSamplerProg S.prog lam tau).Runs (encode (n, CL.Sampler.Query.dimension))
      (encode (Repetition.reps lam tau n * S.dim n)) t := by
  obtain ⟨td, hdim⟩ := dim_call S n
  obtain ⟨t, -, run⟩ := dimProg_runs_encode lam tau n (S.dim n)
  exact ⟨_, repSamplerProg_runs S.prog lam tau n _
    (repSampCore_prefix selfUniversal.closed _ _ _ _ _ hdim
      (coreDispatch_dim selfUniversal.univ (encode S.prog) _ _ _ _ _ run))⟩

/-- `lockProg` on well-formed blocks: with `g` the answer of `S̄` on a pair of blocks, the
concatenation of the answers on the `k` pairs. -/
theorem lockProg_runs_blocks {univ : Prog} (hU : univ.WellScoped 1) {s : ℕ} (hs : 0 < s)
    (sD nD kD wD jD : Data) (k : ℕ) (z y' : BitStr) (hz : z.length = k * s)
    (g : BitStr → BitStr → BitStr)
    (hg : ∀ i : Fin k, ∃ t, Eval [mapQuery sD nD kD wD jD (encode (chunk s i z))
      (encode (chunk s i y'))] univ (encode (g (chunk s i z) (chunk s i y'))) t) :
    ∃ t, Eval [lockInput sD nD (encode s) kD wD jD (encode z) (encode y')] (lockProg univ)
      (encode (List.ofFn fun i : Fin k => g (chunk s i z) (chunk s i y')).flatten) t := by
  set f : List Data → List Data → Data := fun cU cY => encode (g (bitsOf cU) (bitsOf cY)) with hf
  have hpairs : chunkPairs s hs (z.map ofBool) (y'.map ofBool) =
      List.ofFn fun i : Fin k => ((chunk s i z).map ofBool, (chunk s i y').map ofBool) := by
    rw [chunkPairs_eq_ofFn s hs k _ _ (by simp [hz])]
    simp only [chunk_map]
  have hcalls : ∀ p ∈ chunkPairs s hs (z.map ofBool) (y'.map ofBool),
      ∃ t, Eval [mapQuery sD nD kD wD jD (list p.1) (list p.2)] univ (f p.1 p.2) t := by
    intro p hp
    rw [hpairs, List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp
    obtain ⟨t, h⟩ := hg i
    refine ⟨t, ?_⟩
    simpa only [hf, bitsOf_map_ofBool, encode_bitStr_eq_list] using h
  obtain ⟨Tu, hTu⟩ := exists_uniform_bound _ _ hcalls
  obtain ⟨t, -, run⟩ := lockProg_runs hU hs sD nD kD wD jD (z.map ofBool) (y'.map ofBool) f Tu _
    hTu le_rfl
  have hout : list ((chunkPairs s hs (z.map ofBool) (y'.map ofBool)).map
      fun p => toList (f p.1 p.2)).flatten =
      encode (List.ofFn fun i : Fin k => g (chunk s i z) (chunk s i y')).flatten := by
    rw [hpairs, List.map_ofFn, encode_bitStr_eq_list, List.map_flatten, List.map_ofFn]
    refine congrArg (fun L : List (List Data) => list L.flatten)
      (congrArg List.ofFn (funext fun i => ?_))
    simp [hf, bitsOf_map_ofBool, toList_encode_bitStr]
  rw [hout, ← encode_bitStr_eq_list z, ← encode_bitStr_eq_list y'] at run
  exact ⟨t, run⟩

/-- The run of the repeated sampler on a query of nonzero kind, from a run of `lockProg`. -/
theorem repSampler_runs_of_lock (lam tau n : ℕ) (k₀ k₁ qr : Data) {r : Data} {t td : ℕ}
    (hdim : Eval [Data.cons (encode S.prog) (.cons (encode n) (encode CL.Sampler.Query.dimension))]
      selfUniversal.univ (encode (S.dim n)) td)
    (run : Eval [Data.cons (encode S.prog) (.cons (encode n) (.cons (encode (S.dim n))
      (.cons (.cons k₀ k₁) qr)))] (lockProg selfUniversal.univ) r t) :
    ∃ t', (repSamplerProg S.prog lam tau).Runs (.cons (encode n) (.cons (.cons k₀ k₁) qr)) r t' :=
  ⟨_, repSamplerProg_runs S.prog lam tau n _
    (repSampCore_prefix selfUniversal.closed _ _ _ _ _ hdim
      (coreDispatch_lock selfUniversal.closed (encode S.prog) _ _ _ k₀ k₁ qr _ run))⟩

theorem encode_nat_one : (encode (1 : ℕ) : Data) = .cons (.cons .nil .nil) .nil := rfl
theorem encode_nat_two : (encode (2 : ℕ) : Data) = .cons .nil (.cons (.cons .nil .nil) .nil) := rfl
theorem encode_nat_three :
    (encode (3 : ℕ) : Data) = .cons (.cons .nil .nil) (.cons (.cons .nil .nil) .nil) := rfl

theorem encode_marginal (n : ℕ) (w : Player) (j : ℕ) (z : BitStr) :
    (encode (n, CL.Sampler.Query.marginal w j z) : Data) =
      .cons (encode n) (.cons (.cons (.cons .nil .nil) .nil)
        (.cons (encode w) (.cons (encode j) (.cons (encode z) .nil)))) := by
  show Data.cons (encode n) (.cons (encode (1 : ℕ)) (.cons (encode w) (.cons (encode j)
    (.cons (encode z) .nil)))) = _
  rw [encode_nat_one]

theorem encode_linear (n : ℕ) (w : Player) (j : ℕ) (u y : BitStr) :
    (encode (n, CL.Sampler.Query.linear w j u y) : Data) =
      .cons (encode n) (.cons (.cons .nil (.cons (.cons .nil .nil) .nil))
        (.cons (encode w) (.cons (encode j) (.cons (encode u) (encode y))))) := by
  show Data.cons (encode n) (.cons (encode (2 : ℕ)) (.cons (encode w) (.cons (encode j)
    (.cons (encode u) (encode y))))) = _
  rw [encode_nat_two]

theorem encode_factor (n : ℕ) (w : Player) (j : ℕ) (u : BitStr) :
    (encode (n, CL.Sampler.Query.factor w j u) : Data) =
      .cons (encode n) (.cons (.cons (.cons .nil .nil) (.cons (.cons .nil .nil) .nil))
        (.cons (encode w) (.cons (encode j) (.cons (encode u) .nil)))) := by
  show Data.cons (encode n) (.cons (encode (3 : ℕ)) (.cons (encode w) (.cons (encode j)
    (.cons (encode u) .nil)))) = _
  rw [encode_nat_three]

/-- **The marginal query.** -/
theorem repSampler_runs_marginal (lam tau n : ℕ) (w : Player) (j : ℕ) (z : BitStr) (hj : 1 ≤ j)
    (hj' : j ≤ ℓ) (hz : z.length = Repetition.reps lam tau n * S.dim n) :
    ∃ t, (repSamplerProg S.prog lam tau).Runs (encode (n, CL.Sampler.Query.marginal w j z))
      (encode (toBits (((CLFun.famSum finProdFinEquiv ℓ
        fun _ : Fin (Repetition.reps lam tau n) => S.cl n w).truncate j).eval
        (ofBits (Repetition.reps lam tau n * S.dim n) z)))) t := by
  obtain ⟨td, hdim⟩ := dim_call S n
  rw [encode_marginal, CLFun.eval_truncate_famSum, toBits_join]
  simp only [block_ofBits]
  rcases Nat.eq_zero_or_pos (S.dim n) with hs | hs
  · have hz0 : z = [] := List.eq_nil_of_length_eq_zero (by rw [hz, hs, mul_zero])
    have hout : (List.ofFn fun i : Fin (Repetition.reps lam tau n) =>
        toBits (((S.cl n w).truncate j).eval (ofBits (S.dim n) (chunk (S.dim n) i z)))).flatten = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [length_flatten_ofFn _ fun i => CL.length_toBits _, hs, mul_zero]
    rw [hout]
    obtain ⟨t, -, run⟩ := lockProg_runs_zero selfUniversal.univ (encode S.prog) (encode n)
      (encode (1 : ℕ)) (encode w) (encode j) (encode z) .nil
    have run' : Eval [Data.cons (encode S.prog) (.cons (encode n) (.cons (encode (S.dim n))
        (.cons (.cons (.cons .nil .nil) .nil) (.cons (encode w) (.cons (encode j)
          (.cons (encode z) .nil))))))] (lockProg selfUniversal.univ) .nil t := by
      rw [hs]; exact run
    subst hz0
    exact repSampler_runs_of_lock S lam tau n (.cons .nil .nil) .nil _ hdim run'
  · obtain ⟨t, run⟩ := lockProg_runs_blocks selfUniversal.closed hs (encode S.prog) (encode n)
      (encode (1 : ℕ)) (encode w) (encode j) (Repetition.reps lam tau n) z [] hz
      (fun c _ => toBits (((S.cl n w).truncate j).eval (ofBits (S.dim n) c))) (fun i => by
        obtain ⟨t, h⟩ := S.runs_marginal n w j (chunk (S.dim n) i z) hj hj' (length_chunk hz i)
        rw [chunk_nil]
        exact univ_call S n _ _ h)
    exact repSampler_runs_of_lock S lam tau n (.cons .nil .nil) .nil _ hdim run

/-- The blocks of a string in the image of a truncation of the direct sum are in the images
of the truncations of the summands. -/
theorem chunk_toBits_truncate (lam tau n : ℕ) (w : Player) (j : ℕ) (u : BitStr)
    (hu : ∃ x, u = toBits (((CLFun.famSum finProdFinEquiv ℓ
      fun _ : Fin (Repetition.reps lam tau n) => S.cl n w).truncate j).eval x)) :
    u.length = Repetition.reps lam tau n * S.dim n ∧
      ∀ i : Fin (Repetition.reps lam tau n),
        ∃ x, chunk (S.dim n) i u = toBits (((S.cl n w).truncate j).eval x) := by
  obtain ⟨x, rfl⟩ := hu
  rw [CLFun.eval_truncate_famSum, toBits_join]
  refine ⟨length_flatten_ofFn _ fun i => CL.length_toBits _, fun i => ⟨block finProdFinEquiv i x, ?_⟩⟩
  rw [chunk_flatten_ofFn _ fun i => CL.length_toBits _]

/-- **The linear query.** -/
theorem repSampler_runs_linear (lam tau n : ℕ) (w : Player) (j : ℕ) (u y : BitStr) (hj : 1 ≤ j)
    (hj' : j ≤ ℓ)
    (hu : ∃ x, u = toBits (((CLFun.famSum finProdFinEquiv ℓ
      fun _ : Fin (Repetition.reps lam tau n) => S.cl n w).truncate (j - 1)).eval x))
    (hy : y.length = Repetition.reps lam tau n * S.dim n) :
    ∃ t, (repSamplerProg S.prog lam tau).Runs (encode (n, CL.Sampler.Query.linear w j u y))
      (encode (toBits ((CLFun.famSum finProdFinEquiv ℓ
        fun _ : Fin (Repetition.reps lam tau n) => S.cl n w).mapOfPrefix (j - 1)
        (ofBits (Repetition.reps lam tau n * S.dim n) u)
        (ofBits (Repetition.reps lam tau n * S.dim n) y)))) t := by
  obtain ⟨td, hdim⟩ := dim_call S n
  obtain ⟨hu', hblocks⟩ := chunk_toBits_truncate S lam tau n w (j - 1) u hu
  rw [encode_linear, CLFun.mapOfPrefix_famSum, toBits_join]
  simp only [block_ofBits]
  rcases Nat.eq_zero_or_pos (S.dim n) with hs | hs
  · have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by rw [hu', hs, mul_zero])
    have hy0 : y = [] := List.eq_nil_of_length_eq_zero (by rw [hy, hs, mul_zero])
    have hout : (List.ofFn fun i : Fin (Repetition.reps lam tau n) =>
        toBits ((S.cl n w).mapOfPrefix (j - 1) (ofBits (S.dim n) (chunk (S.dim n) i u))
          (ofBits (S.dim n) (chunk (S.dim n) i y)))).flatten = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [length_flatten_ofFn _ fun i => CL.length_toBits _, hs, mul_zero]
    rw [hout]
    obtain ⟨t, -, run⟩ := lockProg_runs_zero selfUniversal.univ (encode S.prog) (encode n)
      (encode (2 : ℕ)) (encode w) (encode j) (encode u) (encode y)
    have run' : Eval [Data.cons (encode S.prog) (.cons (encode n) (.cons (encode (S.dim n))
        (.cons (.cons .nil (.cons (.cons .nil .nil) .nil)) (.cons (encode w) (.cons (encode j)
          (.cons (encode u) (encode y)))))))] (lockProg selfUniversal.univ) .nil t := by
      rw [hs]; exact run
    subst hu0 hy0
    exact repSampler_runs_of_lock S lam tau n .nil (.cons (.cons .nil .nil) .nil) _ hdim run'
  · obtain ⟨t, run⟩ := lockProg_runs_blocks selfUniversal.closed hs (encode S.prog) (encode n)
      (encode (2 : ℕ)) (encode w) (encode j) (Repetition.reps lam tau n) u y hu'
      (fun c c' => toBits ((S.cl n w).mapOfPrefix (j - 1) (ofBits (S.dim n) c) (ofBits (S.dim n) c')))
      (fun i => by
        obtain ⟨t, h⟩ := S.runs_linear n w j (chunk (S.dim n) i u) (chunk (S.dim n) i y) hj hj'
          (hblocks i) (length_chunk hy i)
        exact univ_call S n _ _ h)
    exact repSampler_runs_of_lock S lam tau n .nil (.cons (.cons .nil .nil) .nil) _ hdim run

/-- **The factor query.** -/
theorem repSampler_runs_factor (lam tau n : ℕ) (w : Player) (j : ℕ) (u : BitStr) (hj : 1 ≤ j)
    (hj' : j ≤ ℓ)
    (hu : ∃ x, u = toBits (((CLFun.famSum finProdFinEquiv ℓ
      fun _ : Fin (Repetition.reps lam tau n) => S.cl n w).truncate (j - 1)).eval x)) :
    ∃ t, (repSamplerProg S.prog lam tau).Runs (encode (n, CL.Sampler.Query.factor w j u))
      (encode (indicatorBits ((CLFun.famSum finProdFinEquiv ℓ
        fun _ : Fin (Repetition.reps lam tau n) => S.cl n w).factorOfPrefix (j - 1)
        (ofBits (Repetition.reps lam tau n * S.dim n) u)))) t := by
  obtain ⟨td, hdim⟩ := dim_call S n
  obtain ⟨hu', hblocks⟩ := chunk_toBits_truncate S lam tau n w (j - 1) u hu
  rw [encode_factor, CLFun.factorOfPrefix_famSum, indicatorBits_blockSet]
  simp only [block_ofBits]
  rcases Nat.eq_zero_or_pos (S.dim n) with hs | hs
  · have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by rw [hu', hs, mul_zero])
    have hout : (List.ofFn fun i : Fin (Repetition.reps lam tau n) =>
        indicatorBits ((S.cl n w).factorOfPrefix (j - 1)
          (ofBits (S.dim n) (chunk (S.dim n) i u)))).flatten = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [length_flatten_ofFn _ fun i => length_indicatorBits _, hs, mul_zero]
    rw [hout]
    obtain ⟨t, -, run⟩ := lockProg_runs_zero selfUniversal.univ (encode S.prog) (encode n)
      (encode (3 : ℕ)) (encode w) (encode j) (encode u) .nil
    have run' : Eval [Data.cons (encode S.prog) (.cons (encode n) (.cons (encode (S.dim n))
        (.cons (.cons (.cons .nil .nil) (.cons (.cons .nil .nil) .nil)) (.cons (encode w)
          (.cons (encode j) (.cons (encode u) .nil))))))] (lockProg selfUniversal.univ) .nil t := by
      rw [hs]; exact run
    subst hu0
    exact repSampler_runs_of_lock S lam tau n (.cons .nil .nil) (.cons (.cons .nil .nil) .nil) _
      hdim run'
  · obtain ⟨t, run⟩ := lockProg_runs_blocks selfUniversal.closed hs (encode S.prog) (encode n)
      (encode (3 : ℕ)) (encode w) (encode j) (Repetition.reps lam tau n) u [] hu'
      (fun c _ => indicatorBits ((S.cl n w).factorOfPrefix (j - 1) (ofBits (S.dim n) c)))
      (fun i => by
        obtain ⟨t, h⟩ := S.runs_factor n w j (chunk (S.dim n) i u) hj hj' (hblocks i)
        rw [chunk_nil]
        exact univ_call S n _ _ h)
    exact repSampler_runs_of_lock S lam tau n (.cons .nil .nil) (.cons (.cons .nil .nil) .nil) _
      hdim run

/-- **The repeated sampler** (`ComputeParrepVerifier`, sampler half): `k(n)` independent
copies of `S`, `k(n) = 2^{τ(|λ| + |n|)}`. -/
noncomputable def repSampler (lam tau : ℕ) : CL.Sampler ℓ where
  prog := repSamplerProg S.prog lam tau
  closed := repSamplerProg_wellScoped _ _ _
  dim n := Repetition.reps lam tau n * S.dim n
  cl n w := CLFun.famSum finProdFinEquiv ℓ fun _ : Fin (Repetition.reps lam tau n) => S.cl n w
  cl_exactlyOn n w := by
    have := CLFun.exactlyOn_famSum finProdFinEquiv ℓ
      (fun _ : Fin (Repetition.reps lam tau n) => S.cl n w) (fun _ => Finset.univ)
      (fun _ => S.cl_exactlyOn n w)
    rwa [blockSet_univ] at this
  runs_dimension n := repSampler_runs_dimension S lam tau n
  runs_marginal n w j z hj hj' hz := repSampler_runs_marginal S lam tau n w j z hj hj' hz
  runs_linear n w j u y hj hj' hu hy := repSampler_runs_linear S lam tau n w j u y hj hj' hu hy
  runs_factor n w j u hj hj' hu := repSampler_runs_factor S lam tau n w j u hj hj' hu
  halts n d := repSampler_halts S lam tau n d

@[simp] theorem repSampler_prog (lam tau : ℕ) :
    (repSampler S lam tau).prog = repSamplerProg S.prog lam tau := rfl

@[simp] theorem repSampler_dim (lam tau n : ℕ) :
    (repSampler S lam tau).dim n = Repetition.reps lam tau n * S.dim n := rfl

end MIPRE.Repeat

end

/- MIPRE.Foundations.Repeat.SamplerCost -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The running time of the repeated sampler

`repSampler_timeBound`: when the input sampler runs within `R.S (|d| + 1)^{R.k}` at index `n`
and has dimension at most `R.d` there, the repeated sampler on `(λ, τ)` runs within
`c (W + 1)^m (|d| + 1)^{e (R.k + 1)}` for constants `c, m, e` independent of everything, `W`
any number dominating `R.S`, `R.d`, `λ`, `τ`, `n`, the description length of the input
sampler, the repetition count and `10^{R.k}` (the input's time on the dimension query). The
cost is the explicit one of `repSampCore_runs_any`, each of whose pieces is a sum and product
of quantities below `W`, below `|d| + 1`, or of the cost of a call to the input sampler
through the universal machine, bounded by `Dom` combinators.
-/

namespace MIPRE.Repeat

open Cost Cost.Data Cost.Prog CL

/-- The constants of the self-interpreter's overhead polynomial. -/
noncomputable def cU : ℕ :=
  ∑ i ∈ Finset.range (selfUniversal.bound.natDegree + 1), selfUniversal.bound.coeff i

/-- The degree of the self-interpreter's overhead polynomial. -/
noncomputable def dU : ℕ := selfUniversal.bound.natDegree

theorem univ_bound_le {y : ℕ} (hy : 1 ≤ y) : selfUniversal.bound.eval y ≤ cU * y ^ dU :=
  polynomial_eval_le_sum_coeff_mul_pow _ hy

/-- The size of every block query is at most the size of the query datum. -/
theorem size_le_of_mem_blockQueries (s : ℕ) (d q : Data) (hq : q ∈ blockQueries s d) :
    q.size ≤ d.size := by
  unfold blockQueries at hq
  split at hq
  · rename_i k₀ k₁ wD jD uD yD
    split at hq
    · rename_i hs
      rw [List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      obtain ⟨h1, h2⟩ := size_le_of_mem_chunkPairs s hs (toList uD) (toList yD) p hp
      rw [list_toList] at h1 h2
      simp only [size_cons]
      omega
    · simp at hq
  · simp at hq

/-- The hypotheses on the dominating number `W`. -/
structure SampDom {ℓ : ℕ} (S : CL.Sampler ℓ) (lam tau n : ℕ) (R : Budget) (W : ℕ) : Prop where
  S_le : R.S ≤ W
  d_le : R.d ≤ W
  lam_le : lam ≤ W
  tau_le : tau ≤ W
  n_le : n ≤ W
  size_le : esize S.prog ≤ W
  pow_le : 10 ^ R.k ≤ W
  reps_le : Repetition.reps lam tau n ≤ W
  dim_le : S.dim n ≤ W

variable {ℓ : ℕ} (S : CL.Sampler ℓ) (lam tau n : ℕ) (R : Budget) (W : ℕ)

theorem nat_size_le_self (x : ℕ) : Nat.size x ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self

theorem esize_nat_le' (x : ℕ) : esize x ≤ 4 * x + 1 :=
  (esize_nat_le x).trans (by have := nat_size_le_self x; omega)

/-- The time of the dimension query through the universal machine. -/
theorem dim_call_time (hS : S.TimeBoundAt n R.S R.k) :
    ∃ td, td ≤ selfUniversal.bound.eval (esize S.prog + (esize n + 10) + R.S * 10 ^ R.k) ∧
      Eval [Data.cons (encode S.prog) (.cons (encode n) (encode CL.Sampler.Query.dimension))]
        selfUniversal.univ (encode (S.dim n)) td := by
  obtain ⟨t, h⟩ := S.runs_dimension n
  obtain ⟨r', t', ht', h'⟩ := hS (encode CL.Sampler.Query.dimension)
  obtain ⟨rfl, rfl⟩ := h.deterministic h'
  obtain ⟨t'', ht'', h''⟩ := selfUniversal.time_le _ _ _ _ h
  refine ⟨t'', ht''.trans (polynomial_eval_mono _ ?_), h''⟩
  have hd : (encode (n, CL.Sampler.Query.dimension) : Data).size = esize n + 9 + 1 := rfl
  simp only [size_encode_dimension, show (9 : ℕ) + 1 = 10 from rfl] at ht'
  rw [hd]
  omega

/-- The block queries through the universal machine, within a uniform bound. -/
theorem block_calls_time (hS : S.TimeBoundAt n R.S R.k) (d : Data) :
    ∃ fq : Data → Data, ∀ q ∈ blockQueries (S.dim n) d,
      ∃ t ≤ selfUniversal.bound.eval (esize S.prog + (esize n + d.size + 1) + R.S * (d.size + 1) ^ R.k),
        Eval [Data.cons (encode S.prog) (.cons (encode n) q)] selfUniversal.univ (fq q) t := by
  classical
  refine ⟨fun q => (hS q).choose, fun q hq => ?_⟩
  obtain ⟨t, ht, h⟩ := (hS q).choose_spec
  obtain ⟨t', ht', h'⟩ := selfUniversal.time_le _ _ _ _ h
  refine ⟨t', ht'.trans (polynomial_eval_mono _ ?_), h'⟩
  have hq' := size_le_of_mem_blockQueries (S.dim n) d q hq
  have hk : (q.size + 1) ^ R.k ≤ (d.size + 1) ^ R.k := Nat.pow_le_pow_left (by omega) _
  have := Nat.mul_le_mul_left R.S hk
  have he : (encode n : Data).size = esize n := rfl
  simp only [size_cons, he]
  omega

/-- **The repeated sampler halts within `anyCost`** plus the s-m-n overhead. -/
theorem repSampler_halts_within (hS : S.TimeBoundAt n R.S R.k) (d : Data) :
    ∃ r t, t ≤ anyCost lam tau n (encode S.prog) (S.dim n) d.size
        (selfUniversal.bound.eval (esize S.prog + (esize n + 10) + R.S * 10 ^ R.k))
        (selfUniversal.bound.eval (esize S.prog + (esize n + d.size + 1) + R.S * (d.size + 1) ^ R.k)) +
        (esize S.prog + esize lam + esize tau + 2) + (esize n + d.size + 1) + 3 ∧
      (repSamplerProg S.prog lam tau).Runs (.cons (encode n) d) r t := by
  obtain ⟨td, htd, hdim⟩ := dim_call_time S n R hS
  obtain ⟨fq, hfq⟩ := block_calls_time S n R hS d
  set Tu := selfUniversal.bound.eval (esize S.prog + (esize n + d.size + 1) + R.S * (d.size + 1) ^ R.k)
    with hTu
  obtain ⟨r, t, ht, run⟩ := repSampCore_runs_any selfUniversal.closed (encode S.prog) lam tau n
    (S.dim n) d hdim fq Tu hfq
  refine ⟨r, _, ?_, repSamplerProg_runs S.prog lam tau n d run⟩
  have hmono : anyCost lam tau n (encode S.prog) (S.dim n) d.size td Tu ≤
      anyCost lam tau n (encode S.prog) (S.dim n) d.size
        (selfUniversal.bound.eval (esize S.prog + (esize n + 10) + R.S * 10 ^ R.k)) Tu := by
    unfold anyCost
    omega
  have hP : (encode (S.prog, lam, tau) : Data).size = esize S.prog + esize lam + esize tau + 2 := by
    simp only [encode_prod, size_cons, esize]; omega
  have hin : (Data.cons (encode n) d).size = esize n + d.size + 1 := by
    simp only [size_cons, esize]
  rw [hP, hin]
  omega

/-! ## The domination chain

Each lemma below produces constants `c, m, e` that are uniform in everything, as the
existential outside the universal quantifiers records; the proofs are the `Dom` combinators
applied in the shape of the cost expression, and Lean assembles the constants. -/

section Chain

variable {W X K : ℕ}

theorem dom_esize {x : ℕ} (hx : x ≤ W) : Dom W X K (4 + 1) 1 0 (esize x) :=
  Dom.ofAffine (by have := esize_nat_le' x; omega)

/-! The constants of each lemma are natural metavariables assigned by the final `exact`, so
they must be closed terms; `exact ⟨_, _, _, fun … => by …⟩` rather than `refine ⟨?c, …⟩`, whose
synthetic goals the unifier will not assign and instead reduces `max` chains against. -/

theorem dom_toUnaryCost : ∃ c m e, ∀ (W X K : ℕ) {x : ℕ}, 1 ≤ X → x ≤ W →
    Dom W X K c m e (toUnaryCost x) := by
  exact ⟨_, _, _, fun W X K {x} hX hx => by
    unfold toUnaryCost
    have h1 : Dom W X K (1 + 2) 1 0 (Nat.size x + 2) :=
      Dom.ofAffine (by have := nat_size_le_self x; omega)
    have h2 : Dom W X K (1 + 1) 1 0 (x + 1) := Dom.ofAffine (by omega)
    have h3 : Dom W X K (4 + 14) 1 0 (4 * x + 14) := Dom.ofAffine (by omega)
    have h5 : Dom W X K (8 + 0) 1 0 (8 * x) := Dom.ofAffine (by omega)
    exact h1.mul ((((h2.mul h3).add hX ((Dom.const 7).mul (dom_esize hx))).add hX h5).add hX
      (Dom.const 90))⟩

theorem dom_powCost : ∃ c m e', ∀ (W X K : ℕ) {e L sz : ℕ}, 1 ≤ X → e ≤ W → L ≤ 2 * W →
    sz ≤ 12 * W + 3 → Dom W X K c m e' (powCost e L sz) := by
  exact ⟨_, _, _, fun W X K {e L sz} hX he hL hsz => by
    unfold powCost
    have h1 : Dom W X K (1 + 1) 1 0 (e + 1) := Dom.ofAffine (by omega)
    have h2 : Dom W X K (2 + 1) 1 0 (L + 1) := Dom.ofAffine (by omega)
    have h3 : Dom W X K (12 + 3) 1 0 sz := Dom.ofAffine hsz
    have h4 : Dom W X K (2 + 0) 1 0 L := Dom.ofAffine (by omega)
    exact h1.mul (((Dom.const 8).mul h2).mul (((h3.add hX (((Dom.const 2).mul (Dom.ofLeW he)).mul
      h4)).add hX (Dom.ofLeW he)).add hX (Dom.const 14)))⟩

theorem dom_dimCost : ∃ c m e, ∀ (W X K : ℕ) {tau L Λ N Ssz : ℕ}, 1 ≤ X → tau ≤ W →
    L ≤ 2 * W → Λ ≤ 4 * W + 1 → N ≤ 4 * W + 1 → Ssz ≤ 4 * W + 1 →
    Dom W X K c m e (dimCost tau L Λ N Ssz) := by
  obtain ⟨c₁, m₁, e₁, h₁⟩ := dom_toUnaryCost
  obtain ⟨c₂, m₂, e₂, h₂⟩ := dom_powCost
  exact ⟨_, _, _, fun W X K {tau L Λ N Ssz} hX ht hL hΛ hN hS => by
    unfold dimCost
    have hsz : Λ + N + Ssz ≤ 12 * W + 3 := by omega
    have hΛ' : Dom W X K (4 + 1) 1 0 Λ := Dom.ofAffine hΛ
    have hN' : Dom W X K (4 + 1) 1 0 N := Dom.ofAffine hN
    have hS' : Dom W X K (4 + 1) 1 0 Ssz := Dom.ofAffine hS
    exact ((((((h₁ W X K hX ht).add hX (dom_esize ht)).add hX (h₂ W X K hX ht hL hsz)).add hX
      ((Dom.const 2).mul (Dom.ofLeW ht))).add hX hΛ').add hX hN').add hX hS' |>.add hX
      (Dom.const 20)⟩

theorem dom_mapIter (cZ mZ eZ : ℕ) : ∃ c m e, ∀ (W X K : ℕ) {Z : ℕ}, 1 ≤ X →
    Dom W X K cZ mZ eZ Z → Dom W X K c m e (mapIter Z) := by
  exact ⟨_, _, _, fun W X K {Z} hX hZ => by
    unfold mapIter
    exact (Dom.const 22).mul ((hZ.add hX (Dom.const 30)).pow 2)⟩

theorem dom_zBound (cT mT eT : ℕ) : ∃ c m e, ∀ (W X K : ℕ) {sD : Data} {n s D Tu : ℕ},
    1 ≤ X → Dom W X K cT mT eT Tu → sD.size ≤ W → n ≤ W → s ≤ W → D + 1 ≤ X →
    Dom W X K c m e (zBound sD n s D Tu) := by
  exact ⟨_, _, _, fun W X K {sD n s D Tu} hX hT hsD hn hs hD => by
    unfold zBound
    have hD' : Dom W X K 1 0 1 D := Dom.ofLeX hX (by omega)
    exact (((((Dom.ofLeW hs).add hX ((Dom.const 3).mul hD')).add hX
      ((((Dom.ofLeW hsD).add hX (dom_esize hn)).add hX hD').add hX (Dom.const 4))).add hX
      (Dom.const 1)).add hX (hD'.mul (hT.add hX (Dom.const 1)))).add hX hT⟩

theorem dom_lockCost (cC mC eC cZ mZ eZ : ℕ) : ∃ c m e, ∀ (W X K : ℕ) {s C U Y Z : ℕ},
    1 ≤ X → s ≤ W → Dom W X K cC mC eC C → U + 1 ≤ X → Y + 1 ≤ X → Dom W X K cZ mZ eZ Z →
    Dom W X K c m e (lockCost s C U Y Z) := by
  obtain ⟨c₁, m₁, e₁, h₁⟩ := dom_toUnaryCost
  obtain ⟨c₂, m₂, e₂, h₂⟩ := dom_mapIter cZ mZ eZ
  exact ⟨_, _, _, fun W X K {s C U Y Z} hX hs hC hU hY hZ => by
    unfold lockCost
    have hU' : Dom W X K 1 0 1 U := Dom.ofLeX hX (by omega)
    have hY' : Dom W X K 1 0 1 Y := Dom.ofLeX hX (by omega)
    exact ((((((((dom_esize hs).add hX (h₁ W X K hX hs)).add hX ((Dom.const 4).mul hC)).add hX
      ((Dom.const 4).mul (Dom.ofLeW hs))).add hX ((Dom.const 4).mul hU')).add hX
      ((Dom.const 4).mul hY')).add hX ((Dom.ofLeX hX hU).mul (h₂ W X K hX hZ))).add hX
      ((hZ.add hX (Dom.const 2)).mul (hZ.add hX (Dom.const 13)))).add hX
      ((Dom.const 3).mul hZ) |>.add hX (Dom.const 60)⟩

theorem dom_anyCost (cd md ed cT mT eT : ℕ) : ∃ c m e, ∀ (W X K : ℕ) {lam tau n : ℕ}
    {sD : Data} {s D td Tu : ℕ}, 1 ≤ X → Dom W X K cd md ed td → Dom W X K cT mT eT Tu →
    sD.size ≤ W → lam ≤ W → tau ≤ W → n ≤ W → s ≤ W → D + 1 ≤ X →
    Dom W X K c m e (anyCost lam tau n sD s D td Tu) := by
  obtain ⟨c₁, m₁, e₁, h₁⟩ := dom_dimCost
  obtain ⟨c₂, m₂, e₂, h₂⟩ := dom_zBound cT mT eT
  obtain ⟨c₃, m₃, e₃, h₃⟩ := dom_lockCost (1 + (4 + 1) + 1 + 4) 1 1 c₂ m₂ e₂
  exact ⟨_, _, _, fun W X K {lam tau n sD s D td Tu} hX htd hTu hsD hlam htau hn hs hD => by
    unfold anyCost
    have hD' : Dom W X K 1 0 1 D := Dom.ofLeX hX (by omega)
    have hC : Dom W X K (1 + (4 + 1) + 1 + 4) 1 1 (sD.size + esize n + D + 4) := by
      have := (((Dom.ofLeW hsD).add hX (dom_esize hn)).add hX hD').add hX (Dom.const 4)
      simpa using this
    have hL : Nat.size lam + Nat.size n ≤ 2 * W := by
      have := nat_size_le_self lam; have := nat_size_le_self n; omega
    have hlam' : esize lam ≤ 4 * W + 1 := (esize_nat_le' lam).trans (by omega)
    have hn' : esize n ≤ 4 * W + 1 := (esize_nat_le' n).trans (by omega)
    have hs' : esize s ≤ 4 * W + 1 := (esize_nat_le' s).trans (by omega)
    have b1 := ((htd.add hX ((Dom.const 2).mul ((Dom.ofLeW hsD).add hX (dom_esize hn)))).add hX
      (Dom.const 40))
    have b2 := (((Dom.const 2).mul ((((dom_esize hs).add hX (dom_esize hlam)).add hX
      (dom_esize hn)).add hX (dom_esize htau))).add hX (Dom.const 20)).add hX
      (h₁ W X K hX htau hL hlam' hn' hs')
    have b3 := ((((((((Dom.const 2).mul ((((Dom.ofLeW hsD).add hX (dom_esize hn)).add hX
      (dom_esize hs)).add hX hD')).add hX (Dom.const 40)).add hX
      (h₃ W X K hX hs hC hD hD (h₂ W X K hX hTu hsD hn hs hD))).add hX
      (Dom.const (esize 0))).add hX (Dom.const (toUnaryCost 0))).add hX (Dom.ofLeW hsD)).add hX
      (dom_esize hn)).add hX ((Dom.const 3).mul hD')
    exact (b1.add hX b2).add hX b3⟩

/-- The self-interpreter's overhead polynomial at a dominated argument. -/
theorem dom_univ_bound (cy my ey : ℕ) : ∃ c m e, ∀ (W X K : ℕ) {y : ℕ}, 1 ≤ X → 1 ≤ y →
    Dom W X K cy my ey y → Dom W X K c m e (selfUniversal.bound.eval y) := by
  exact ⟨_, _, _, fun W X K {y} _ hy h => ((Dom.const cU).mul (h.pow dU)).of_le (univ_bound_le hy)⟩

/-- The argument of the dimension query's bound. -/
theorem dom_yd : ∃ c m e, ∀ (W X K : ℕ) {p n RS pk : ℕ}, 1 ≤ X → p ≤ W → n ≤ W → RS ≤ W →
    pk ≤ W → Dom W X K c m e (p + (esize n + 10) + RS * pk) := by
  exact ⟨_, _, _, fun W X K {p n RS pk} hX hp hn hRS hpk =>
    ((Dom.ofLeW hp).add hX ((dom_esize hn).add hX (Dom.const 10))).add hX
      ((Dom.ofLeW hRS).mul (Dom.ofLeW hpk))⟩

/-- The argument of the block queries' bound. -/
theorem dom_yT : ∃ c m e, ∀ (W X K : ℕ) {p n RS D : ℕ}, 1 ≤ X → p ≤ W → n ≤ W → RS ≤ W →
    D + 1 = X → Dom W X K c m e (p + (esize n + D + 1) + RS * (D + 1) ^ K) := by
  exact ⟨_, _, _, fun W X K {p n RS D} hX hp hn hRS hD => by
    subst hD
    exact ((Dom.ofLeW hp).add hX (((dom_esize hn).add hX (Dom.ofLeX hX (by omega))).add hX
      (Dom.const 1))).add hX ((Dom.ofLeW hRS).mul (Dom.powK hX))⟩

end Chain

/-- **The running time of the repeated sampler**: constants `c, m, e` uniform in everything
such that, whenever `W` dominates the parameters at `n` and the input sampler runs within
`R.S (|d| + 1)^{R.k}` there, the repeated sampler runs within
`c (W + 1)^m (|d| + 1)^{e (R.k + 1)}`. -/
theorem repSampler_timeBound : ∃ c m e, ∀ {ℓ : ℕ} (S : CL.Sampler ℓ) (lam tau n : ℕ)
    (R : Budget) (W : ℕ), SampDom S lam tau n R W → S.TimeBoundAt n R.S R.k →
    (repSampler S lam tau).TimeBoundAt n (c * (W + 1) ^ m) (e * (R.k + 1)) := by
  obtain ⟨cd, md, ed, hd⟩ := dom_yd
  obtain ⟨cd', md', ed', hd'⟩ := dom_univ_bound cd md ed
  obtain ⟨cT, mT, eT, hT⟩ := dom_yT
  obtain ⟨cT', mT', eT', hT'⟩ := dom_univ_bound cT mT eT
  obtain ⟨cA, mA, eA, hA⟩ := dom_anyCost cd' md' ed' cT' mT' eT'
  exact ⟨_, _, _, fun {ℓ} S lam tau n R W hW hS d => by
    obtain ⟨r, t, ht, run⟩ := repSampler_halts_within S lam tau n R hS d
    refine ⟨r, t, ?_, run⟩
    have hX : 1 ≤ d.size + 1 := by omega
    have hsD : (encode S.prog : Data).size ≤ W := hW.size_le
    have hD' : Dom W (d.size + 1) R.k 1 0 1 d.size := Dom.ofLeX hX (by omega)
    have h1 := hA W (d.size + 1) R.k hX
      (hd' W _ R.k hX (by omega) (hd W _ R.k hX hW.size_le hW.n_le hW.S_le hW.pow_le))
      (hT' W _ R.k hX (by omega) (hT W _ R.k hX hW.size_le hW.n_le hW.S_le rfl))
      hsD hW.lam_le hW.tau_le hW.n_le hW.dim_le le_rfl
    have h2 := ((h1.add hX ((((Dom.ofLeW hW.size_le).add hX (dom_esize hW.lam_le)).add hX
      (dom_esize hW.tau_le)).add hX (Dom.const 2))).add hX
      (((dom_esize hW.n_le).add hX hD').add hX (Dom.const 1))).add hX (Dom.const 3)
    exact (h2.of_le ht).le⟩

end MIPRE.Repeat

end


