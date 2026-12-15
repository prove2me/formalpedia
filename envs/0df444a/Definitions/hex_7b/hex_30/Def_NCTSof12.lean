-- Prove2me | Definitions.hex_7b.hex_30.Def_NCTSof12
-- name    : NCTSof12
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:19:15.338525+00:00
-- url     : https://prove2.me/theorems/7b30e918-ed88-57ba-b8e0-1c370e58ba63
-- title:
--   From partial recursive codes to game descriptions
-- statement:
--   The coding lemmas connect partial recursive functions and machine programs. The game constructions transport correlations between equivalent representations, including the doubled verifier, so that the reduction can use one common convention for values.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/CommutingTransport.lean
--   Companion modules in the same revision include MIPRE.Foundations.Cost.FromPartrec, MIPRE.Foundations.Cost.Partrec, MIPRE.Foundations.Cost.Semidecide, MIPRE.Foundations.CommutingOperator, MIPRE.Foundations.Correlations.

import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.RE
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Definitions.hex_0b.hex_39.Def_NCTSof11
import Definitions.hex_ee.hex_fe.Def_NCTSof04
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_3d.hex_6e.Def_NCTSof09
import Definitions.hex_f4.hex_19.Def_NCTSof02
import Definitions.hex_57.hex_8c.Def_NCTSof08

/- MIPRE.Foundations.Cost.FromPartrec -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# From Mathlib's partial recursive functions into the ambient model

Mathlib's `Turing.ToPartrec.Code` is a small first-order language on lists of naturals
(`zero'`, `succ`, `tail`, `cons`, `comp`, `case`, `fix`) in which every partial recursive
function is computable (`Turing.ToPartrec.Code.exists_code`). It translates construct by
construct into the ambient language (`Prog.ofCode`), with lists of naturals encoded as
`cons`-chains of unary numerals (`encL`) and `fix` as a `loop`; `ofCode_sound` and
`ofCode_complete` are the two directions of the correctness of the translation.

`exists_compile` is the resulting bridge for the halting problem: a map `compile` from
`Nat.Partrec.Code` to programs, computable on descriptions, such that `compile pc` halts on
the empty input iff `pc` does on `0`: `compile pc` hardcodes the code number of `pc` into
the translation of a `ToPartrec.Code` for the universal partial function `n ↦ (ofNat n).eval 0`.
-/

namespace MIPRE.Cost

open Turing.ToPartrec (Code)

/-- Lists of naturals as data: a `cons`-chain of unary numerals. -/
def encL (v : List ℕ) : Data := Data.list (v.map Data.ofNat)

@[simp] theorem encL_nil : encL [] = .nil := rfl

@[simp] theorem encL_cons (n : ℕ) (v : List ℕ) : encL (n :: v) = .cons (.ofNat n) (encL v) := rfl

namespace Prog

/-- The body of the translation of `fix f`: run `f`, then dispatch on the head of the
result (stop with the tail if it is `0`, continue with the tail otherwise). -/
def fixBody (pf : Prog) : Prog :=
  .let_ (callVar 0 pf)
    (.elim 0 (.cons .nil .nil) (.elim 0 (.cons .nil (.var 1)) (.cons (.cons .nil .nil) (.var 3))))

/-- The `headI :: tail` assembly of the translation of `cons f fs`, in an environment
`[fs v, f v, v]`. -/
def consTail : Prog := .cons (.elim 1 .nil (.var 0)) (.var 0)

/-- Translation of `ToPartrec.Code` into the ambient language. -/
def ofCode : Code → Prog
  | .zero' => .cons .nil (.var 0)
  | .succ => .elim 0 (.cons (.cons .nil .nil) .nil) (.cons (.cons .nil (.var 0)) .nil)
  | .tail => .elim 0 .nil (.var 1)
  | .cons f fs => .let_ (ofCode f) (.let_ (callVar 1 (ofCode fs)) consTail)
  | .comp f g => .let_ (ofCode g) (ofCode f)
  | .case f g =>
    .elim 0 (callVar 0 (ofCode f))
      (.elim 0 (callVar 1 (ofCode f)) (.let_ (.cons (.var 1) (.var 3)) (callVar 0 (ofCode g))))
  | .fix f => .loop (fixBody (ofCode f))

theorem consTail_wellScoped : consTail.WellScoped 3 := by simp [consTail, WellScoped]

theorem fixBody_wellScoped {pf : Prog} (h : pf.WellScoped 1) : (fixBody pf).WellScoped 1 :=
  ⟨callVar_wellScoped (by decide) h, by simp [WellScoped]⟩

theorem ofCode_wellScoped : ∀ c : Code, (ofCode c).WellScoped 1
  | .zero' => by simp [ofCode, WellScoped]
  | .succ => by simp [ofCode, WellScoped]
  | .tail => by simp [ofCode, WellScoped]
  | .cons f fs =>
    ⟨ofCode_wellScoped f, callVar_wellScoped (by decide) (ofCode_wellScoped fs),
      consTail_wellScoped⟩
  | .comp f g => ⟨ofCode_wellScoped g, (ofCode_wellScoped f).mono (by omega) _⟩
  | .case f g =>
    ⟨by decide, callVar_wellScoped (by decide) (ofCode_wellScoped f), by decide,
      callVar_wellScoped (by decide) (ofCode_wellScoped f),
      ⟨by simp [WellScoped], by simp [WellScoped]⟩,
      callVar_wellScoped (by decide) (ofCode_wellScoped g)⟩
  | .fix f => ⟨by decide, fixBody_wellScoped (ofCode_wellScoped f)⟩

/-! ## Forward runs of the pieces -/

/-- The result of the dispatch of `fixBody` on the value `fv` of `f`. -/
def fixFlag : List ℕ → Data
  | [] => .cons .nil .nil
  | 0 :: t => .cons .nil (encL t)
  | (_ + 1) :: t => .cons (.cons .nil .nil) (encL t)

theorem fixBody_runs {pf : Prog} (hpf : pf.WellScoped 1) (v fv : List ℕ) {t : ℕ}
    (h : pf.Runs (encL v) (encL fv) t) :
    ∃ s, Eval [encL v] (fixBody pf) (fixFlag fv) s := by
  have h1 := callVar_eval (env := [encL v]) (i := 0) hpf (v := encL v) (by simp) h
  rcases fv with _ | ⟨_ | y, t'⟩
  · exact ⟨_, Eval.let_ h1 (Eval.elim_nil (i := 0) (by simp) (Eval.cons (Eval.nil _) (Eval.nil _)))⟩
  · exact ⟨_, Eval.let_ h1 (Eval.elim_cons (i := 0) (a := .nil) (b := encL t') (by simp [Data.ofNat])
      (Eval.elim_nil (i := 0) (by simp)
        (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 1) (v := encL t') (by simp)))))⟩
  · exact ⟨_, Eval.let_ h1 (Eval.elim_cons (i := 0) (a := .cons .nil (.ofNat y)) (b := encL t')
      (by simp [Data.ofNat])
      (Eval.elim_cons (i := 0) (a := .nil) (b := .ofNat y) (by simp)
        (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
          (Eval.var_of_get (i := 3) (v := encL t') (by simp)))))⟩

theorem consTail_runs (fv fsv v : List ℕ) :
    ∃ s, Eval [encL fsv, encL fv, encL v] consTail (encL (fv.headI :: fsv)) s := by
  rcases fv with _ | ⟨a, fv'⟩
  · exact ⟨_, Eval.cons (Eval.elim_nil (i := 1) (by simp) (Eval.nil _))
      (Eval.var_of_get (i := 0) (v := encL fsv) (by simp))⟩
  · exact ⟨_, Eval.cons (Eval.elim_cons (i := 1) (a := .ofNat a) (b := encL fv') (by simp)
      (Eval.var_of_get (i := 0) (v := .ofNat a) (by simp)))
      (Eval.var_of_get (i := 0) (v := encL fsv) (by simp))⟩

/-- The pairing step of the `case` translation, in an environment
`[nil, ofNat y, ofNat (y + 1), encL v', encL (y + 1 :: v')]`. -/
theorem casePair_runs (y : ℕ) (v' : List ℕ) :
    Eval [Data.nil, .ofNat y, .ofNat (y + 1), encL v', encL ((y + 1) :: v')]
      (.cons (.var 1) (.var 3)) (encL (y :: v')) ((Data.ofNat y).size + 1 + ((encL v').size + 1) + 1) :=
  Eval.cons (Eval.var_of_get (i := 1) (v := .ofNat y) (by simp))
    (Eval.var_of_get (i := 3) (v := encL v') (by simp))

/-! ## Soundness -/

theorem ofCode_sound : ∀ (c : Code) (v w : List ℕ), w ∈ c.eval v →
    ∃ t, (ofCode c).Runs (encL v) (encL w) t
  | .zero', v, w, hw => by
    simp only [Code.eval, Part.pure_eq_some, Part.mem_some_iff] at hw
    subst hw
    exact ⟨_, Eval.cons (Eval.nil _) (Eval.var_of_get (i := 0) (v := encL v) (by simp))⟩
  | .succ, v, w, hw => by
    simp only [Code.eval, Part.pure_eq_some, Part.mem_some_iff] at hw
    subst hw
    rcases v with _ | ⟨n, v'⟩
    · exact ⟨_, Eval.elim_nil (i := 0) (by simp)
        (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _)) (Eval.nil _))⟩
    · exact ⟨_, Eval.elim_cons (i := 0) (a := .ofNat n) (b := encL v') (by simp)
        (Eval.cons (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 0) (v := .ofNat n) (by simp)))
          (Eval.nil _))⟩
  | .tail, v, w, hw => by
    simp only [Code.eval, Part.pure_eq_some, Part.mem_some_iff] at hw
    subst hw
    rcases v with _ | ⟨n, v'⟩
    · exact ⟨_, Eval.elim_nil (i := 0) (by simp) (Eval.nil _)⟩
    · exact ⟨_, Eval.elim_cons (i := 0) (a := .ofNat n) (b := encL v') (by simp)
        (Eval.var_of_get (i := 1) (v := encL v') (by simp))⟩
  | .cons f fs, v, w, hw => by
    simp only [Code.eval, Part.bind_eq_bind, Part.mem_bind_iff, Part.pure_eq_some,
      Part.mem_some_iff] at hw
    obtain ⟨fv, hfv, fsv, hfsv, rfl⟩ := hw
    obtain ⟨t₁, h₁⟩ := ofCode_sound f v fv hfv
    obtain ⟨t₂, h₂⟩ := ofCode_sound fs v fsv hfsv
    obtain ⟨s, h₃⟩ := consTail_runs fv fsv v
    have h₂' := callVar_eval (env := [encL fv, encL v]) (i := 1) (ofCode_wellScoped fs)
      (v := encL v) (by simp) h₂
    exact ⟨_, Eval.let_ h₁ (Eval.let_ h₂' h₃)⟩
  | .comp f g, v, w, hw => by
    simp only [Code.eval] at hw
    obtain ⟨u, hu, hw⟩ := Part.mem_bind_iff.mp hw
    obtain ⟨t₁, h₁⟩ := ofCode_sound g v u hu
    obtain ⟨t₂, h₂⟩ := ofCode_sound f u w hw
    exact ⟨_, Eval.let_ h₁ (Eval.append_of_wellScoped h₂ (ofCode_wellScoped f) [encL v])⟩
  | .case f g, v, w, hw => by
    rcases v with _ | ⟨n, v'⟩
    · simp only [Code.eval, List.headI_nil, List.tail_nil] at hw
      obtain ⟨t, h⟩ := ofCode_sound f [] w hw
      exact ⟨_, Eval.elim_nil (i := 0) (by simp)
        (callVar_eval (env := [encL []]) (i := 0) (ofCode_wellScoped f) (v := encL []) (by simp) h)⟩
    · rcases n with _ | y
      · simp only [Code.eval, List.headI_cons, List.tail_cons] at hw
        obtain ⟨t, h⟩ := ofCode_sound f v' w hw
        exact ⟨_, Eval.elim_cons (i := 0) (a := .nil) (b := encL v') (by simp [Data.ofNat])
          (Eval.elim_nil (i := 0) (by simp)
            (callVar_eval (env := [Data.nil, encL v', encL (0 :: v')]) (i := 1)
              (ofCode_wellScoped f) (v := encL v') (by simp) h))⟩
      · simp only [Code.eval, List.headI_cons, List.tail_cons] at hw
        obtain ⟨t, h⟩ := ofCode_sound g (y :: v') w hw
        exact ⟨_, Eval.elim_cons (i := 0) (a := .cons .nil (.ofNat y)) (b := encL v')
          (by simp [Data.ofNat])
          (Eval.elim_cons (i := 0) (a := .nil) (b := .ofNat y) (by simp)
            (Eval.let_ (casePair_runs y v')
              (callVar_eval (env := encL (y :: v') :: [Data.nil, .ofNat y, .ofNat (y + 1), encL v',
                encL ((y + 1) :: v')]) (i := 0) (ofCode_wellScoped g) (v := encL (y :: v'))
                (by simp) h)))⟩
  | .fix f, v, w, hw => by
    simp only [Code.eval] at hw
    refine PFun.fixInduction (C := fun v => ∃ t, (ofCode (.fix f)).Runs (encL v) (encL w) t) hw
      fun v hv ih => ?_
    rcases PFun.mem_fix_iff.1 hv with h1 | ⟨v'', h2, -⟩
    · simp only [Part.mem_map_iff] at h1
      obtain ⟨fv, hfv, hfl⟩ := h1
      obtain ⟨t₁, h₁⟩ := ofCode_sound f v fv hfv
      obtain ⟨s, hb⟩ := fixBody_runs (ofCode_wellScoped f) v fv h₁
      rcases fv with _ | ⟨_ | y, t'⟩
      · simp only [List.headI_nil, Nat.default_eq_zero, List.tail_nil, ↓reduceIte,
          Sum.inl.injEq] at hfl
        subst hfl
        exact ⟨_, Eval.loop_stop hb⟩
      · simp only [List.headI_cons, List.tail_cons, ↓reduceIte, Sum.inl.injEq] at hfl
        subst hfl
        exact ⟨_, Eval.loop_stop hb⟩
      · simp at hfl
    · simp only [Part.mem_map_iff] at h2
      obtain ⟨fv, hfv, hfl⟩ := h2
      obtain ⟨t₁, h₁⟩ := ofCode_sound f v fv hfv
      obtain ⟨s, hb⟩ := fixBody_runs (ofCode_wellScoped f) v fv h₁
      rcases fv with _ | ⟨_ | y, t'⟩
      · simp at hfl
      · simp at hfl
      · simp only [List.headI_cons, List.tail_cons, Nat.succ_ne_zero, ↓reduceIte,
          Sum.inr.injEq] at hfl
        subst hfl
        obtain ⟨t₂, h₂⟩ := ih t' (by
          simp only [Part.mem_map_iff]
          exact ⟨(y + 1) :: t', hfv, by simp⟩)
        exact ⟨_, Eval.loop_step hb h₂⟩

/-! ## Completeness -/

theorem ofCode_complete : ∀ (c : Code) (v : List ℕ) (r : Data) (t : ℕ),
    (ofCode c).Runs (encL v) r t → ∃ w, r = encL w ∧ w ∈ c.eval v
  | .zero', v, r, t, h => by
    obtain ⟨t', h'⟩ := ofCode_sound .zero' v (0 :: v) (by simp [Code.eval])
    obtain ⟨rfl, -⟩ := h.deterministic h'
    exact ⟨0 :: v, rfl, by simp [Code.eval]⟩
  | .succ, v, r, t, h => by
    obtain ⟨t', h'⟩ := ofCode_sound .succ v [v.headI.succ] (by simp [Code.eval])
    obtain ⟨rfl, -⟩ := h.deterministic h'
    exact ⟨[v.headI.succ], rfl, by simp [Code.eval]⟩
  | .tail, v, r, t, h => by
    obtain ⟨t', h'⟩ := ofCode_sound .tail v v.tail (by simp [Code.eval])
    obtain ⟨rfl, -⟩ := h.deterministic h'
    exact ⟨v.tail, rfl, by simp [Code.eval]⟩
  | .cons f fs, v, r, t, h => by
    change Eval [encL v] (.let_ (ofCode f) (.let_ (callVar 1 (ofCode fs)) consTail)) r t at h
    cases h with
    | let_ h₁ h₂ =>
      obtain ⟨fv, rfl, hfv⟩ := ofCode_complete f v _ _ h₁
      cases h₂ with
      | let_ h₃ h₄ =>
        obtain ⟨t₃, -, h₃'⟩ := callVar_runs_rev (ofCode_wellScoped fs) h₃
        simp only [Env.get_cons_succ, Env.get_cons_zero] at h₃'
        obtain ⟨fsv, rfl, hfsv⟩ := ofCode_complete fs v _ _ h₃'
        obtain ⟨s, h₅⟩ := consTail_runs fv fsv v
        obtain ⟨rfl, -⟩ := h₄.deterministic h₅
        refine ⟨fv.headI :: fsv, rfl, ?_⟩
        simp only [Code.eval, Part.bind_eq_bind, Part.mem_bind_iff, Part.pure_eq_some,
          Part.mem_some_iff]
        exact ⟨fv, hfv, fsv, hfsv, rfl⟩
  | .comp f g, v, r, t, h => by
    change Eval [encL v] (.let_ (ofCode g) (ofCode f)) r t at h
    cases h with
    | let_ h₁ h₂ =>
      obtain ⟨u, rfl, hu⟩ := ofCode_complete g v _ _ h₁
      have h₂' := Eval.of_append_of_wellScoped (env := [encL u]) (extra := [encL v]) h₂
        (ofCode_wellScoped f)
      obtain ⟨w, rfl, hw⟩ := ofCode_complete f u _ _ h₂'
      refine ⟨w, rfl, ?_⟩
      simp only [Code.eval]
      exact Part.mem_bind_iff.mpr ⟨u, hu, hw⟩
  | .case f g, v, r, t, h => by
    change Eval [encL v] (.elim 0 (callVar 0 (ofCode f))
      (.elim 0 (callVar 1 (ofCode f)) (.let_ (.cons (.var 1) (.var 3)) (callVar 0 (ofCode g))))) r t
      at h
    rcases v with _ | ⟨n, v'⟩
    · cases h with
      | elim_nil hget h₁ =>
        obtain ⟨t₁, -, h₁'⟩ := callVar_runs_rev (ofCode_wellScoped f) h₁
        simp only [Env.get_cons_zero] at h₁'
        obtain ⟨w, rfl, hw⟩ := ofCode_complete f [] _ _ h₁'
        exact ⟨w, rfl, by simpa [Code.eval] using hw⟩
      | elim_cons hget _ => simp at hget
    · cases h with
      | elim_nil hget _ => simp at hget
      | elim_cons hget h₁ =>
        simp only [Env.get_cons_zero, encL_cons, Data.cons.injEq] at hget
        obtain ⟨rfl, rfl⟩ := hget
        rcases n with _ | y
        · cases h₁ with
          | elim_nil hget h₂ =>
            obtain ⟨t₂, -, h₂'⟩ := callVar_runs_rev (ofCode_wellScoped f) h₂
            simp only [Env.get_cons_succ, Env.get_cons_zero] at h₂'
            obtain ⟨w, rfl, hw⟩ := ofCode_complete f v' _ _ h₂'
            exact ⟨w, rfl, by simpa [Code.eval] using hw⟩
          | elim_cons hget _ => simp [Data.ofNat] at hget
        · cases h₁ with
          | elim_nil hget _ => simp [Data.ofNat] at hget
          | elim_cons hget h₂ =>
            simp only [Env.get_cons_zero, Data.ofNat, Data.cons.injEq] at hget
            obtain ⟨rfl, rfl⟩ := hget
            cases h₂ with
            | let_ h₃ h₄ =>
              obtain ⟨rfl, -⟩ := h₃.deterministic (casePair_runs y v')
              obtain ⟨t₄, -, h₄'⟩ := callVar_runs_rev (ofCode_wellScoped g) h₄
              simp only [Env.get_cons_zero] at h₄'
              obtain ⟨w, rfl, hw⟩ := ofCode_complete g (y :: v') _ _ h₄'
              exact ⟨w, rfl, by simpa [Code.eval] using hw⟩
  | .fix f, v, r, t, h => by
    induction t using Nat.strongRecOn generalizing v r with
    | ind t ih =>
    change Eval [encL v] (.loop (fixBody (ofCode f))) r t at h
    -- the body's run determines the value of `f`
    have body_inv : ∀ {res : Data} {s : ℕ}, Eval [encL v] (fixBody (ofCode f)) res s →
        ∃ fv, fv ∈ f.eval v ∧ res = fixFlag fv := by
      intro res s hb
      change Eval [encL v] (.let_ (callVar 0 (ofCode f)) _) res s at hb
      cases hb with
      | let_ h₁ h₂ =>
        obtain ⟨t₁, -, h₁'⟩ := callVar_runs_rev (ofCode_wellScoped f) h₁
        simp only [Env.get_cons_zero] at h₁'
        obtain ⟨fv, rfl, hfv⟩ := ofCode_complete f v _ _ h₁'
        obtain ⟨s', hb'⟩ := fixBody_runs (ofCode_wellScoped f) v fv (h₁'.cast_cost rfl)
        change Eval [encL v] (.let_ (callVar 0 (ofCode f)) _) (fixFlag fv) s' at hb'
        cases hb' with
        | let_ h₁'' h₂'' =>
          obtain ⟨rfl, -⟩ := h₁.deterministic h₁''
          obtain ⟨rfl, -⟩ := h₂.deterministic h₂''
          exact ⟨fv, hfv, rfl⟩
    cases h with
    | loop_nil hb =>
      obtain ⟨fv, -, hres⟩ := body_inv hb
      rcases fv with _ | ⟨_ | y, t'⟩ <;> simp [fixFlag] at hres
    | loop_stop hb =>
      obtain ⟨fv, hfv, hres⟩ := body_inv hb
      rcases fv with _ | ⟨_ | y, t'⟩
      · simp only [fixFlag, Data.cons.injEq] at hres
        obtain ⟨-, rfl⟩ := hres
        refine ⟨[], rfl, ?_⟩
        simp only [Code.eval]
        refine PFun.mem_fix_iff.2 (Or.inl ?_)
        simp only [Part.mem_map_iff]
        exact ⟨[], hfv, by simp⟩
      · simp only [fixFlag, Data.cons.injEq] at hres
        obtain ⟨-, rfl⟩ := hres
        refine ⟨t', rfl, ?_⟩
        simp only [Code.eval]
        refine PFun.mem_fix_iff.2 (Or.inl ?_)
        simp only [Part.mem_map_iff]
        exact ⟨0 :: t', hfv, by simp⟩
      · simp [fixFlag] at hres
    | loop_step hb hrest =>
      obtain ⟨fv, hfv, hres⟩ := body_inv hb
      rcases fv with _ | ⟨_ | y, t'⟩
      · simp [fixFlag] at hres
      · simp [fixFlag] at hres
      · simp only [fixFlag, Data.cons.injEq] at hres
        obtain ⟨-, rfl⟩ := hres
        obtain ⟨w, rfl, hw⟩ := ih _ (by omega) t' r hrest
        refine ⟨w, rfl, ?_⟩
        simp only [Code.eval] at hw ⊢
        refine PFun.mem_fix_iff.2 (Or.inr ⟨t', ?_, hw⟩)
        simp only [Part.mem_map_iff]
        exact ⟨(y + 1) :: t', hfv, by simp⟩

/-- Halting of the translation of `c` on `encL v` is halting of `c` on `v`. -/
theorem ofCode_halts_iff (c : Code) (v : List ℕ) :
    Halts (ofCode c) (encL v) ↔ (c.eval v).Dom := by
  constructor
  · rintro ⟨r, t, h⟩
    obtain ⟨w, -, hw⟩ := ofCode_complete c v r t h
    exact Part.dom_iff_mem.2 ⟨w, hw⟩
  · intro h
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 h
    obtain ⟨t, ht⟩ := ofCode_sound c v w hw
    exact ⟨_, t, ht⟩

end Prog

/-! ## The halting-problem bridge -/

/-- The universal partial function on code numbers: `n ↦ (decode n).eval 0`. -/
noncomputable def univPart (n : ℕ) : Part ℕ :=
  ((Encodable.decode n : Option Nat.Partrec.Code) : Part Nat.Partrec.Code).bind fun c => c.eval 0

theorem partrec_univPart : Partrec univPart :=
  (Computable.ofOption Computable.decode).bind
    (Nat.Partrec.Code.eval_part.comp Computable.snd (Computable.const 0))

theorem univPart_encode (pc : Nat.Partrec.Code) : univPart (Encodable.encode pc) = pc.eval 0 := by
  simp [univPart]

/-- The halting problem transfers from `Nat.Partrec.Code` to the ambient model along a map
`compile`, computable on descriptions (`encode (compile pc) : Data`). -/
theorem exists_compile :
    ∃ compile : Nat.Partrec.Code → Prog,
      Computable (fun pc => (encode (compile pc) : Data)) ∧
      ∀ pc : Nat.Partrec.Code, Halts (compile pc) .nil ↔ (pc.eval 0).Dom := by
  obtain ⟨cu, hcu⟩ := Turing.ToPartrec.Code.exists_code (n := 1)
    (f := fun v : List.Vector ℕ 1 => univPart v.head)
    (Nat.Partrec'.of_part (partrec_univPart.comp Computable.vector_head))
  have hcu' : ∀ n : ℕ, cu.eval [n] = (univPart n).map pure := fun n => hcu ⟨[n], rfl⟩
  refine ⟨fun pc => hardcode (Prog.ofCode cu) (Data.ofNat (Encodable.encode pc)), ?_, fun pc => ?_⟩
  · -- `toData (hardcode p d)` is a fixed tree around `d`
    have : Primrec fun pc : Nat.Partrec.Code =>
        Data.cons (.ofNat 4) (.cons (.cons (.ofNat 2) (.cons (.cons (.ofNat 6)
          (Data.ofNat (Encodable.encode pc))) (.cons .nil .nil))) (Prog.ofCode cu).toData) :=
      Data.primrec_cons.comp (Primrec.const _) (Data.primrec_cons.comp
        (Data.primrec_cons.comp (Primrec.const _) (Data.primrec_cons.comp
          (Data.primrec_cons.comp (Primrec.const _) (Data.primrec_ofNat.comp Primrec.encode))
          (Primrec.const _))) (Primrec.const _))
    exact this.to_comp.of_eq fun pc => (toData_hardcode _ _).symm
  · -- halting of the hardcoded translation is halting of `pc` on `0`
    have hdom : (cu.eval [Encodable.encode pc]).Dom ↔ (pc.eval 0).Dom := by
      rw [hcu', univPart_encode]
      exact Iff.rfl
    rw [← hdom, ← Prog.ofCode_halts_iff]
    constructor
    · rintro ⟨r, t, h⟩
      obtain ⟨t', -, h'⟩ := hardcode_time_rev (Prog.ofCode_wellScoped cu) h
      exact ⟨r, t', h'⟩
    · rintro ⟨r, t, h⟩
      exact ⟨r, _, hardcode_time (Prog.ofCode_wellScoped cu) h⟩

end MIPRE.Cost

end

/- MIPRE.Foundations.Cost.Partrec -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Ambient evaluation is partial recursive

The step of the evaluation machine on data is primitive recursive (`primrec_stepData`),
so evaluation — its `PFun.fix` from the initial configuration — is partial recursive
(`partrec_evalData`), and agrees with `Eval` (`mem_evalData_iff`). Consequently a
polynomial-time function of the ambient model is Mathlib-computable, as soon as its input
is produced by a computable encoding (`PolyTimeFun.computable_comp`). This is the bridge
from the ambient model to Mathlib's computability used by the halting-problem form of the
compression lemma; the other bridge (from `Nat.Partrec.Code` into the model) is
`Cost/FromPartrec.lean`.
-/

namespace MIPRE.Cost

namespace Machine

open Primrec

/-! ## The step is primitive recursive -/

theorem primrec_evD : Primrec evD := Data.primrec_cons.comp (const Data.nil) Primrec.id

theorem primrec_retD : Primrec retD := Data.primrec_cons.comp (const (Data.cons .nil .nil)) Primrec.id

/-- `p ↦ unaryToNat p.left`, the tag of an encoded program or frame. -/
theorem primrec_tag : Primrec fun d : Data => Data.unaryToNat d.left :=
  Data.primrec_unaryToNat.comp Data.primrec_left

theorem primrec_stepEv : Primrec fun q : Data × Data × Data => stepEv q.1 q.2.1 q.2.2 := by
  have hp : Primrec fun q : Data × Data × Data => q.1 := fst
  have henv : Primrec fun q : Data × Data × Data => q.2.1 := fst.comp snd
  have hk : Primrec fun q : Data × Data × Data => q.2.2 := snd.comp snd
  have htag : Primrec fun q : Data × Data × Data => Data.unaryToNat q.1.left := primrec_tag.comp hp
  have hbody : Primrec fun q : Data × Data × Data => q.1.right := Data.primrec_right.comp hp
  have hget0 : Primrec fun q : Data × Data × Data =>
      Data.getList q.2.1 (Data.unaryToNat q.1.right) :=
    Data.primrec_getList.comp henv (Data.primrec_unaryToNat.comp hbody)
  have hgetE : Primrec fun q : Data × Data × Data =>
      Data.getList q.2.1 (Data.unaryToNat q.1.right.left) :=
    Data.primrec_getList.comp henv (Data.primrec_unaryToNat.comp (Data.primrec_left.comp hbody))
  have heq : ∀ n : ℕ, PrimrecPred fun q : Data × Data × Data => Data.unaryToNat q.1.left = n :=
    fun n => PrimrecRel.comp Primrec.eq htag (const n)
  refine Primrec.ite (heq 0) ?_ (Primrec.ite (heq 1) ?_ (Primrec.ite (heq 2) ?_
    (Primrec.ite (heq 3) ?_ (Primrec.ite (heq 4) ?_ (Primrec.ite (heq 5) ?_ ?_)))))
  · exact Data.primrec_cons.comp (primrec_retD.comp hget0) (Data.primrec_cons.comp henv hk)
  · exact Data.primrec_cons.comp (primrec_retD.comp (const Data.nil)) (Data.primrec_cons.comp henv hk)
  · exact Data.primrec_cons.comp (primrec_evD.comp (Data.primrec_left.comp hbody))
      (Data.primrec_cons.comp henv (Data.primrec_cons.comp
        (Data.primrec_cons.comp (const (Data.ofNat 0))
          (Data.primrec_cons.comp (Data.primrec_right.comp hbody) henv)) hk))
  · refine Primrec.ite (PrimrecRel.comp Primrec.eq hgetE (const Data.nil)) ?_ ?_
    · exact Data.primrec_cons.comp
        (primrec_evD.comp (Data.primrec_left.comp (Data.primrec_right.comp hbody)))
        (Data.primrec_cons.comp henv hk)
    · exact Data.primrec_cons.comp
        (primrec_evD.comp (Data.primrec_right.comp (Data.primrec_right.comp hbody)))
        (Data.primrec_cons.comp (Data.primrec_cons.comp (Data.primrec_left.comp hgetE)
          (Data.primrec_cons.comp (Data.primrec_right.comp hgetE) henv)) hk)
  · exact Data.primrec_cons.comp (primrec_evD.comp (Data.primrec_left.comp hbody))
      (Data.primrec_cons.comp henv (Data.primrec_cons.comp
        (Data.primrec_cons.comp (const (Data.ofNat 2))
          (Data.primrec_cons.comp (Data.primrec_right.comp hbody) henv)) hk))
  · exact Data.primrec_cons.comp (primrec_evD.comp hbody)
      (Data.primrec_cons.comp henv (Data.primrec_cons.comp
        (Data.primrec_cons.comp (const (Data.ofNat 3)) (Data.primrec_cons.comp hbody henv)) hk))
  · exact Data.primrec_cons.comp (primrec_retD.comp hbody) (Data.primrec_cons.comp henv hk)

theorem primrec_stepRet : Primrec fun q : Data × Data × Data => stepRet q.1 q.2.1 q.2.2 := by
  have hv : Primrec fun q : Data × Data × Data => q.1 := fst
  have henv : Primrec fun q : Data × Data × Data => q.2.1 := fst.comp snd
  have hk : Primrec fun q : Data × Data × Data => q.2.2 := snd.comp snd
  have hfr : Primrec fun q : Data × Data × Data => q.2.2.left := Data.primrec_left.comp hk
  have hk' : Primrec fun q : Data × Data × Data => q.2.2.right := Data.primrec_right.comp hk
  have hftag : Primrec fun q : Data × Data × Data => Data.unaryToNat q.2.2.left.left :=
    primrec_tag.comp hfr
  have hfb : Primrec fun q : Data × Data × Data => q.2.2.left.right := Data.primrec_right.comp hfr
  have hfb1 : Primrec fun q : Data × Data × Data => q.2.2.left.right.left :=
    Data.primrec_left.comp hfb
  have hfb2 : Primrec fun q : Data × Data × Data => q.2.2.left.right.right :=
    Data.primrec_right.comp hfb
  have hfb22 : Primrec fun q : Data × Data × Data => q.2.2.left.right.right.right :=
    Data.primrec_right.comp hfb2
  have heq : ∀ n : ℕ, PrimrecPred fun q : Data × Data × Data =>
      Data.unaryToNat q.2.2.left.left = n :=
    fun n => PrimrecRel.comp Primrec.eq hftag (const n)
  refine Primrec.ite (PrimrecRel.comp Primrec.eq hk (const Data.nil)) ?_
    (Primrec.ite (heq 0) ?_ (Primrec.ite (heq 1) ?_ (Primrec.ite (heq 2) ?_
      (Primrec.ite (PrimrecRel.comp Primrec.eq hv (const Data.nil)) ?_
        (Primrec.ite (PrimrecRel.comp Primrec.eq (Data.primrec_left.comp hv) (const Data.nil)) ?_
          ?_)))))
  · exact Data.primrec_cons.comp (primrec_retD.comp hv) (Data.primrec_cons.comp henv hk)
  · exact Data.primrec_cons.comp (primrec_evD.comp hfb1)
      (Data.primrec_cons.comp hfb2 (Data.primrec_cons.comp
        (Data.primrec_cons.comp (const (Data.ofNat 1)) hv) hk'))
  · exact Data.primrec_cons.comp (primrec_retD.comp (Data.primrec_cons.comp hfb hv))
      (Data.primrec_cons.comp henv hk')
  · exact Data.primrec_cons.comp (primrec_evD.comp hfb1)
      (Data.primrec_cons.comp (Data.primrec_cons.comp hv hfb2) hk')
  · exact Data.primrec_cons.comp (primrec_retD.comp (const Data.nil)) (Data.primrec_cons.comp hfb2 hk')
  · exact Data.primrec_cons.comp (primrec_retD.comp (Data.primrec_right.comp hv))
      (Data.primrec_cons.comp hfb2 hk')
  · exact Data.primrec_cons.comp (primrec_evD.comp hfb1)
      (Data.primrec_cons.comp (Data.primrec_cons.comp (Data.primrec_right.comp hv) hfb22)
        (Data.primrec_cons.comp (Data.primrec_cons.comp (const (Data.ofNat 3))
          (Data.primrec_cons.comp hfb1
            (Data.primrec_cons.comp (Data.primrec_right.comp hv) hfb22))) hk'))

theorem primrec_stepData : Primrec stepData := by
  have hq : Primrec fun d : Data => (d.left.right, d.right.left, d.right.right) :=
    Primrec.pair (Data.primrec_right.comp Data.primrec_left)
      (Primrec.pair (Data.primrec_left.comp Data.primrec_right)
        (Data.primrec_right.comp Data.primrec_right))
  exact Primrec.ite
    (PrimrecRel.comp Primrec.eq (Data.primrec_left.comp Data.primrec_left) (const Data.nil))
    (primrec_stepEv.comp hq) (primrec_stepRet.comp hq)

theorem primrec_isFinalD : PrimrecPred IsFinalD := by
  have h1 : PrimrecPred fun d : Data => d.left.left ≠ .nil :=
    (PrimrecRel.comp Primrec.eq (Data.primrec_left.comp Data.primrec_left) (const Data.nil)).not
  have h2 : PrimrecPred fun d : Data => d.right.right = .nil :=
    PrimrecRel.comp Primrec.eq (Data.primrec_right.comp Data.primrec_right) (const Data.nil)
  exact h1.and h2

theorem primrec_resultD : Primrec resultD := Data.primrec_right.comp Data.primrec_left

theorem primrec_initData : Primrec₂ initData :=
  Data.primrec_cons.comp (primrec_evD.comp fst)
    (Data.primrec_cons.comp (Data.primrec_cons.comp snd (const Data.nil)) (const Data.nil))

/-! ## Evaluation as a fixed point -/

/-- One iteration of the evaluation loop: stop with the value on a final configuration,
otherwise step. -/
def evalStep (d : Data) : Data ⊕ Data :=
  if IsFinalD d then Sum.inl (resultD d) else Sum.inr (stepData d)

theorem computable_evalStep : Computable evalStep :=
  (Primrec.ite primrec_isFinalD (Primrec.sumInl.comp primrec_resultD)
    (Primrec.sumInr.comp primrec_stepData)).to_comp

/-- Evaluation of the program `p` (as data) on `x`, as a partial function: the fixed
point of the evaluation loop from the initial configuration. -/
def evalData (p x : Data) : Part Data :=
  PFun.fix (fun d => Part.some (evalStep d)) (initData p x)

theorem partrec_evalData : Partrec₂ evalData :=
  (Partrec.fix computable_evalStep).comp
    (primrec_initData.to_comp.comp Computable.fst Computable.snd)

theorem exists_iterate_of_mem_fix {d r : Data}
    (h : r ∈ PFun.fix (fun d => Part.some (evalStep d)) d) :
    ∃ N, IsFinalD (stepData^[N] d) ∧ resultD (stepData^[N] d) = r := by
  refine PFun.fixInduction (C := fun d => ∃ N, IsFinalD (stepData^[N] d) ∧
    resultD (stepData^[N] d) = r) h fun d hd ih => ?_
  by_cases hf : IsFinalD d
  · refine ⟨0, hf, ?_⟩
    rcases PFun.mem_fix_iff.1 hd with h1 | ⟨d', hd', -⟩
    · simp [evalStep, hf] at h1
      exact h1.symm
    · simp [evalStep, hf] at hd'
  · rcases PFun.mem_fix_iff.1 hd with h1 | ⟨d', hd', -⟩
    · simp [evalStep, hf] at h1
    · have hd'' : d' = stepData d := by simpa [evalStep, hf] using hd'
      subst hd''
      obtain ⟨N, hN, hr⟩ := ih _ hd'
      exact ⟨N + 1, by rwa [Function.iterate_succ_apply], by rwa [Function.iterate_succ_apply]⟩

theorem mem_fix_of_steps : ∀ (N : ℕ) (c : Cfg) (r : Data) (e : Env),
    step^[N] c = ⟨.ret r, e, []⟩ → r ∈ PFun.fix (fun d => Part.some (evalStep d)) c.toData := by
  intro N
  induction N with
  | zero =>
    intro c r e h
    simp only [Function.iterate_zero, id] at h
    subst h
    refine PFun.mem_fix_iff.2 (Or.inl ?_)
    have hf : IsFinalD (Cfg.toData ⟨.ret r, e, []⟩) := (isFinalD_toData _).2 ⟨r, e, rfl⟩
    simp [evalStep, hf, resultD_toData]
  | succ N ih =>
    intro c r e h
    by_cases hf : ∃ r' e', c = ⟨.ret r', e', []⟩
    · obtain ⟨r', e', rfl⟩ := hf
      have hfix := Function.iterate_fixed (f := step) (x := ⟨.ret r', e', []⟩) rfl (N + 1)
      rw [hfix] at h
      obtain rfl := Ctrl.ret.inj (Cfg.mk.inj h).1
      refine PFun.mem_fix_iff.2 (Or.inl ?_)
      have hf : IsFinalD (Cfg.toData ⟨.ret r', e', []⟩) := (isFinalD_toData _).2 ⟨r', e', rfl⟩
      simp [evalStep, hf, resultD_toData]
    · have hnf : ¬ IsFinalD c.toData := fun h' => hf ((isFinalD_toData c).1 h')
      refine PFun.mem_fix_iff.2 (Or.inr ⟨(step c).toData, ?_, ?_⟩)
      · simp [evalStep, hnf, stepData_toData]
      · rw [Function.iterate_succ_apply] at h
        exact ih (step c) r e h

/-- Evaluation on data agrees with `Eval`. -/
theorem mem_evalData_iff (c : Prog) (x r : Data) :
    r ∈ evalData c.toData x ↔ ∃ t, c.Runs x r t := by
  rw [halts_iff, evalData, initData_eq]
  constructor
  · intro h
    obtain ⟨N, hN, hr⟩ := exists_iterate_of_mem_fix h
    rw [iterate_stepData_toData, isFinalD_toData] at hN
    obtain ⟨r', e, hc⟩ := hN
    rw [iterate_stepData_toData, hc, resultD_toData] at hr
    subst hr
    exact ⟨N, e, hc⟩
  · rintro ⟨N, e, hN⟩
    exact mem_fix_of_steps N _ r e hN

end Machine

/-! ## Polynomial-time functions are computable -/

theorem evalData_encode {α β : Type*} [SizedEncoding α] [SizedEncoding β] (F : PolyTimeFun α β)
    (a : α) : Machine.evalData (encode F.code) (encode a) = Part.some (encode (F a)) := by
  refine Part.eq_some_iff.2 ?_
  rw [show (encode F.code : Data) = F.code.toData from rfl, Machine.mem_evalData_iff]
  obtain ⟨t, -, h⟩ := F.computes a
  exact ⟨t, h⟩

/-- **The `Data`-level form**: a polynomial-time function of the ambient model, precomposed
with a computable encoding of its input, has a computable *encoded* output. No `Primcodable`
on the output type is needed, which matters — `Prog` deliberately has none (see the module
docstring of `Cost/Codable.lean`), so this is the only way a `PolyTimeFun _ Prog` such as
`GapCompression.samplerProg` can reach a computability proof at all. -/
theorem PolyTimeFun.computable_encode_comp {α β γ : Type*} [SizedEncoding α] [SizedEncoding β]
    [Primcodable γ] (F : PolyTimeFun α β) (h : γ → α)
    (hh : Computable fun c => (encode (h c) : Data)) :
    Computable fun c => (encode (F (h c)) : Data) :=
  Partrec.of_eq_tot (Machine.partrec_evalData.comp (Computable.const (encode F.code)) hh)
    fun c => by rw [evalData_encode]; exact Part.mem_some _

/-- A polynomial-time function of the ambient model, precomposed with a computable
encoding of its input and followed by a computable decoding of its output, is
Mathlib-computable. -/
theorem PolyTimeFun.computable_comp {α β γ : Type*} [SizedEncoding α] [SizedEncoding β]
    [Primcodable γ] [Primcodable β] [Inhabited β] (F : PolyTimeFun α β) (h : γ → α)
    (hh : Computable fun c => (encode (h c) : Data))
    (hβ : Computable fun d : Data => (SizedEncoding.decode d : Option β)) :
    Computable fun c => F (h c) := by
  have h2 : Computable fun c => (SizedEncoding.decode (encode (F (h c)) : Data) : Option β) :=
    hβ.comp (F.computable_encode_comp h hh)
  refine (Primrec.option_getD_default.to_comp.comp h2).of_eq fun c => ?_
  simp [SizedEncoding.decode_encode]

end MIPRE.Cost

end

/- MIPRE.Foundations.Cost.Semidecide -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# Recursively enumerable sets of bit strings are halting sets of the ambient model

`exists_semidecider`: for every recursively enumerable predicate `p` on bit strings (Mathlib's
`REPred`) there is a well-scoped program `S` of the ambient model that halts on the encoding
`encode x` of a bit string `x` exactly when `p x`. This is the form in which the
compressibility criterion (`MIPRE.Cost.compressibility_criterion`) consumes semidecidability
— its hypothesis `hS : ∀ x, Halts S (encode x) ↔ x ∉ B` — and, with `rePred_halts` (the
halting set of a program on encoded strings is recursively enumerable), it identifies `REPred`
on bit strings with the halting sets of the model (`MIPRE.isRE_iff`).

The route is that of `exists_compile`: through `Turing.ToPartrec.Code` and its translation
`Prog.ofCode`, with one obstacle. A `ToPartrec` code cannot see trailing zeros of its input
list (its primitives read `[]` and `0 :: v` alike), whereas the bit `false` encodes as
`nil = ofNat 0`, so no translated code can separate `x` from `x ++ [false]`. So `S` first shifts
every bit up by one — `shiftRevProg`, a `loop`, which reverses the list on the way as loops
naturally do — producing the `encL`-encoding of a list of ones and twos, which a `ToPartrec`
loop (`BitCode.convCode`) folds into the Mathlib code number `Encodable.encode x` of the
original string; a `ToPartrec` code for the r.e. predicate, from
`Turing.ToPartrec.Code.exists_code`, then runs on that number.
-/

namespace MIPRE.Cost

open Turing.ToPartrec (Code)

/-! ## A `ToPartrec` code reading a bit string off a list of ones and twos -/

namespace BitCode

open Turing.ToPartrec.Code

/-- `[a, b, rest...] ↦ [b, a, rest...]` (and `[a] ↦ [0, a]`). -/
def swapCode : Code := .cons (head.comp Code.tail) (.cons head (Code.tail.comp Code.tail))

set_option backward.isDefEq.respectTransparency false in
theorem swapCode_eval (a b : ℕ) (rest : List ℕ) :
    swapCode.eval (a :: b :: rest) = pure (b :: a :: rest) := by
  simp [swapCode]

set_option backward.isDefEq.respectTransparency false in
theorem swapCode_eval_single (a : ℕ) : swapCode.eval [a] = pure [0, a] := by
  simp [swapCode]

/-- The step of the fold, `[acc, n] ↦ pair n acc + 1`, as a function on vectors: it is
`Encodable.encode (b :: l)` from `n = encode b` and `acc = encode l`. -/
def stepFun (v : List.Vector ℕ 2) : ℕ := Nat.pair (v.get 1) v.head + 1

theorem primrec_stepFun : Primrec stepFun :=
  Primrec.succ.comp (Primrec₂.natPair.comp
    (Primrec.vector_get.comp Primrec.id (Primrec.const 1)) Primrec.vector_head)

/-- A `ToPartrec` code for the step of the fold. -/
theorem exists_stepCode :
    ∃ c : Code, ∀ acc n : ℕ, c.eval [acc, n] = pure [Nat.pair n acc + 1] := by
  obtain ⟨c, hc⟩ := exists_code (Nat.Partrec'.prim (Nat.Primrec'.of_prim primrec_stepFun))
  exact ⟨c, fun acc n => hc ⟨[acc, n], rfl⟩⟩

/-- Body of the folding loop, given a step code `cg`: on `[acc, n + 1, rest...]` continue with
`[pair n acc + 1, rest...]`; on `[acc]` (or `[acc, 0, ...]`) stop with `[acc]`. -/
def loopBody (cg : Code) : Code :=
  (Code.case (Code.cons zero (Code.cons head nil))
    (Code.cons (succ.comp zero)
      (Code.cons (cg.comp (Code.cons (head.comp Code.tail) (Code.cons head nil)))
        (Code.tail.comp Code.tail)))).comp swapCode

set_option backward.isDefEq.respectTransparency false in
theorem loopBody_eval_stop (cg : Code) (acc : ℕ) : (loopBody cg).eval [acc] = pure [0, acc] := by
  simp [loopBody, swapCode_eval_single]

set_option backward.isDefEq.respectTransparency false in
theorem loopBody_eval_step (cg : Code)
    (hcg : ∀ acc n : ℕ, cg.eval [acc, n] = pure [Nat.pair n acc + 1]) (acc n : ℕ)
    (rest : List ℕ) :
    (loopBody cg).eval (acc :: (n + 1) :: rest) = pure (1 :: (Nat.pair n acc + 1) :: rest) := by
  simp [loopBody, swapCode_eval, hcg]

/-- The fold computed by the loop: `foldEnc [n₁, …, nₖ] acc` pairs the entries onto the
accumulator from the left. -/
def foldEnc : List ℕ → ℕ → ℕ
  | [], acc => acc
  | n :: w, acc => foldEnc w (Nat.pair n acc + 1)

set_option backward.isDefEq.respectTransparency false in
theorem fix_loopBody_eval (cg : Code)
    (hcg : ∀ acc n : ℕ, cg.eval [acc, n] = pure [Nat.pair n acc + 1]) :
    ∀ (w : List ℕ) (acc : ℕ),
      (Code.fix (loopBody cg)).eval (acc :: w.map (· + 1)) = pure [foldEnc w acc]
  | [], acc => by
    rw [fix_eval]
    refine Part.eq_some_iff.2 (PFun.fix_stop ?_)
    simp [loopBody_eval_stop, foldEnc]
  | n :: w, acc => by
    rw [fix_eval, List.map_cons,
      PFun.fix_fwd_eq (a' := (Nat.pair n acc + 1) :: w.map (· + 1)), ← fix_eval,
      fix_loopBody_eval cg hcg w]
    · rfl
    · simp [loopBody_eval_step cg hcg]

/-- The conversion code: on a list of positive naturals `w.map (· + 1)` it returns
`[foldEnc w 0]`. -/
def convCode (cg : Code) : Code := (Code.fix (loopBody cg)).comp zero'

set_option backward.isDefEq.respectTransparency false in
theorem convCode_eval (cg : Code)
    (hcg : ∀ acc n : ℕ, cg.eval [acc, n] = pure [Nat.pair n acc + 1]) (w : List ℕ) :
    (convCode cg).eval (w.map (· + 1)) = pure [foldEnc w 0] := by
  have h := fix_loopBody_eval cg hcg w 0
  rw [convCode, comp_eval]
  simp only [zero'_eval, Part.bind_eq_bind, Part.pure_eq_some, Part.bind_some]
  exact h

/-- Folding the codes of the bits of `l` onto the code of `m` yields the code of
`l.reverse ++ m`. -/
theorem foldEnc_encode (l m : List Bool) :
    foldEnc (l.map Encodable.encode) (Encodable.encode m) = Encodable.encode (l.reverse ++ m) := by
  induction l generalizing m with
  | nil => simp [foldEnc]
  | cons b l ih =>
    rw [List.map_cons, foldEnc, ← Nat.succ_eq_add_one, ← Encodable.encode_list_cons, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

set_option backward.isDefEq.respectTransparency false in
/-- An r.e. predicate on bit strings is the halting set of a `ToPartrec` code on the list of
shifted bit codes of the reversed string. -/
theorem exists_code_bitStr {p : BitStr → Prop} (hp : REPred p) :
    ∃ c : Code, ∀ x : BitStr,
      (c.eval ((x.reverse.map Encodable.encode).map (· + 1))).Dom ↔ p x := by
  obtain ⟨cg, hcg⟩ := exists_stepCode
  -- the r.e. predicate on code numbers, as a partial function of a one-entry vector
  let f₁ : List.Vector ℕ 1 →. ℕ := fun v =>
    ((Encodable.decode v.head : Option BitStr) : Part BitStr).bind fun x =>
      (Part.assert (p x) fun _ => Part.some ()).map fun _ => (0 : ℕ)
  have hf₁ : Partrec f₁ :=
    Partrec.bind (Computable.ofOption (Computable.decode.comp Computable.vector_head))
      ((hp.comp Computable.snd).map (Computable.const 0).to₂)
  obtain ⟨cm, hcm⟩ := exists_code (Nat.Partrec'.of_part hf₁)
  refine ⟨cm.comp (convCode cg), fun x => ?_⟩
  have h1 : (convCode cg).eval ((x.reverse.map Encodable.encode).map (· + 1)) =
      pure [Encodable.encode x] := by
    rw [convCode_eval cg hcg]
    have := foldEnc_encode x.reverse []
    simp only [List.reverse_reverse, List.append_nil, Encodable.encode_list_nil] at this
    rw [this]
  have h2 := hcm ⟨[Encodable.encode x], rfl⟩
  have h3 : (cm.comp (convCode cg)).eval ((x.reverse.map Encodable.encode).map (· + 1)) =
      pure <$> f₁ ⟨[Encodable.encode x], rfl⟩ := by
    rw [comp_eval]
    simp only [h1, Part.bind_eq_bind, Part.pure_eq_some, Part.bind_some]
    exact h2
  rw [h3]
  have hhead : List.Vector.head (⟨[Encodable.encode x], rfl⟩ : List.Vector ℕ 1) =
      Encodable.encode x := rfl
  have hv : f₁ ⟨[Encodable.encode x], rfl⟩ =
      (Part.assert (p x) fun _ => Part.some ()).map fun _ => (0 : ℕ) := by
    simp only [f₁, hhead, Encodable.encodek, Part.coe_some, Part.bind_some]
  rw [hv, Part.map_eq_map]
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩

end BitCode

/-! ## Shifting the bits up by one, in the ambient model -/

namespace Prog

/-- Body of `shiftRevProg`: on state `cons xs acc`, stop with `acc` if `xs` is empty, otherwise
move `cons nil (head xs)` onto `acc`. -/
def shiftRevBody : Prog :=
  .elim 0 .nil (.elim 0 (.cons .nil (.var 1))
    (.cons (.cons .nil .nil) (.cons (.var 1) (.cons (.cons .nil (.var 0)) (.var 3)))))

/-- `shiftRevProg` on `list l` computes `list ((l.map (cons nil)).reverse)`: on an encoded bit
string, the reversed list of its bits shifted up by one (`cons_nil_ofBool`). -/
def shiftRevProg : Prog := .let_ (.cons (.var 0) .nil) (.loop shiftRevBody)

theorem shiftRevBody_wellScoped : shiftRevBody.WellScoped 1 := by
  simp [shiftRevBody, WellScoped]

theorem shiftRevProg_wellScoped : shiftRevProg.WellScoped 1 :=
  ⟨⟨Nat.zero_lt_one, trivial⟩, ⟨by omega, shiftRevBody_wellScoped.mono (by omega) _⟩⟩

/-- One iteration of `shiftRevBody` on a non-empty list. -/
theorem shiftRevBody_step (h : Data) (l acc : List Data) :
    ∃ t, Eval [.cons (.list (h :: l)) (.list acc)] shiftRevBody
      (.cons (.cons .nil .nil) (.cons (.list l) (.list (.cons .nil h :: acc)))) t :=
  ⟨_, Eval.elim_cons (i := 0) (n := .nil) (a := .list (h :: l)) (b := .list acc) (by simp)
    (Eval.elim_cons (i := 0) (n := .cons .nil (.var 1)) (a := h) (b := .list l) (by simp)
      (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
        (Eval.cons (Eval.var_of_get (i := 1) (v := .list l) (by simp))
          (Eval.cons (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 0) (v := h) (by simp)))
            (Eval.var_of_get (i := 3) (v := .list acc) (by simp))))))⟩

/-- The stopping iteration of `shiftRevBody` on the empty list. -/
theorem shiftRevBody_stop (acc : List Data) :
    ∃ t, Eval [.cons (.list []) (.list acc)] shiftRevBody (.cons .nil (.list acc)) t :=
  ⟨_, Eval.elim_cons (i := 0) (n := .nil) (a := .list []) (b := .list acc) (by simp)
    (Eval.elim_nil (i := 0) (c := _) (by simp)
      (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 1) (v := .list acc) (by simp))))⟩

theorem shiftRevLoop_runs (l acc : List Data) (env : Env) :
    ∃ t, Eval (.cons (.list l) (.list acc) :: env) (.loop shiftRevBody)
      (.list ((l.map (Data.cons .nil)).reverse ++ acc)) t := by
  induction l generalizing acc with
  | nil =>
    obtain ⟨t, h⟩ := shiftRevBody_stop acc
    exact ⟨_, by simpa using
      Eval.loop_stop (Eval.append_of_wellScoped h shiftRevBody_wellScoped env)⟩
  | cons h l ih =>
    obtain ⟨t, hrun⟩ := ih (.cons .nil h :: acc)
    obtain ⟨s, hstep⟩ := shiftRevBody_step h l acc
    have := Eval.loop_step (Eval.append_of_wellScoped hstep shiftRevBody_wellScoped env) hrun
    exact ⟨_, by simpa [List.append_assoc] using this⟩

theorem shiftRevProg_runs (l : List Data) :
    ∃ t, Eval [Data.list l] shiftRevProg (.list ((l.map (Data.cons .nil)).reverse)) t := by
  obtain ⟨t, hrun⟩ := shiftRevLoop_runs l [] [Data.list l]
  exact ⟨_, Eval.let_ (Eval.cons (Eval.var_of_get (i := 0) (v := .list l) (by simp)) (Eval.nil _))
    (by simpa using hrun)⟩

end Prog

/-- A bit shifted up by one is the unary numeral of its code plus one: `false ↦ ofNat 1`,
`true ↦ ofNat 2`. -/
theorem Data.cons_nil_ofBool (b : Bool) :
    Data.cons .nil (Data.ofBool b) = Data.ofNat (Encodable.encode b + 1) := by
  cases b <;> rfl

theorem encode_bitStr_eq (x : BitStr) : (encode x : Data) = Data.list (x.map Data.ofBool) :=
  Data.ofList_eq_list _ _

/-- The output of `shiftRevProg` on an encoded bit string is the `encL`-encoding of the shifted
codes of the bits of the reversed string. -/
theorem Data.list_shift_eq_encL (x : BitStr) :
    Data.list (((x.map Data.ofBool).map (Data.cons .nil)).reverse) =
      encL ((x.reverse.map Encodable.encode).map (· + 1)) := by
  simp only [encL, List.map_map, List.map_reverse, Function.comp_def, Data.cons_nil_ofBool]

/-! ## The semidecider -/

/-- **Recursively enumerable predicates are halting sets.** For every r.e. predicate `p` on bit
strings there is a well-scoped program halting on `encode x` exactly when `p x`: the hypothesis
`hS` of `compressibility_criterion`, for `p := (· ∉ B)`. -/
theorem exists_semidecider {p : BitStr → Prop} (hp : REPred p) :
    ∃ S : Prog, S.WellScoped 1 ∧ ∀ x : BitStr, Halts S (encode x) ↔ p x := by
  obtain ⟨c, hc⟩ := BitCode.exists_code_bitStr hp
  refine ⟨.let_ Prog.shiftRevProg (Prog.ofCode c),
    ⟨Prog.shiftRevProg_wellScoped, (Prog.ofCode_wellScoped c).mono (by omega) _⟩, fun x => ?_⟩
  rw [← hc x, ← Prog.ofCode_halts_iff, ← Data.list_shift_eq_encL, encode_bitStr_eq]
  obtain ⟨s, hpre⟩ := Prog.shiftRevProg_runs (x.map Data.ofBool)
  constructor
  · rintro ⟨r, t, h⟩
    cases h with
    | let_ h₁ h₂ =>
      obtain ⟨rfl, -⟩ := h₁.deterministic hpre
      exact ⟨r, _, Eval.of_append_of_wellScoped (env := [_]) (extra := [_]) h₂
        (Prog.ofCode_wellScoped c)⟩
  · rintro ⟨r, t, h⟩
    exact ⟨r, _, Eval.let_ hpre (Eval.append_of_wellScoped h (Prog.ofCode_wellScoped c) _)⟩

/-! ## The converse: halting sets are recursively enumerable -/

theorem Data.primrec_ofBool : Primrec Data.ofBool :=
  (Primrec.cond Primrec.id (Primrec.const (Data.cons .nil .nil)) (Primrec.const .nil)).of_eq
    fun b => by cases b <;> rfl

theorem Data.ofList_eq_foldr {α : Type*} (f : α → Data) (l : List α) :
    Data.ofList f l = l.foldr (fun a d => Data.cons (f a) d) .nil := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Data.ofList, ih]

/-- The encoding of bit strings as data is primitive recursive. -/
theorem primrec_encode_bitStr : Primrec fun x : BitStr => (encode x : Data) := by
  have hh : Primrec₂ fun (_ : BitStr) (p : Bool × Data) => Data.cons (Data.ofBool p.1) p.2 :=
    Data.primrec_cons.comp (Data.primrec_ofBool.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldr Primrec.id (Primrec.const .nil) hh).of_eq fun x =>
    (Data.ofList_eq_foldr _ _).symm

theorem halts_iff_evalData_dom (S : Prog) (d : Data) :
    Halts S d ↔ (Machine.evalData S.toData d).Dom := by
  rw [Part.dom_iff_mem]
  simp only [Machine.mem_evalData_iff]
  exact Iff.rfl

/-- The halting set of a program on encoded bit strings is recursively enumerable. -/
theorem rePred_halts (S : Prog) : REPred fun x : BitStr => Halts S (encode x) :=
  (Machine.partrec_evalData.comp (Computable.const S.toData)
    primrec_encode_bitStr.to_comp).dom_re.of_eq fun x => (halts_iff_evalData_dom S (encode x)).symm

end MIPRE.Cost

end

/- MIPRE.Foundations.CommutingOperator -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Bipartite commuting-operator strategies and the commuting-operator value

A commuting-operator strategy for a (not necessarily synchronous) game
(blueprint `def:co-strategy-bipartite`): a complex Hilbert space `H`, a unit vector `ψ`,
and POVM families `E x` (first player) and `F y` (second player) of positive operators
summing to one, with every `E x a` commuting with every `F y b`. Its value in a game and
the commuting-operator value `valco(G)` of the game (blueprint `def:co-value-bipartite`)
are the usual ones.

This is the two-prover picture of the commuting-operator model. The synchronous,
tracial commuting strategies of `MIPRE.Foundations.Games` (`CommutingStrategy`,
`commValue`) are the picture used by the compression pipeline; the two agree, for
synchronous games whose questions carry proportional weight on the diagonal, only up to the
rounding of almost-synchronous correlations (blueprint `thm:almost-sync`), which is why both
are defined. Without that weight they can differ by a constant (blueprint
`rem:almost-sync-hypothesis`). The definitions mirror
those of the vendored development `MIPRE/Background/Repetition/CommutingRepetition/`
field by field, so that its theorems transfer by a field-by-field identification.

The Hilbert space lives in universe `0`; by restriction to the separable subspace
cyclically generated by `ψ` under the finitely many effects this loses no generality.
-/

namespace MIPRE

open scoped BigOperators InnerProductSpace

/-- A commuting-operator strategy over question alphabets `X`, `Y` and answer alphabets
`A`, `B` (blueprint `def:co-strategy-bipartite`). -/
structure CommutingOperatorStrategy (X Y A B : Type*)
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] where
  /-- The Hilbert space. -/
  H : Type
  [normedAddCommGroup : NormedAddCommGroup H]
  [innerProductSpace : InnerProductSpace ℂ H]
  [completeSpace : CompleteSpace H]
  /-- The shared state. -/
  ψ : H
  /-- The shared state is a unit vector. -/
  ψ_norm : ‖ψ‖ = 1
  /-- The first player's measurement operators. -/
  E : X → A → H →L[ℂ] H
  /-- The second player's measurement operators. -/
  F : Y → B → H →L[ℂ] H
  /-- The first player's operators are positive. -/
  E_pos : ∀ x a, (E x a).IsPositive
  /-- The second player's operators are positive. -/
  F_pos : ∀ y b, (F y b).IsPositive
  /-- The first player's operators form a POVM for each question. -/
  E_sum : ∀ x, ∑ a, E x a = 1
  /-- The second player's operators form a POVM for each question. -/
  F_sum : ∀ y, ∑ b, F y b = 1
  /-- The two players' operators commute. -/
  commutes : ∀ x y a b, Commute (E x a) (F y b)

attribute [instance] CommutingOperatorStrategy.normedAddCommGroup
  CommutingOperatorStrategy.innerProductSpace CommutingOperatorStrategy.completeSpace

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

namespace CommutingOperatorStrategy

/-- The probability that the players answer `(a, b)` to the questions `(x, y)`:
`⟨ψ| E^x_a F^y_b |ψ⟩`, a real number since the commuting product of two positive
operators is self-adjoint; we take the real part so that the definition carries no proof
obligations. -/
noncomputable def correlation (S : CommutingOperatorStrategy X Y A B)
    (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  (⟪S.ψ, S.E x a (S.F y b S.ψ)⟫_ℂ).re

/-- The value of a commuting-operator strategy in the game `G`. -/
noncomputable def value (G : Game X Y A B) (S : CommutingOperatorStrategy X Y A B) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b,
    G.μ x y * (if G.D x y a b then 1 else 0) * S.correlation x y a b

end CommutingOperatorStrategy

/-- The commuting-operator value `valco(G)` of a game (blueprint
`def:co-value-bipartite`): the supremum of strategy values over all commuting-operator
strategies. -/
noncomputable def commutingOperatorValue (G : Game X Y A B) : ℝ :=
  ⨆ S : CommutingOperatorStrategy X Y A B, S.value G

end MIPRE

end

/- MIPRE.Foundations.Correlations -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/








section

/-!
# Bipartite correlation sets `C_q`, `C_qa`, `C_qc`

The three sets of bipartite correlations `p : X → Y → A → B → ℝ` of Tsirelson's problem
(blueprint `cor:tsirelson`):

* `Cq X Y A B`, the Born probabilities of finite-dimensional tensor-product strategies, with the
  projective measurements of `MIPRE.TensorProductStrategy`;
* `Cqa X Y A B := closure (Cq X Y A B)`, in the product topology;
* `Cqc X Y A B`, the correlations of commuting-operator strategies
  (`MIPRE.CommutingOperatorStrategy`, POVMs on a Hilbert space in universe `0`).

A game pays off linearly in a correlation (`Game.payoff`), and the values of both strategy
classes are that payoff (`TensorProductStrategy.value_eq_payoff`,
`CommutingOperatorStrategy.value_eq_payoff`). Every tensor-product strategy is a
commuting-operator strategy on `ℂ^dA ⊗ ℂ^dB` (`TensorProductStrategy.toCommuting`), so
`Cq ⊆ Cqc` and `quantumValue ≤ commutingOperatorValue`; payoffs on `Cqa` are bounded by the
quantum value, since the payoff is continuous. `Cqa ⊆ Cqc` holds as soon as `Cqc` is closed.

The commuting-operator correlations are nonnegative and sum to one for each question pair
(`CommutingOperatorStrategy.correlation_nonneg`, `correlation_sum`), by Mathlib's
`Commute.mul_nonneg`: the product of two commuting positive operators is positive. So the
commuting-operator value lies in `[0, 1]`.
-/

namespace MIPRE

open scoped BigOperators InnerProductSpace Kronecker
open Matrix

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-! ## The payoff of a correlation -/

/-- The payoff of a correlation `p` in the game `G`: the probability of winning when the
answers `(a, b)` to the questions `(x, y)` are drawn with probability `p x y a b`. -/
noncomputable def Game.payoff (G : Game X Y A B) (p : X → Y → A → B → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) * p x y a b

/-- The payoff is continuous in the correlation. -/
theorem Game.continuous_payoff (G : Game X Y A B) : Continuous G.payoff := by
  unfold Game.payoff
  fun_prop

/-! ## Tensor-product correlations -/

namespace TensorProductStrategy

variable {G : Game X Y A B}

/-- The correlation of a tensor-product strategy: its Born-rule probabilities
`⟨ψ| A^x_a ⊗ B^y_b |ψ⟩`. -/
noncomputable def correlation (S : TensorProductStrategy G) : X → Y → A → B → ℝ :=
  fun x y a b => (star S.ψ ⬝ᵥ ((S.PA.M x a ⊗ₖ S.PB.M y b) *ᵥ S.ψ)).re

/-- The value of a tensor-product strategy is the payoff of its correlation. -/
theorem value_eq_payoff (S : TensorProductStrategy G) : S.value = G.payoff S.correlation := rfl

/-- The correlation does not depend on the game the strategy is attached to. -/
@[simp] theorem correlation_copy (S : TensorProductStrategy G) (G' : Game X Y A B) :
    (S.copy G').correlation = S.correlation := rfl

end TensorProductStrategy

variable (X Y A B) in
/-- **`C_q`**: the correlations of finite-dimensional tensor-product strategies. The game is
immaterial (`TensorProductStrategy` only carries it as an index), so the definition quantifies
over the strategy data directly; `mem_Cq_iff` restates it for any game. -/
def Cq : Set (X → Y → A → B → ℝ) :=
  {p | ∃ (dA dB : ℕ) (ψ : Fin dA × Fin dB → ℂ) (_ : star ψ ⬝ᵥ ψ = 1)
      (PA : ProjectiveMeasurement X A (Matrix (Fin dA) (Fin dA) ℂ))
      (PB : ProjectiveMeasurement Y B (Matrix (Fin dB) (Fin dB) ℂ)),
      p = fun x y a b => (star ψ ⬝ᵥ ((PA.M x a ⊗ₖ PB.M y b) *ᵥ ψ)).re}

variable (X Y A B) in
/-- **`C_qa`**: the closure of `C_q`. -/
def Cqa : Set (X → Y → A → B → ℝ) := closure (Cq X Y A B)

/-- The correlation of a tensor-product strategy lies in `C_q`. -/
theorem TensorProductStrategy.correlation_mem_Cq {G : Game X Y A B}
    (S : TensorProductStrategy G) : S.correlation ∈ Cq X Y A B :=
  ⟨S.dA, S.dB, S.ψ, S.ψ_unit, S.PA, S.PB, rfl⟩

/-- Membership in `C_q`, through the strategies of any game on the same alphabets. -/
theorem mem_Cq_iff (G : Game X Y A B) {p : X → Y → A → B → ℝ} :
    p ∈ Cq X Y A B ↔ ∃ S : TensorProductStrategy G, S.correlation = p := by
  constructor
  · rintro ⟨dA, dB, ψ, hψ, PA, PB, rfl⟩
    exact ⟨⟨dA, dB, ψ, hψ, PA, PB⟩, rfl⟩
  · rintro ⟨S, rfl⟩
    exact S.correlation_mem_Cq

/-- The payoff of a quantum correlation is at most the quantum value. -/
theorem payoff_le_quantumValue_of_mem_Cq (G : Game X Y A B) {p : X → Y → A → B → ℝ}
    (hp : p ∈ Cq X Y A B) : G.payoff p ≤ quantumValue G := by
  obtain ⟨S, rfl⟩ := (mem_Cq_iff G).1 hp
  exact le_ciSup (TensorProductStrategy.bddAbove_range_value G) S

/-- The payoff of a correlation in `C_qa` is at most the quantum value: the payoff is
continuous, so the bound passes to the closure. -/
theorem payoff_le_quantumValue_of_mem_Cqa (G : Game X Y A B) {p : X → Y → A → B → ℝ}
    (hp : p ∈ Cqa X Y A B) : G.payoff p ≤ quantumValue G := by
  have hclosed : IsClosed {p : X → Y → A → B → ℝ | G.payoff p ≤ quantumValue G} :=
    isClosed_le G.continuous_payoff continuous_const
  exact closure_minimal (fun q hq => payoff_le_quantumValue_of_mem_Cq G hq) hclosed hp

/-! ## Commuting-operator correlations -/

namespace CommutingOperatorStrategy

variable (S : CommutingOperatorStrategy X Y A B)

/-- The value of a commuting-operator strategy is the payoff of its correlation. -/
theorem value_eq_payoff (G : Game X Y A B) : S.value G = G.payoff S.correlation := rfl

/-- The joint effect `E^x_a F^y_b` is a positive operator: the product of two commuting
positive operators. -/
theorem isPositive_mul (x : X) (y : Y) (a : A) (b : B) : (S.E x a * S.F y b).IsPositive := by
  rw [← ContinuousLinearMap.nonneg_iff_isPositive]
  exact Commute.mul_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive (S.E x a)).2 (S.E_pos x a))
    ((ContinuousLinearMap.nonneg_iff_isPositive (S.F y b)).2 (S.F_pos y b)) (S.commutes x y a b)

/-- Commuting-operator correlations are nonnegative. -/
theorem correlation_nonneg (x : X) (y : Y) (a : A) (b : B) : 0 ≤ S.correlation x y a b := by
  exact (S.isPositive_mul x y a b).re_inner_nonneg_right S.ψ

/-- For each question pair, commuting-operator correlations sum to one. -/
theorem correlation_sum (x : X) (y : Y) : ∑ a, ∑ b, S.correlation x y a b = 1 := by
  have h : ∑ a, ∑ b, ⟪S.ψ, S.E x a (S.F y b S.ψ)⟫_ℂ = 1 := by
    have hF : ∑ b, S.F y b S.ψ = S.ψ := by
      rw [← _root_.sum_apply, S.F_sum y]; rfl
    have hE : ∑ a, S.E x a S.ψ = S.ψ := by
      rw [← _root_.sum_apply, S.E_sum x]; rfl
    have hsum : ∑ a, ∑ b, S.E x a (S.F y b S.ψ) = S.ψ := by
      simp_rw [← map_sum, hF, hE]
    calc ∑ a, ∑ b, ⟪S.ψ, S.E x a (S.F y b S.ψ)⟫_ℂ
        = ⟪S.ψ, ∑ a, ∑ b, S.E x a (S.F y b S.ψ)⟫_ℂ := by simp only [inner_sum]
      _ = 1 := by
        rw [hsum, inner_self_eq_norm_sq_to_K, S.ψ_norm]
        simp
  have := congrArg Complex.re h
  simpa [correlation, Complex.re_sum] using this

/-- The value of a commuting-operator strategy is nonnegative. -/
theorem value_nonneg (G : Game X Y A B) : 0 ≤ S.value G := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have hind : (0 : ℝ) ≤ if G.D x y a b then 1 else 0 := by split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg (G.μ_nonneg x y) hind) (S.correlation_nonneg x y a b)

/-- The value of a commuting-operator strategy is at most one. -/
theorem value_le_one (G : Game X Y A B) : S.value G ≤ 1 := by
  calc S.value G ≤ ∑ x, ∑ y, G.μ x y * ∑ a, ∑ b, S.correlation x y a b := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        cases hD : G.D x y a b with
        | false =>
          simpa [hD] using mul_nonneg (G.μ_nonneg x y) (S.correlation_nonneg x y a b)
        | true => simp
    _ = ∑ x, ∑ y, G.μ x y := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [S.correlation_sum, mul_one]
    _ = 1 := G.μ_sum_one

end CommutingOperatorStrategy

/-- The values of commuting-operator strategies are bounded above (by one). -/
theorem CommutingOperatorStrategy.bddAbove_range_value (G : Game X Y A B) :
    BddAbove (Set.range fun S : CommutingOperatorStrategy X Y A B => S.value G) :=
  ⟨1, by rintro r ⟨S, rfl⟩; exact S.value_le_one G⟩

/-- A strategy's value is at most the commuting-operator value. -/
theorem CommutingOperatorStrategy.value_le_commutingOperatorValue (G : Game X Y A B)
    (S : CommutingOperatorStrategy X Y A B) : S.value G ≤ commutingOperatorValue G :=
  le_ciSup (CommutingOperatorStrategy.bddAbove_range_value G) S

/-- The commuting-operator value is nonnegative. -/
theorem commutingOperatorValue_nonneg (G : Game X Y A B) : 0 ≤ commutingOperatorValue G :=
  Real.iSup_nonneg fun S => S.value_nonneg G

/-- The commuting-operator value is at most one. -/
theorem commutingOperatorValue_le_one (G : Game X Y A B) : commutingOperatorValue G ≤ 1 :=
  Real.iSup_le (fun S => S.value_le_one G) zero_le_one

variable (X Y A B) in
/-- **`C_qc`**: the correlations of commuting-operator strategies. -/
def Cqc : Set (X → Y → A → B → ℝ) :=
  Set.range fun S : CommutingOperatorStrategy X Y A B => S.correlation

/-- The payoff of a commuting-operator correlation is at most the commuting-operator value. -/
theorem payoff_le_commutingOperatorValue_of_mem_Cqc (G : Game X Y A B)
    {p : X → Y → A → B → ℝ} (hp : p ∈ Cqc X Y A B) : G.payoff p ≤ commutingOperatorValue G := by
  obtain ⟨S, rfl⟩ := hp
  exact S.value_le_commutingOperatorValue G

/-! ## Tensor-product strategies are commuting-operator strategies -/

namespace TensorProductStrategy

variable {G : Game X Y A B}

/-- A projection on Euclidean space, as the image of a self-adjoint idempotent matrix, is a
positive operator. -/
theorem isPositive_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hs : star P = P) (hp : P * P = P) :
    (toEuclideanCLM (𝕜 := ℂ) P).IsPositive := by
  rw [← ContinuousLinearMap.nonneg_iff_isPositive]
  have h : toEuclideanCLM (𝕜 := ℂ) P
      = star (toEuclideanCLM (𝕜 := ℂ) P) * toEuclideanCLM (𝕜 := ℂ) P := by
    rw [← map_star, ← map_mul, hs, hp]
  rw [h]
  exact star_mul_self_nonneg _

theorem kronecker_sum_left {m n : Type*} {ι : Type*} (s : Finset ι)
    (P : ι → Matrix m m ℂ) (Q : Matrix n n ℂ) :
    (∑ i ∈ s, P i) ⊗ₖ Q = ∑ i ∈ s, P i ⊗ₖ Q := by
  ext p q
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

theorem kronecker_sum_right {m n : Type*} {ι : Type*} (s : Finset ι)
    (P : Matrix m m ℂ) (Q : ι → Matrix n n ℂ) :
    P ⊗ₖ (∑ i ∈ s, Q i) = ∑ i ∈ s, P ⊗ₖ Q i := by
  ext p q
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

/-- **Finite-dimensional tensor-product data as a commuting-operator strategy**, on the
Euclidean space `ℂ^(dA × dB)`: the first player measures `A^x_a ⊗ 1`, the second `1 ⊗ B^y_b`. -/
noncomputable def ofTensor {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (PA : ProjectiveMeasurement X A (Matrix (Fin dA) (Fin dA) ℂ))
    (PB : ProjectiveMeasurement Y B (Matrix (Fin dB) (Fin dB) ℂ)) :
    CommutingOperatorStrategy X Y A B where
  H := EuclideanSpace ℂ (Fin dA × Fin dB)
  ψ := WithLp.toLp 2 ψ
  ψ_norm := by
    have h := MIPRE.ValueApprox.norm_sq_toLp ψ
    rw [hψ, Complex.one_re] at h
    nlinarith [norm_nonneg (WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin dA × Fin dB))]
  E x a := toEuclideanCLM (𝕜 := ℂ) (PA.M x a ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ))
  F y b := toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ PB.M y b)
  E_pos x a := by
    refine isPositive_toEuclideanCLM ?_ ?_
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        ← Matrix.star_eq_conjTranspose, PA.selfAdjoint, Matrix.conjTranspose_one]
    · rw [← Matrix.mul_kronecker_mul, PA.projective, Matrix.mul_one]
  F_pos y b := by
    refine isPositive_toEuclideanCLM ?_ ?_
    · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.star_eq_conjTranspose, PB.selfAdjoint]
    · rw [← Matrix.mul_kronecker_mul, PB.projective, Matrix.mul_one]
  E_sum x := by
    rw [← map_sum, ← kronecker_sum_left, PA.normalized, Matrix.one_kronecker_one, map_one]
  F_sum y := by
    rw [← map_sum, ← kronecker_sum_right, PB.normalized, Matrix.one_kronecker_one, map_one]
  commutes x y a b := by
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

/-- The embedding preserves the Born probabilities. -/
theorem correlation_ofTensor {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (PA : ProjectiveMeasurement X A (Matrix (Fin dA) (Fin dA) ℂ))
    (PB : ProjectiveMeasurement Y B (Matrix (Fin dB) (Fin dB) ℂ)) :
    (ofTensor ψ hψ PA PB).correlation =
      fun x y a b => (star ψ ⬝ᵥ ((PA.M x a ⊗ₖ PB.M y b) *ᵥ ψ)).re := by
  funext x y a b
  change (⟪(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin dA × Fin dB)),
    toEuclideanCLM (𝕜 := ℂ) (PA.M x a ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ))
      (toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ PB.M y b)
        (WithLp.toLp 2 ψ))⟫_ℂ).re = _
  rw [toEuclideanCLM_toLp, toEuclideanCLM_toLp, MIPRE.ValueApprox.inner_toLp_toLp,
    Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **A tensor-product strategy is a commuting-operator strategy.** -/
noncomputable def toCommuting (S : TensorProductStrategy G) : CommutingOperatorStrategy X Y A B :=
  ofTensor S.ψ S.ψ_unit S.PA S.PB

/-- The embedding preserves the correlation. -/
theorem correlation_toCommuting (S : TensorProductStrategy G) :
    S.toCommuting.correlation = S.correlation :=
  correlation_ofTensor _ _ _ _

/-- The embedding preserves the value. -/
theorem value_toCommuting (S : TensorProductStrategy G) : S.toCommuting.value G = S.value := by
  rw [CommutingOperatorStrategy.value_eq_payoff, correlation_toCommuting, value_eq_payoff]

end TensorProductStrategy

/-- `C_q ⊆ C_qc`. -/
theorem Cq_subset_Cqc : Cq X Y A B ⊆ Cqc X Y A B := by
  rintro p ⟨dA, dB, ψ, hψ, PA, PB, rfl⟩
  exact ⟨TensorProductStrategy.ofTensor ψ hψ PA PB,
    TensorProductStrategy.correlation_ofTensor _ _ _ _⟩

/-- The quantum value is at most the commuting-operator value. -/
theorem quantumValue_le_commutingOperatorValue (G : Game X Y A B) :
    quantumValue G ≤ commutingOperatorValue G :=
  Real.iSup_le (fun S => S.value_toCommuting ▸ S.toCommuting.value_le_commutingOperatorValue G)
    (commutingOperatorValue_nonneg G)

/-- `C_qa ⊆ C_qc` once `C_qc` is closed. -/
theorem Cqa_subset_Cqc_of_isClosed (h : IsClosed (Cqc X Y A B)) : Cqa X Y A B ⊆ Cqc X Y A B :=
  closure_minimal Cq_subset_Cqc h

end MIPRE

end

/- MIPRE.Foundations.GameDouble -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The doubled question set

A game description denotes a *synchronous* game by construction: `GameData.game` rejects
unequal answers at equal questions whatever its acceptance table holds, while a verifier's
game does no such thing. So a description can match `𝒱_n` only where `𝒱_n` happens to be
synchronous (`MIPRE.Verifier.isSynchronousAt_of_game_matches`), and membership in the class
`B` of the halting reduction does not ask for synchronicity — which is exactly the seam
blueprint `lem:halting-semidecider` records, the semidecider needing the tabulation's value
to equal `val*` at every bounded string.

`Game.doubled` closes it, and does so without weakening anything. The doubled game plays on
`Bool × X`: Alice is asked a question tagged `false`, Bob one tagged `true`, and every other
pair — the diagonal included — carries no weight and is rejected outright. Two consequences,
and both are what make this cheap:

* it is a `SynchronousGame` for *any* game, its `synchronous` field holding for free, since
  `p = q` forces equal tags and so fails the tag test. The description's veto is no longer a
  constraint on the verifier; it is implied by the distribution.
* because the decision predicate also rejects off the tag block, a description matching the
  doubled game matches it *totally*, on every question pair including the diagonal. So
  `quantumValue_eq_of_equiv` and `SyncStrategy.isPCC_relabel` apply unchanged, and no
  support-restricted version of either is needed.

The value is untouched in both senses that the halting reduction uses:

* `quantumValue_doubled`, by a two-sided `iSup` argument on `TensorProductStrategy.double`
  and `undouble` — a strategy for the doubled game restricts to Alice's `(false, ·)` and
  Bob's `(true, ·)` measurements, and one for the original ignores the tag;
* `SyncStrategy.double` with `value_double` and `isPCC_double`, which is the direction
  completeness needs. The doubling adds no commutation obligation: `IsPCC` is quantified
  over the support of `μ`, and the doubled support maps into the original one.

`Game.sum_doubled` is the one computation, strategy-agnostic so that it serves both values.
-/

namespace MIPRE

open Matrix Kronecker
open scoped ComplexOrder

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]

namespace Game

/-- **The doubled game.** Alice's questions carry the tag `false` and Bob's the tag `true`;
every other pair carries no weight and is rejected. Synchronous for free. -/
def doubled (G : Game X X A A) : SynchronousGame (Bool × X) A where
  μ p q := if p.1 = false ∧ q.1 = true then G.μ p.2 q.2 else 0
  μ_nonneg p q := by split_ifs; exacts [G.μ_nonneg _ _, le_rfl]
  μ_sum_one := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [G.μ_sum_one]
  D p q a b := if p.1 = false ∧ q.1 = true then G.D p.2 q.2 a b else false
  synchronous p a b _ := by
    rcases p with ⟨t, x⟩
    cases t <;> simp

@[simp] theorem doubled_μ (G : Game X X A A) (p q : Bool × X) :
    G.doubled.μ p q = if p.1 = false ∧ q.1 = true then G.μ p.2 q.2 else 0 := rfl

@[simp] theorem doubled_D (G : Game X X A A) (p q : Bool × X) (a b : A) :
    G.doubled.D p q a b = if p.1 = false ∧ q.1 = true then G.D p.2 q.2 a b else false := rfl

/-- The one computation the doubling needs, in a form independent of what kind of strategy is
being summed: the four-fold sum over the doubled alphabets collapses to the original one, the
three blocks other than `(false, ·), (true, ·)` contributing zero. -/
theorem sum_doubled (G : Game X X A A) (f : (Bool × X) → (Bool × X) → A → A → ℝ) :
    (∑ p, ∑ q, ∑ a, ∑ b,
        G.doubled.μ p q * (if G.doubled.D p q a b then 1 else 0) * f p q a b)
      = ∑ x, ∑ y, ∑ a, ∑ b,
          G.μ x y * (if G.D x y a b then 1 else 0) * f (false, x) (true, y) a b := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, doubled_μ, doubled_D]
  simp

end Game

/-! ## Tensor-product strategies through the doubling -/

namespace TensorProductStrategy

/-- A strategy for the doubled game, read on the original: Alice keeps her measurements at
`(false, ·)`, Bob his at `(true, ·)`. -/
def undouble {G : Game X X A A} (S : TensorProductStrategy G.doubled.toGame) :
    TensorProductStrategy G :=
  S.relabel G (fun x => (false, x)) (fun y => (true, y)) (Equiv.refl A) (Equiv.refl A)

/-- A strategy for the original game, read on the doubled one: both players ignore the tag. -/
def double {G : Game X X A A} (S : TensorProductStrategy G) :
    TensorProductStrategy G.doubled.toGame :=
  S.relabel G.doubled.toGame (fun p => p.2) (fun q => q.2) (Equiv.refl A) (Equiv.refl A)

theorem value_undouble {G : Game X X A A} (S : TensorProductStrategy G.doubled.toGame) :
    S.undouble.value = S.value := by
  rw [show S.value = ∑ p, ∑ q, ∑ a, ∑ b, G.doubled.μ p q *
      (if G.doubled.D p q a b then 1 else 0) *
      (star S.ψ ⬝ᵥ ((S.PA.M p a ⊗ₖ S.PB.M q b) *ᵥ S.ψ)).re from rfl,
    Game.sum_doubled]
  rfl

theorem value_double {G : Game X X A A} (S : TensorProductStrategy G) :
    S.double.value = S.value := by
  rw [show S.double.value = ∑ p, ∑ q, ∑ a, ∑ b, G.doubled.μ p q *
      (if G.doubled.D p q a b then 1 else 0) *
      (star S.ψ ⬝ᵥ ((S.PA.M p.2 a ⊗ₖ S.PB.M q.2 b) *ᵥ S.ψ)).re from rfl,
    Game.sum_doubled]
  rfl

end TensorProductStrategy

/-- **The doubling preserves the quantum value.** Each direction is one strategy transported
and one `le_ciSup`; `TensorProductStrategy` carries no field mentioning the game, so `relabel`
is a bijection of the two index types of the supremum. -/
theorem quantumValue_doubled (G : Game X X A A) :
    quantumValue G.doubled.toGame = quantumValue G := by
  apply le_antisymm
  · refine Real.iSup_le (fun S => ?_) (quantumValue_nonneg _)
    rw [← S.value_undouble]
    exact le_ciSup (TensorProductStrategy.bddAbove_range_value G) S.undouble
  · refine Real.iSup_le (fun S => ?_) (quantumValue_nonneg _)
    rw [← S.value_double]
    exact le_ciSup (TensorProductStrategy.bddAbove_range_value G.doubled.toGame) S.double

/-! ## Synchronous strategies through the doubling -/

namespace SyncStrategy

variable {G : SynchronousGame X A}

/-- A synchronous strategy played on the doubled game: the same measurement at `(b, x)` for
both tags. -/
def double (S : SyncStrategy G) : SyncStrategy G.toGame.doubled :=
  S.relabel G.toGame.doubled (fun p => p.2) (Equiv.refl A)

theorem value_double (S : SyncStrategy G) : S.double.value = S.value := by
  rw [value_eq, value_eq,
    show (∑ p, ∑ q, ∑ a, ∑ b, G.toGame.doubled.μ p q *
        (if G.toGame.doubled.D p q a b then 1 else 0) *
        ((S.double.P.M p a * S.double.P.M q b).trace.re / (S.double.d : ℝ)))
      = ∑ p, ∑ q, ∑ a, ∑ b, G.toGame.doubled.μ p q *
        (if G.toGame.doubled.D p q a b then 1 else 0) *
        ((S.P.M p.2 a * S.P.M q.2 b).trace.re / (S.d : ℝ)) from rfl,
    Game.sum_doubled]
  rfl

/-- **The doubled strategy is PCC.** The worry is the right one and the answer is no: a
question pair of the doubled game carries weight only when it is `((false, x), (true, y))`
with `(x, y)` carrying weight in the original, so the doubled support maps *into* the original
one and no commutation obligation is added. -/
theorem isPCC_double {S : SyncStrategy G} (hS : S.IsPCC) : S.double.IsPCC := by
  intro p q hpq a b
  refine hS p.2 q.2 ?_ a b
  rw [Game.doubled_μ] at hpq
  split_ifs at hpq with h
  · exact hpq
  · exact absurd hpq (lt_irrefl 0)

/-- The support-restricted `SyncStrategy.isPCC_relabel`: the commutation condition is
quantified over the support of `μ`, so a relabeling that only shrinks the support transports
it. `isPCC_relabel` is the case of a total `hμ`. Not used by the doubling — whose relabelings
are total — and kept because it is the general statement. -/
theorem isPCC_relabel_of_support {X' A' : Type*} [Fintype X'] [Fintype A'] [DecidableEq A']
    {S : SyncStrategy G} (hS : S.IsPCC) (G' : SynchronousGame X' A') (eX : X' → X)
    (eA : A' ≃ A) (hμ : ∀ x' y', 0 < G'.μ x' y' → 0 < G.μ (eX x') (eX y')) :
    (S.relabel G' eX eA).IsPCC :=
  fun x' y' hxy _ _ => hS _ _ (hμ x' y' hxy) _ _

end SyncStrategy

end MIPRE

end

/- MIPRE.Foundations.CommutingTransport -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Transport of commuting-operator strategies

The commuting-operator counterparts of the transport lemmas of `GameTransport.lean` and
`GameDouble.lean`, for the bipartite commuting-operator value `ω_co`
(`MIPRE.commutingOperatorValue`), in which the `MIP^co = coRE` track reads the halting
reduction (`planning/mipco-track.md`, Phase 0):

* **Relabeling.** `commutingOperatorValue_eq_of_equiv`: games related by equivalences of their
  four alphabets, with matching distribution and decision predicate, have the same
  commuting-operator value. Strategies are transported by `CommutingOperatorStrategy.relabel`.
* **Monotonicity.** `commutingOperatorValue_mono`: accepting more answer tuples, on the same
  alphabets and distribution, can only raise the value. A commuting-operator strategy does not
  mention the game it is played in, so the *same* strategy is played.
* **Answer extension.** `commutingOperatorValue_extendAnswers`: enlarging the answer alphabets
  by answers that are always rejected does not change the value. From the small game to the
  large one a strategy extends by the zero operator on the new answers
  (`CommutingOperatorStrategy.extendAnswers`); from the large game to the small one the new
  answers are merged into an old one (`CommutingOperatorStrategy.mergeAnswers`). For POVMs the
  merge is a sum of positive operators and needs none of the orthogonality that
  `ProjectiveMeasurement.merge` does.
* **Doubling.** `commutingOperatorValue_doubled`: the doubled game (`MIPRE.Game.doubled`) has
  the commuting-operator value of the game it doubles, by the same two relabelings as
  `quantumValue_doubled` and the same computation `Game.sum_doubled`.
-/

namespace MIPRE

open scoped BigOperators InnerProductSpace

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

namespace CommutingOperatorStrategy

/-! ## Relabeling -/

/-- Play `S` through relabelings of the questions (any maps) and of the answers
(equivalences). The Hilbert space and the state are those of `S`. -/
def relabel {X' Y' A' B' : Type*} [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B']
    (S : CommutingOperatorStrategy X Y A B) (eX : X' → X) (eY : Y' → Y) (eA : A' ≃ A)
    (eB : B' ≃ B) : CommutingOperatorStrategy X' Y' A' B' where
  H := S.H
  ψ := S.ψ
  ψ_norm := S.ψ_norm
  E x' a' := S.E (eX x') (eA a')
  F y' b' := S.F (eY y') (eB b')
  E_pos x' a' := S.E_pos _ _
  F_pos y' b' := S.F_pos _ _
  E_sum x' := by rw [eA.sum_comp fun a => S.E (eX x') a]; exact S.E_sum _
  F_sum y' := by rw [eB.sum_comp fun b => S.F (eY y') b]; exact S.F_sum _
  commutes x' y' a' b' := S.commutes _ _ _ _

@[simp] theorem relabel_correlation {X' Y' A' B' : Type*} [Fintype X'] [Fintype Y'] [Fintype A']
    [Fintype B'] (S : CommutingOperatorStrategy X Y A B) (eX : X' → X) (eY : Y' → Y)
    (eA : A' ≃ A) (eB : B' ≃ B) (x' : X') (y' : Y') (a' : A') (b' : B') :
    (S.relabel eX eY eA eB).correlation x' y' a' b' =
      S.correlation (eX x') (eY y') (eA a') (eB b') := rfl

/-- Relabeling along equivalences with matching distribution and decision predicate
preserves the value. -/
theorem value_relabel {X' Y' A' B' : Type*} [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B']
    (S : CommutingOperatorStrategy X Y A B) (G : Game X Y A B) (G' : Game X' Y' A' B')
    (eX : X' ≃ X) (eY : Y' ≃ Y) (eA : A' ≃ A) (eB : B' ≃ B)
    (hμ : ∀ x' y', G'.μ x' y' = G.μ (eX x') (eY y'))
    (hD : ∀ x' y' a' b', G'.D x' y' a' b' = G.D (eX x') (eY y') (eA a') (eB b')) :
    (S.relabel eX eY eA eB).value G' = S.value G := by
  unfold value
  symm
  refine Fintype.sum_equiv eX.symm _ _ fun x => Fintype.sum_equiv eY.symm _ _ fun y =>
    Fintype.sum_equiv eA.symm _ _ fun a => Fintype.sum_equiv eB.symm _ _ fun b => ?_
  simp only [hμ, hD, relabel_correlation, Equiv.apply_symm_apply]

/-- Accepting more answer tuples raises the value of a strategy. -/
theorem value_le_of_accepts_imp (S : CommutingOperatorStrategy X Y A B) (G G' : Game X Y A B)
    (hμ : ∀ x y, G'.μ x y = G.μ x y)
    (hD : ∀ x y a b, G.D x y a b = true → G'.D x y a b = true) :
    S.value G ≤ S.value G' := by
  unfold value
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rw [hμ]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (G.μ_nonneg x y))
    (S.correlation_nonneg x y a b)
  cases h : G.D x y a b with
  | false => by_cases h' : G'.D x y a b = true <;> simp [h']
  | true => rw [hD x y a b h]

/-! ## Answer extension and merging -/

/-- Extend the answer alphabets along embeddings, with the zero operator on the new
answers. -/
noncomputable def extendAnswers {A' B' : Type*} [Fintype A'] [Fintype B']
    (S : CommutingOperatorStrategy X Y A B) (ιA : A ↪ A') (ιB : B ↪ B') :
    CommutingOperatorStrategy X Y A' B' where
  H := S.H
  ψ := S.ψ
  ψ_norm := S.ψ_norm
  E x a' := Function.extend ιA (S.E x) 0 a'
  F y b' := Function.extend ιB (S.F y) 0 b'
  E_pos x a' := by
    by_cases h : ∃ a, ιA a = a'
    · obtain ⟨a, rfl⟩ := h
      rw [ιA.injective.extend_apply]
      exact S.E_pos x a
    · rw [Function.extend_apply' _ _ _ h]
      exact ContinuousLinearMap.isPositive_zero
  F_pos y b' := by
    by_cases h : ∃ b, ιB b = b'
    · obtain ⟨b, rfl⟩ := h
      rw [ιB.injective.extend_apply]
      exact S.F_pos y b
    · rw [Function.extend_apply' _ _ _ h]
      exact ContinuousLinearMap.isPositive_zero
  E_sum x := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ιA)) ?_, Finset.sum_map]
    · simp only [ιA.injective.extend_apply]
      exact S.E_sum x
    · intro a' _ ha'
      rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ =>
        ha' (Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩)]
      rfl
  F_sum y := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ιB)) ?_, Finset.sum_map]
    · simp only [ιB.injective.extend_apply]
      exact S.F_sum y
    · intro b' _ hb'
      rw [Function.extend_apply' _ _ _ fun ⟨b, hb⟩ =>
        hb' (Finset.mem_map.2 ⟨b, Finset.mem_univ b, hb⟩)]
      rfl
  commutes x y a' b' := by
    by_cases ha : ∃ a, ιA a = a'
    · obtain ⟨a, rfl⟩ := ha
      rw [ιA.injective.extend_apply]
      by_cases hb : ∃ b, ιB b = b'
      · obtain ⟨b, rfl⟩ := hb
        rw [ιB.injective.extend_apply]
        exact S.commutes x y a b
      · rw [Function.extend_apply' _ _ _ hb]
        exact Commute.zero_right _
    · rw [Function.extend_apply' _ _ _ ha]
      exact Commute.zero_left _

section extendAnswers

variable {A' B' : Type*} [Fintype A'] [Fintype B'] (S : CommutingOperatorStrategy X Y A B)
  (ιA : A ↪ A') (ιB : B ↪ B')

@[simp] theorem extendAnswers_E_apply (x : X) (a : A) :
    (S.extendAnswers ιA ιB).E x (ιA a) = S.E x a :=
  ιA.injective.extend_apply _ _ a

theorem extendAnswers_E_of_not_mem (x : X) {a' : A'} (h : ¬∃ a, ιA a = a') :
    (S.extendAnswers ιA ιB).E x a' = 0 :=
  Function.extend_apply' _ _ _ h

@[simp] theorem extendAnswers_F_apply (y : Y) (b : B) :
    (S.extendAnswers ιA ιB).F y (ιB b) = S.F y b :=
  ιB.injective.extend_apply _ _ b

theorem extendAnswers_F_of_not_mem (y : Y) {b' : B'} (h : ¬∃ b, ιB b = b') :
    (S.extendAnswers ιA ιB).F y b' = 0 :=
  Function.extend_apply' _ _ _ h

/-- On the old answers the extended strategy has the old correlation. -/
theorem correlation_extendAnswers (x : X) (y : Y) (a : A) (b : B) :
    (S.extendAnswers ιA ιB).correlation x y (ιA a) (ιB b) = S.correlation x y a b := by
  show (⟪S.ψ, (S.extendAnswers ιA ιB).E x (ιA a) ((S.extendAnswers ιA ιB).F y (ιB b) S.ψ)⟫_ℂ).re
    = _
  rw [extendAnswers_E_apply, extendAnswers_F_apply]
  rfl

/-- Off the range of `ιA` the extended strategy has correlation `0`. -/
theorem correlation_extendAnswers_of_not_mem_left (x : X) (y : Y) {a' : A'} (b' : B')
    (h : ¬∃ a, ιA a = a') : (S.extendAnswers ιA ιB).correlation x y a' b' = 0 := by
  show (⟪(S.extendAnswers ιA ιB).ψ, (S.extendAnswers ιA ιB).E x a'
    ((S.extendAnswers ιA ιB).F y b' (S.extendAnswers ιA ιB).ψ)⟫_ℂ).re = 0
  rw [extendAnswers_E_of_not_mem _ _ _ _ h]
  simp

/-- Off the range of `ιB` the extended strategy has correlation `0`. -/
theorem correlation_extendAnswers_of_not_mem_right (x : X) (y : Y) (a' : A') {b' : B'}
    (h : ¬∃ b, ιB b = b') : (S.extendAnswers ιA ιB).correlation x y a' b' = 0 := by
  show (⟪(S.extendAnswers ιA ιB).ψ, (S.extendAnswers ιA ιB).E x a'
    ((S.extendAnswers ιA ιB).F y b' (S.extendAnswers ιA ιB).ψ)⟫_ℂ).re = 0
  rw [extendAnswers_F_of_not_mem _ _ _ _ h]
  simp

/-- Zero extension preserves the value, whatever the decision predicate does on the new
answers: their terms vanish. -/
theorem value_extendAnswers (G : Game X Y A B) (G' : Game X Y A' B')
    (hμ : ∀ x y, G'.μ x y = G.μ x y)
    (hD : ∀ x y a b, G'.D x y (ιA a) (ιB b) = G.D x y a b) :
    (S.extendAnswers ιA ιB).value G' = S.value G := by
  unfold value
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  -- restrict the outer answer sum to the range of `ιA`
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ιA)) ?_, Finset.sum_map]
  swap
  · intro a' _ ha'
    have h0 : ∀ b', (S.extendAnswers ιA ιB).correlation x y a' b' = 0 := fun b' =>
      S.correlation_extendAnswers_of_not_mem_left ιA ιB x y b' fun ⟨a, ha⟩ =>
        ha' (Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩)
    simp [h0]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ιB)) ?_, Finset.sum_map]
  swap
  · intro b' _ hb'
    have h0 : (S.extendAnswers ιA ιB).correlation x y (ιA a) b' = 0 :=
      S.correlation_extendAnswers_of_not_mem_right ιA ιB x y (ιA a) fun ⟨b, hb⟩ =>
        hb' (Finset.mem_map.2 ⟨b, Finset.mem_univ b, hb⟩)
    simp [h0]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hμ, hD, correlation_extendAnswers]

end extendAnswers

/-- Merge the answers along maps back to smaller alphabets: the effect of `a` is the sum of
the effects of the answers `a'` with `r a' = a`. For POVMs this needs no orthogonality: a sum
of positive operators is positive, the fibers partition the alphabet, and sums of operators
that commute with one another commute. -/
noncomputable def mergeAnswers {A' B' : Type*} [Fintype A'] [Fintype B'] [DecidableEq A]
    [DecidableEq B] (S' : CommutingOperatorStrategy X Y A' B') (rA : A' → A) (rB : B' → B) :
    CommutingOperatorStrategy X Y A B where
  H := S'.H
  ψ := S'.ψ
  ψ_norm := S'.ψ_norm
  E x a := ∑ a' ∈ Finset.univ.filter (fun a' => rA a' = a), S'.E x a'
  F y b := ∑ b' ∈ Finset.univ.filter (fun b' => rB b' = b), S'.F y b'
  E_pos x a := ContinuousLinearMap.isPositive_sum _ fun a' _ => S'.E_pos x a'
  F_pos y b := ContinuousLinearMap.isPositive_sum _ fun b' _ => S'.F_pos y b'
  E_sum x := by rw [Finset.sum_fiberwise]; exact S'.E_sum x
  F_sum y := by rw [Finset.sum_fiberwise]; exact S'.F_sum y
  commutes x y a b :=
    Commute.sum_left _ _ _ fun a' _ => Commute.sum_right _ _ _ fun b' _ => S'.commutes x y a' b'

section mergeAnswers

variable {A' B' : Type*} [Fintype A'] [Fintype B'] [DecidableEq A] [DecidableEq B]
  (S' : CommutingOperatorStrategy X Y A' B') (rA : A' → A) (rB : B' → B)

@[simp] theorem mergeAnswers_E (x : X) (a : A) :
    (S'.mergeAnswers rA rB).E x a = ∑ a' ∈ Finset.univ.filter (fun a' => rA a' = a), S'.E x a' :=
  rfl

@[simp] theorem mergeAnswers_F (y : Y) (b : B) :
    (S'.mergeAnswers rA rB).F y b = ∑ b' ∈ Finset.univ.filter (fun b' => rB b' = b), S'.F y b' :=
  rfl

/-- The Born-rule weight of a merged answer pair is the sum of the weights over the fibers. -/
theorem correlation_mergeAnswers (x : X) (y : Y) (a : A) (b : B) :
    (S'.mergeAnswers rA rB).correlation x y a b =
      ∑ a' ∈ Finset.univ.filter (fun a' => rA a' = a),
        ∑ b' ∈ Finset.univ.filter (fun b' => rB b' = b), S'.correlation x y a' b' := by
  show (⟪S'.ψ, (∑ a' ∈ Finset.univ.filter (fun a' => rA a' = a), S'.E x a')
    ((∑ b' ∈ Finset.univ.filter (fun b' => rB b' = b), S'.F y b') S'.ψ)⟫_ℂ).re = _
  simp only [_root_.sum_apply, map_sum, inner_sum, Complex.re_sum, correlation]
  exact Finset.sum_comm

/-- Merging can only raise the value, when every accepted tuple of the large game is
accepted after merging. -/
theorem value_le_mergeAnswers (G' : Game X Y A' B') (G : Game X Y A B)
    (hμ : ∀ x y, G.μ x y = G'.μ x y)
    (hD : ∀ x y a' b', G'.D x y a' b' = true → G.D x y (rA a') (rB b') = true) :
    S'.value G' ≤ (S'.mergeAnswers rA rB).value G := by
  unfold value
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  simp_rw [correlation_mergeAnswers]
  calc ∑ a', ∑ b', G'.μ x y * (if G'.D x y a' b' then 1 else 0) * S'.correlation x y a' b'
      ≤ ∑ a', ∑ b', G.μ x y * (if G.D x y (rA a') (rB b') then 1 else 0) *
          S'.correlation x y a' b' := by
        refine Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun b' _ => ?_
        rw [hμ]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (G'.μ_nonneg x y))
          (S'.correlation_nonneg x y a' b')
        cases h : G'.D x y a' b' with
        | false => by_cases h' : G.D x y (rA a') (rB b') = true <;> simp [h']
        | true => rw [hD x y a' b' h]
    _ = ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => rA a' = a), ∑ b,
          ∑ b' ∈ Finset.univ.filter (fun b' => rB b' = b),
            G.μ x y * (if G.D x y (rA a') (rB b') then 1 else 0) * S'.correlation x y a' b' := by
        rw [Finset.sum_fiberwise Finset.univ rA]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_fiberwise Finset.univ rB]
    _ = ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => rA a' = a), ∑ b,
          ∑ b' ∈ Finset.univ.filter (fun b' => rB b' = b),
            G.μ x y * (if G.D x y a b then 1 else 0) * S'.correlation x y a' b' := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' ha' =>
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' hb' => ?_
        rw [(Finset.mem_filter.1 ha').2, (Finset.mem_filter.1 hb').2]
    _ = ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) *
          ∑ a' ∈ Finset.univ.filter (fun a' => rA a' = a),
            ∑ b' ∈ Finset.univ.filter (fun b' => rB b' = b), S'.correlation x y a' b' := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum]

end mergeAnswers

end CommutingOperatorStrategy

/-! ## The commuting-operator value under transport -/

/-- Games related by equivalences of their alphabets, with matching distribution and
decision predicate, have the same commuting-operator value. -/
theorem commutingOperatorValue_eq_of_equiv {X' Y' A' B' : Type*} [Fintype X'] [Fintype Y']
    [Fintype A'] [Fintype B'] (G : Game X Y A B) (G' : Game X' Y' A' B') (eX : X' ≃ X)
    (eY : Y' ≃ Y) (eA : A' ≃ A) (eB : B' ≃ B)
    (hμ : ∀ x' y', G'.μ x' y' = G.μ (eX x') (eY y'))
    (hD : ∀ x' y' a' b', G'.D x' y' a' b' = G.D (eX x') (eY y') (eA a') (eB b')) :
    commutingOperatorValue G' = commutingOperatorValue G := by
  apply le_antisymm
  · refine Real.iSup_le (fun S' => ?_) (commutingOperatorValue_nonneg _)
    have h := (S'.relabel eX.symm eY.symm eA.symm eB.symm).value_le_commutingOperatorValue G
    rwa [S'.value_relabel G' G eX.symm eY.symm eA.symm eB.symm (fun x y => by simp [hμ])
      (fun x y a b => by simp [hD])] at h
  · refine Real.iSup_le (fun S => ?_) (commutingOperatorValue_nonneg _)
    have h := (S.relabel eX eY eA eB).value_le_commutingOperatorValue G'
    rwa [S.value_relabel G G' eX eY eA eB hμ hD] at h

/-- Accepting more answer tuples, on the same alphabets and distribution, raises the
commuting-operator value. -/
theorem commutingOperatorValue_mono (G G' : Game X Y A B) (hμ : ∀ x y, G'.μ x y = G.μ x y)
    (hD : ∀ x y a b, G.D x y a b = true → G'.D x y a b = true) :
    commutingOperatorValue G ≤ commutingOperatorValue G' :=
  Real.iSup_le (fun S => (S.value_le_of_accepts_imp G G' hμ hD).trans
    (S.value_le_commutingOperatorValue G')) (commutingOperatorValue_nonneg _)

/-- A game whose decision predicate rejects everything has commuting-operator value `0`. -/
theorem commutingOperatorValue_eq_zero_of_reject (G : Game X Y A B)
    (hD : ∀ x y a b, G.D x y a b = false) : commutingOperatorValue G = 0 := by
  refine le_antisymm (Real.iSup_le (fun S => ?_) le_rfl) (commutingOperatorValue_nonneg G)
  unfold CommutingOperatorStrategy.value
  simp [hD]

/-- Enlarging the answer alphabets by always-rejected answers does not change the
commuting-operator value. `G'` on `A' × B'` accepts `(ιA a, ιB b)` exactly when `G` accepts
`(a, b)`, and accepts nothing off the ranges of the embeddings. -/
theorem commutingOperatorValue_extendAnswers {A' B' : Type*} [Fintype A'] [Fintype B']
    [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B] (G : Game X Y A B)
    (G' : Game X Y A' B') (ιA : A ↪ A') (ιB : B ↪ B') (hμ : ∀ x y, G'.μ x y = G.μ x y)
    (hD : ∀ x y a b, G'.D x y (ιA a) (ιB b) = G.D x y a b)
    (hD' : ∀ x y a' b', G'.D x y a' b' = true → (∃ a, ιA a = a') ∧ (∃ b, ιB b = b')) :
    commutingOperatorValue G' = commutingOperatorValue G := by
  apply le_antisymm
  · refine Real.iSup_le (fun S' => ?_) (commutingOperatorValue_nonneg _)
    refine (S'.value_le_mergeAnswers (Function.invFun ιA) (Function.invFun ιB) G' G
      (fun x y => (hμ x y).symm) ?_).trans
      ((S'.mergeAnswers _ _).value_le_commutingOperatorValue G)
    intro x y a' b' h
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hD' x y a' b' h
    rw [Function.leftInverse_invFun ιA.injective, Function.leftInverse_invFun ιB.injective,
      ← hD]
    exact h
  · refine Real.iSup_le (fun S => ?_) (commutingOperatorValue_nonneg _)
    rw [← S.value_extendAnswers ιA ιB G G' hμ hD]
    exact (S.extendAnswers ιA ιB).value_le_commutingOperatorValue G'

/-! ## The doubled game -/

namespace CommutingOperatorStrategy

variable [DecidableEq A]

/-- A strategy for the doubled game, read on the original: the first player keeps the effects
at `(false, ·)`, the second those at `(true, ·)`. -/
def undouble (S : CommutingOperatorStrategy (Bool × X) (Bool × X) A A) :
    CommutingOperatorStrategy X X A A :=
  S.relabel (fun x => (false, x)) (fun y => (true, y)) (Equiv.refl A) (Equiv.refl A)

/-- A strategy for the original game, read on the doubled one: both players ignore the tag. -/
def double (S : CommutingOperatorStrategy X X A A) :
    CommutingOperatorStrategy (Bool × X) (Bool × X) A A :=
  S.relabel (fun p => p.2) (fun q => q.2) (Equiv.refl A) (Equiv.refl A)

theorem value_undouble (G : Game X X A A)
    (S : CommutingOperatorStrategy (Bool × X) (Bool × X) A A) :
    S.undouble.value G = S.value G.doubled.toGame := by
  rw [show S.value G.doubled.toGame = ∑ p, ∑ q, ∑ a, ∑ b, G.doubled.μ p q *
      (if G.doubled.D p q a b then 1 else 0) * S.correlation p q a b from rfl,
    Game.sum_doubled]
  rfl

theorem value_double (G : Game X X A A) (S : CommutingOperatorStrategy X X A A) :
    S.double.value G.doubled.toGame = S.value G := by
  rw [show S.double.value G.doubled.toGame = ∑ p, ∑ q, ∑ a, ∑ b, G.doubled.μ p q *
      (if G.doubled.D p q a b then 1 else 0) * S.correlation p.2 q.2 a b from rfl,
    Game.sum_doubled]
  rfl

end CommutingOperatorStrategy

/-- **The doubling preserves the commuting-operator value.** Each direction is one strategy
transported and one comparison with the supremum. -/
theorem commutingOperatorValue_doubled [DecidableEq A] (G : Game X X A A) :
    commutingOperatorValue G.doubled.toGame = commutingOperatorValue G := by
  apply le_antisymm
  · refine Real.iSup_le (fun S => ?_) (commutingOperatorValue_nonneg _)
    rw [← S.value_undouble G]
    exact S.undouble.value_le_commutingOperatorValue G
  · refine Real.iSup_le (fun S => ?_) (commutingOperatorValue_nonneg _)
    rw [← S.value_double G]
    exact S.double.value_le_commutingOperatorValue G.doubled.toGame

end MIPRE

end


