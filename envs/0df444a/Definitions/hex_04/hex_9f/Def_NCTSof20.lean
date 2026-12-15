-- Prove2me | Definitions.hex_04.hex_9f.Def_NCTSof20
-- name    : NCTSof20
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:24:53.563509+00:00
-- url     : https://prove2.me/theorems/049f57af-3e4a-5f07-b1e5-63eff0bdc921
-- title:
--   The game to subgroup test gap
-- statement:
--   For a tailored game with a perfect strategy of the prescribed kind, the associated subgroup test has sofic value one. If the synchronous value is at most one half, an explicit positive gap separates the sofic value from one. This distinction is the soundness step in the halting reduction.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Tailored/Sofic/MainII.lean
--   Companion modules in the same revision include MIPRE.Foundations.Halting.CompressorProgram, MIPRE.Foundations.Halting.Corollaries, MIPRE.Tailored.Sofic.Undecidable.

import Definitions.hex_eb.hex_d3.Def_NCTSof19
import Definitions.hex_13.hex_79.Def_NCTSof13
import Definitions.hex_e3.hex_6b.Def_NCTSof05
import Definitions.hex_28.hex_3a.Def_NCTSof06
import Definitions.hex_50.hex_aa.Def_NCTSof07

/- MIPRE.Foundations.Halting.CompressorProgram -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The compressor as a program, and the halting reduction from compression alone

The last piece of obligation O4: the map `(c, n) ↦ comprStr c n (λ(n))` as a polynomial-time
function of the ambient model (`comprPoly`), which `exists_compressorSpec` turns into a
`CompressorSpec`, hence into `Obligations`, hence — through `halting_reduction` — into the
halting reduction with **no hypothesis but gap-preserving compression**: `halting_reduction_of`
in `val*`, and `halting_reduces_to_gameValue_of` in the headline's `gameValue`.

The program writes `λ(n) = 2 ^ (2 · size n)` in binary by walking the bits of `n` twice with
`lenBody`, prepending a `0` per bit to the numeral `1` (`lamProg`); assembles `(c, n, λ(n))`;
hardcodes it into `haltProg` with `smnProg`; pairs the parameter with the result; and serializes
the pair with `serProg`. Every stage is linear or quadratic in its input, so the whole is
quadratic in `|c| + |n|`.
-/

namespace MIPRE

open Cost

namespace Cost.Prog

open Data

/-! ## The parameter in binary -/

/-- `encode (2 ^ e)`, as a list of `e` `nil`s in front of the numeral `1`. -/
theorem encode_two_pow_list (e : ℕ) :
    (encode (2 ^ e) : Data) = Data.list (List.replicate e .nil ++ [.cons .nil .nil]) := by
  show (encode (2 ^ e).bits : Data) = _
  rw [Nat.bits_two_pow, encode_bitStr_eq_list, List.map_append, List.map_replicate]
  rfl

/-- `lamProg` on `encode n` computes `encode (2 ^ (2 · size n))`: two walks over the bits of
`n`, each prepending a `nil` per bit to the accumulator, from the numeral `1`. -/
def lamProg : Prog :=
  .let_ (.cons (.var 0) (.const (.cons (.cons .nil .nil) .nil)))
    (.let_ (.loop lenBody)
      (.let_ (.cons (.var 2) (.var 0)) (.loop lenBody)))

theorem lamProg_wellScoped : lamProg.WellScoped 1 := by
  simp [lamProg, WellScoped, lenBody]

theorem lamProg_runs (n : ℕ) :
    ∃ t ≤ 50 * (esize n + 5) ^ 2,
      lamProg.Runs (encode n) (encode (2 ^ (2 * Nat.size n))) t := by
  set l : List Data := n.bits.map Data.ofBool with hl
  have hen : (encode n : Data) = Data.list l := by
    show (encode n.bits : Data) = _; rw [encode_bitStr_eq_list]
  have hlen : l.length = Nat.size n := by rw [hl, List.length_map, Nat.size_eq_bits_len]
  have hsz : (Data.list l).size = esize n := by rw [← hen]; rfl
  have hsn : Nat.size n ≤ esize n := size_le_esize_nat n
  have hacc : ∀ k, (Data.list (List.replicate k .nil ++ [.cons .nil .nil])).size = 2 * k + 5 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, Data.size_list_cons, ih]
      simp only [Data.size_nil]; omega
  -- the first walk
  obtain ⟨t₁, ht₁, h₁⟩ := lenLoop_runs l [.cons .nil .nil] [Data.list l] (esize n + 5 + 2 * esize n)
    (by simp only [Data.list_cons, Data.list_nil, Data.size_cons, Data.size_nil, hsz]; omega)
  -- the second walk, from the first's result
  obtain ⟨t₂, ht₂, h₂⟩ := lenLoop_runs l (List.replicate l.length .nil ++ [.cons .nil .nil])
    [Data.list (List.replicate l.length .nil ++ [.cons .nil .nil]), Data.cons (Data.list l)
      (.cons (.cons .nil .nil) .nil), Data.list l] (esize n + (2 * esize n + 5) + 2 * esize n)
    (by rw [hacc, hsz, hlen]; omega)
  -- the result is `encode (2 ^ (2 · size n))`
  have hres : Data.list (List.replicate l.length .nil ++
      (List.replicate l.length .nil ++ [.cons .nil .nil])) = encode (2 ^ (2 * Nat.size n)) := by
    rw [encode_two_pow_list, ← List.append_assoc, ← List.replicate_add, hlen, Nat.two_mul]
  rw [hres] at h₂
  have hstate : Data.cons (Data.list l) (Data.list [.cons .nil .nil]) =
      Data.cons (Data.list l) (.cons (.cons .nil .nil) .nil) := rfl
  rw [hstate] at h₁
  rw [hen]
  refine ⟨_, ?_, Eval.let_ (Eval.cons (Eval.var_of_get (env := [Data.list l]) (i := 0)
      (v := Data.list l) (by simp)) (Eval.const _ _))
    (Eval.let_ h₁
      (Eval.let_ (Eval.cons (Eval.var_of_get (i := 2) (v := Data.list l) (by simp))
          (Eval.var_of_get (i := 0)
            (v := Data.list (List.replicate l.length .nil ++ [.cons .nil .nil])) (by simp)))
        h₂))⟩
  -- the arithmetic
  rw [hlen] at ht₁ ht₂
  have h1 : (Nat.size n + 1) * (esize n + 5 + 2 * esize n + 13) ≤ (esize n + 1) * (3 * esize n + 18) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (Nat.size n + 1) * (esize n + (2 * esize n + 5) + 2 * esize n + 13) ≤
      (esize n + 1) * (5 * esize n + 18) := Nat.mul_le_mul (by omega) (by omega)
  simp only [Data.size_cons, Data.size_nil, hsz, hacc, hlen]
  nlinarith

end Cost.Prog

namespace Halting

open Cost Cost.Prog

variable (G : GapCompression) (U : UniversalMachine)

/-! ## The compressor's program -/

/-- The compressor: on `encode (c, n)`, the parameter in binary, the triple `(c, n, λ(n))`,
its hardcoding into `haltProg` (`smnProg`), the pair `(λ(n), decider)`, and its serialization. -/
def comprProg : Prog :=
  .elim 0 .nil                                            -- [cD, nD, input]
    (.let_ (callVar 1 lamProg)                            -- [lamD, cD, nD, input]
      (.let_ (.cons (.var 1) (.cons (.var 2) (.var 0)))    -- [P, lamD, cD, nD, input]
        (.let_ (.let_ (.cons (.const (encode (haltProg G U))) (.var 0)) smnProg)
                                                          -- [H, P, lamD, cD, nD, input]
          (.let_ (.cons (.var 2) (.var 0)) serProg))))    -- serProg on `cons lamD H`

theorem comprProg_wellScoped : (comprProg G U).WellScoped 1 := by
  refine ⟨Nat.zero_lt_one, trivial, callVar_wellScoped (by decide) lamProg_wellScoped, ?_⟩
  refine ⟨by simp [WellScoped], ?_⟩
  refine ⟨⟨⟨trivial, by simp [WellScoped]⟩, smnProg_wellScoped.mono (by omega) _⟩, ?_⟩
  exact ⟨by simp [WellScoped], serProg_wellScoped.mono (by omega) _⟩

/-- The description of the hardcoded decider, as `smnProg` builds it. -/
theorem smn_outDec (c : Prog) (n lam : ℕ) :
    Data.cons (.ofNat 4) (.cons (.cons (.ofNat 2) (.cons (.cons (.ofNat 6) (encode (c, n, lam)))
      (.cons .nil .nil))) (encode (haltProg G U))) = encode (outDec G U c n lam) :=
  (toData_hardcode _ _).symm

/-- **The compressor computes its output.** -/
theorem comprProg_runs (c : Prog) (n : ℕ) :
    ∃ t ≤ 20000 * (esize (c, n) + esize (haltProg G U) + 62) ^ 2,
      (comprProg G U).Runs (encode (c, n)) (encode (comprStr G U c n (lamOf n))) t := by
  obtain ⟨t₁, ht₁, h₁⟩ := lamProg_runs n
  have hlam : (encode (2 ^ (2 * Nat.size n)) : Data) = encode (lamOf n) := rfl
  rw [hlam] at h₁
  have h₂ := smnProg_runs (encode (haltProg G U)) (encode (c, n, lamOf n))
  rw [smn_outDec] at h₂
  obtain ⟨t₃, ht₃, h₃⟩ := serProg_runs (.cons (encode (lamOf n)) (encode (outDec G U c n (lamOf n))))
  have hP : (Data.cons (encode c) (.cons (encode n) (encode (lamOf n))) : Data) =
      encode (c, n, lamOf n) := rfl
  have hout : (encode (Data.cons (encode (lamOf n)) (encode (outDec G U c n (lamOf n)))).toBitsPost
      : Data) = encode (comprStr G U c n (lamOf n)) := rfl
  rw [hout] at h₃
  refine ⟨_, ?_, Eval.elim_cons (env := [encode (c, n)]) (i := 0) (a := encode c) (b := encode n)
      (by simp; rfl)
    (Eval.let_ (callVar_eval lamProg_wellScoped (i := 1) (v := encode n) (by simp) h₁)
      (Eval.let_ (Eval.cons (Eval.var_of_get (i := 1) (v := encode c) (by simp))
          (Eval.cons (Eval.var_of_get (i := 2) (v := encode n) (by simp))
            (Eval.var_of_get (i := 0) (v := encode (lamOf n)) (by simp))))
        (Eval.let_ (Eval.let_ (Eval.cons (Eval.const _ (encode (haltProg G U)))
              (Eval.var_of_get (i := 0) (v := encode (c, n, lamOf n))
                (by rw [Env.get_cons_zero]; rfl)))
            (Eval.append_of_wellScoped h₂ smnProg_wellScoped _))
          (Eval.let_ (Eval.cons (Eval.var_of_get (i := 2) (v := encode (lamOf n)) (by simp))
              (Eval.var_of_get (i := 0) (v := encode (outDec G U c n (lamOf n))) (by simp)))
            (Eval.append_of_wellScoped h₃ serProg_wellScoped _)))))⟩
  -- the arithmetic: everything is linear in `E = |c| + |n| + |haltProg|` but the serialization,
  -- which is quadratic
  obtain ⟨E, hEdef⟩ : ∃ E, E = esize c + esize n + esize (haltProg G U) := ⟨_, rfl⟩
  have hE : esize (c, n) = esize c + esize n + 1 := rfl
  have hec : (encode c : Data).size = esize c := rfl
  have hen : (encode n : Data).size = esize n := rfl
  have hel : (encode (lamOf n) : Data).size = esize (lamOf n) := rfl
  have heh : (encode (haltProg G U) : Data).size = esize (haltProg G U) := rfl
  have hl : esize (lamOf n) ≤ 8 * Nat.size n + 5 := esize_lamOf_le n
  have hsn : Nat.size n ≤ esize n := size_le_esize_nat n
  have hP' : (encode (c, n, lamOf n) : Data).size = esize c + (esize n + esize (lamOf n) + 1) + 1 := rfl
  have hO : (encode (outDec G U c n (lamOf n)) : Data).size =
      esize (haltProg G U) + esize c + esize n + esize (lamOf n) + 37 := esize_outDec G U c n (lamOf n)
  have hD : (Data.cons (encode (lamOf n)) (encode (outDec G U c n (lamOf n)))).size ≤ 18 * E + 48 := by
    rw [Data.size_cons, hel, hO]; omega
  have ht₃' : t₃ ≤ (3 * (18 * E + 48) + 2) * (16 * (18 * E + 48) + 42) +
      ((18 * E + 48) + 2) * (5 * (18 * E + 48) + 30) :=
    ht₃.trans (Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (by omega)))
  have ht₃'' : t₃ ≤ 17172 * E ^ 2 + 95148 * E + 131760 := ht₃'.trans (le_of_eq (by ring))
  have ht₁' : t₁ ≤ 50 * (E + 5) ^ 2 := ht₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have ht₁'' : t₁ ≤ 50 * E ^ 2 + 500 * E + 1250 := ht₁'.trans (le_of_eq (by ring))
  have hsq : (esize (c, n) + esize (haltProg G U) + 62) ^ 2 = (E + 63) ^ 2 := by rw [hE]; congr 1; omega
  rw [hsq]
  have hfin : 17222 * E ^ 2 + 96000 * E + 140000 ≤ 20000 * (E + 63) ^ 2 := by nlinarith
  omega

/-- **The compressor, as a polynomial-time function.** -/
noncomputable def comprPoly : PolyTimeFun (Prog × ℕ) BitStr where
  toFun p := comprStr G U p.1 p.2 (lamOf p.2)
  code := comprProg G U
  closed := comprProg_wellScoped G U
  timeBound := Polynomial.C 20000 * (Polynomial.X + Polynomial.C (esize (haltProg G U) + 62)) ^ 2
  computes := by
    rintro ⟨c, n⟩
    obtain ⟨t, ht, h⟩ := comprProg_runs G U c n
    refine ⟨t, ?_, h⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X]
    exact ht.trans (le_of_eq (by ring))

@[simp] theorem comprPoly_apply (c : Prog) (n : ℕ) :
    comprPoly G U (c, n) = comprStr G U c n (lamOf n) := rfl

/-! ## Obligation O4, discharged -/

/-- **The compressor's specification is inhabited.** -/
theorem exists_compressorSpec' : Nonempty (CompressorSpec G U) :=
  let ⟨S, _⟩ := exists_compressorSpec G U (comprPoly G U) fun _ _ => rfl
  ⟨S⟩

/-- **Obligation O4 is discharged**, in every value model in which compression is sound:
`Obligations ω G U` is inhabited. -/
theorem exists_obligations (ω : ValueModel) (hs : G.Sound ω) : Nonempty (Obligations ω G U) :=
  let ⟨S⟩ := exists_compressorSpec' G U
  ⟨S.toObligations ω hs⟩

include G U in
/-- **The halting reduction from gap-preserving compression alone**, in `val*`. -/
theorem halting_reduction_of :
    ∃ g : Nat.Partrec.Code → HaltingGameValue.GameData, Computable g ∧
      ∀ pc : Nat.Partrec.Code,
        ((pc.eval 0).Dom → quantumValue (g pc).game = 1) ∧
        (¬ (pc.eval 0).Dom → quantumValue (g pc).game ≤ 1 / 2) :=
  let ⟨O⟩ := exists_obligations G U .tensor G.sound_tensor
  halting_reduction G U O

include G U in
/-- **The halting reduction in a value model, `RE` shape**, from soundness of compression in the
model and a lower semidecider for its value. -/
theorem halting_reduction_lower_of (ω : ValueModel) (hlow : ω.LowerRE) (hs : G.Sound ω) :
    ω.HaltingReductionRE :=
  let ⟨O⟩ := exists_obligations G U ω hs
  halting_reduction_lower G U ω hlow O

include G U in
/-- **The halting reduction in a value model, `coRE` shape**, from soundness of compression in
the model and an upper semidecider for its value. At `ValueModel.commuting` this is
`thm:halting-co`, with `commutingUpperRE` as the semidecider. -/
theorem halting_reduction_upper_of (ω : ValueModel) (hup : ω.UpperRE) (hs : G.Sound ω) :
    ω.HaltingReductionCoRE :=
  let ⟨O⟩ := exists_obligations G U ω hs
  halting_reduction_upper G U ω hup O

-- The tabulation is opaque here as in `halting_reduction`, and for the same reason.
attribute [local irreducible] tab

include G U in
/-- **The headline in both values, conditionally**: from a `GapCompression`, one computable map
from machines to game descriptions whose game has *synchronous* value `1` and quantum value
`1` when the machine halts on the empty input, and both values at most `1/2` when it does not.
`halting_reduces_to_gameValue_of` (blueprint `thm:main`) and `halting_reduction_quantum_of`
(`cor:main-quantum`) are its two halves, on the same map: the strings form of the reduction
(`halting_reduction_lower_strings`), tabulated, read in each value. -/
theorem halting_reduction_both_of :
    ∃ g : Nat.Partrec.Code → HaltingGameValue.GameData, Computable g ∧
      ∀ pc : Nat.Partrec.Code,
        (HaltingGameValue.HaltsOnEmptyInput pc →
          HaltingGameValue.gameValue (g pc).toGame = 1 ∧ quantumValue (g pc).game = 1) ∧
        (¬ HaltingGameValue.HaltsOnEmptyInput pc →
          HaltingGameValue.gameValue (g pc).toGame ≤ 1 / 2 ∧ quantumValue (g pc).game ≤ 1 / 2) := by
  obtain ⟨O⟩ := exists_obligations G U .tensor G.sound_tensor
  obtain ⟨s, lvl, hs, hlvl, hcls⟩ :=
    halting_reduction_lower_strings G U .tensor ValueModel.tensor_lowerRE O
  refine ⟨fun pc => tab G U (s pc) (lvl pc), (tab_computable G U).comp (hs.pair hlvl),
    fun pc => ⟨fun hdom => ?_, fun hdom => ?_⟩⟩
  · have hx := (hcls pc).1 hdom
    refine ⟨gameValue_tab_eq_one G U _ _ hx.1 hx.2.2, ?_⟩
    rw [tab_value G U _ _ hx.1, (Vof G U _).valStar_eq_one_of_hasPerfectPCC hx.2.2]
  · have hx := (hcls pc).2 hdom
    obtain ⟨eX, eA, hμ, hD⟩ := tab_match G U _ _ hx.1
    exact ⟨Verifier.gameValue_toGame_le_of_valStar_le_doubled _ _ _ _ eX eA hμ hD hx.2.2,
      (tab_value G U _ _ hx.1).le.trans hx.2.2⟩

include G U in
/-- **The headline, conditionally** (blueprint `thm:main` from `thm:compression`): from a
`GapCompression`, a computable map from machines to game descriptions whose *synchronous* game
value is `1` when the machine halts on the empty input and at most `1/2` when it does not.
This is `HaltingGameValue.halting_reduces_to_gameValue` with the compression theorem as a
hypothesis; `MIPRE/MainTheorem.lean` supplies the compression and proves the unconditional
statement. -/
theorem halting_reduces_to_gameValue_of :
    ∃ g : Nat.Partrec.Code → HaltingGameValue.GameData, Computable g ∧
      ∀ pc : Nat.Partrec.Code,
        (HaltingGameValue.HaltsOnEmptyInput pc → HaltingGameValue.gameValue (g pc).toGame = 1) ∧
        (¬ HaltingGameValue.HaltsOnEmptyInput pc →
          HaltingGameValue.gameValue (g pc).toGame ≤ 1 / 2) :=
  let ⟨g, hg, h⟩ := halting_reduction_both_of G U
  ⟨g, hg, fun pc => ⟨fun hd => ((h pc).1 hd).1, fun hd => ((h pc).2 hd).1⟩⟩

include G U in
/-- **Halting reduces to the quantum value** (blueprint `cor:main-quantum`), on the same map
as `thm:main`: the *quantum* value of the game is `1` when the machine halts and at most
`1/2` when it does not. -/
theorem halting_reduction_quantum_of :
    ∃ g : Nat.Partrec.Code → HaltingGameValue.GameData, Computable g ∧
      ∀ pc : Nat.Partrec.Code,
        (HaltingGameValue.HaltsOnEmptyInput pc → quantumValue (g pc).game = 1) ∧
        (¬ HaltingGameValue.HaltsOnEmptyInput pc → quantumValue (g pc).game ≤ 1 / 2) :=
  let ⟨g, hg, h⟩ := halting_reduction_both_of G U
  ⟨g, hg, fun pc => ⟨fun hd => ((h pc).1 hd).2, fun hd => ((h pc).2 hd).2⟩⟩

end Halting

end MIPRE

end

/- MIPRE.Foundations.Halting.Corollaries -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The consequences of the halting reduction, conditionally on compression

Blueprint chapter 7 after `thm:main`, and `thm:halting-undecidable` of chapter 3, each proved
from a `GapCompression` (the hypothesis structure of `thm:compression`) and a universal machine:

* `halting_undecidable`, `halting_re`: Turing's theorem, from Mathlib's
  `ComputablePred.halting_problem` and `halting_problem_re` at the empty input.
* `gameValue_uncomputable_of`, `quantumValue_uncomputable_of` (`cor:value-uncomputable`): no
  computable predicate decides, under the promise that the value is `1` or at most `1/2`, which
  it is — in either value.
* `re_subset_mipstarComputable_of` and `mipstarComputable_eq_re_of` (`thm:mipstar-eq-re`):
  `RE ⊆ MIP*` by reducing membership in an r.e. language to halting on the empty input
  (`Nat.Partrec.Code.curry`) and composing with the reduction; with `MIPStarComputable.isRE`,
  `MIP* = RE`.
-/

namespace MIPRE

open Cost
open HaltingGameValue (GameData)
open Nat.Partrec (Code)

/-! ## Turing's theorem -/

/-- **The halting problem is not decidable** (blueprint `thm:halting-undecidable`): Mathlib's
`ComputablePred.halting_problem` at the empty input. -/
theorem halting_undecidable : ¬ ComputablePred fun c : Code => HaltingGameValue.HaltsOnEmptyInput c :=
  ComputablePred.halting_problem 0

/-- **The halting problem is r.e.** -/
theorem halting_re : REPred fun c : Code => HaltingGameValue.HaltsOnEmptyInput c :=
  ComputablePred.halting_problem_re 0

namespace Halting

variable (G : GapCompression) (U : UniversalMachine)

/-! ## Uncomputability of the value -/

/-- A computable predicate separating the two sides of a promise problem decides every problem
that reduces to it: the shape both halves of `cor:value-uncomputable` use. -/
theorem not_decidable_of_reduction {P : GameData → Prop}
    (h : ∃ g : Code → GameData, Computable g ∧
      ∀ pc, (HaltingGameValue.HaltsOnEmptyInput pc → P (g pc)) ∧
        (¬ HaltingGameValue.HaltsOnEmptyInput pc → ¬ P (g pc))) :
    ¬ ∃ f : GameData → Bool, Computable f ∧ ∀ d, P d ↔ f d = true := by
  rintro ⟨f, hf, hfP⟩
  obtain ⟨g, hg, hgap⟩ := h
  refine halting_undecidable (ComputablePred.computable_iff.2 ⟨fun pc => f (g pc), hf.comp hg, ?_⟩)
  funext pc
  apply propext
  constructor
  · intro hd; exact (hfP _).1 ((hgap pc).1 hd)
  · intro hb; by_contra hd; exact (hgap pc).2 hd ((hfP _).2 hb)

include G U in
/-- **Uncomputability of the synchronous value** (blueprint `cor:value-uncomputable`),
conditionally on compression: no computable `f` answers `true` on every description of
synchronous value `1` and `false` on every description of synchronous value at most `1/2`. -/
theorem gameValue_uncomputable_of :
    ¬ ∃ f : GameData → Bool, Computable f ∧
      (∀ d, HaltingGameValue.gameValue d.toGame = 1 → f d = true) ∧
      (∀ d, HaltingGameValue.gameValue d.toGame ≤ 1 / 2 → f d = false) := by
  rintro ⟨f, hf, h1, h2⟩
  obtain ⟨g, hg, hgap⟩ := halting_reduces_to_gameValue_of G U
  refine not_decidable_of_reduction (P := fun d => f d = true) ⟨g, hg, fun pc => ?_⟩ ⟨f, hf, fun _ => Iff.rfl⟩
  exact ⟨fun hd => h1 _ ((hgap pc).1 hd), fun hd => by rw [h2 _ ((hgap pc).2 hd)]; decide⟩

include G U in
/-- **Uncomputability of the quantum value** (blueprint `cor:value-uncomputable`, second
clause), conditionally on compression. -/
theorem quantumValue_uncomputable_of :
    ¬ ∃ f : GameData → Bool, Computable f ∧
      (∀ d, quantumValue d.game = 1 → f d = true) ∧
      (∀ d, quantumValue d.game ≤ 1 / 2 → f d = false) := by
  rintro ⟨f, hf, h1, h2⟩
  obtain ⟨g, hg, hgap⟩ := halting_reduction_quantum_of G U
  refine not_decidable_of_reduction (P := fun d => f d = true) ⟨g, hg, fun pc => ?_⟩ ⟨f, hf, fun _ => Iff.rfl⟩
  exact ⟨fun hd => h1 _ ((hgap pc).1 hd), fun hd => by rw [h2 _ ((hgap pc).2 hd)]; decide⟩

/-! ## `RE ⊆ MIP*`, hence `MIP* = RE` -/

/-- **Every r.e. language many-one reduces to the halting problem**: a computable map from
strings to codes, halting on the empty input exactly on the members. Mathlib's
`Nat.Partrec.Code.curry` fixes the string into the code. -/
theorem exists_code_halts_of_isRE {L : Set BitStr} (h : IsRE L) :
    ∃ r : BitStr → Code, Computable r ∧ ∀ x, HaltingGameValue.HaltsOnEmptyInput (r x) ↔ x ∈ L := by
  -- the r.e. predicate as a partial recursive function on naturals, then a code for it
  have hF : Nat.Partrec fun m : ℕ =>
      Part.bind (↑(Encodable.decode (α := BitStr) m.unpair.1)) fun x =>
        (Part.assert (x ∈ L) fun _ => Part.some ()).map Encodable.encode := by
    have hp : Partrec fun m : ℕ => Part.bind (↑(Encodable.decode (α := BitStr) m.unpair.1))
        fun x => (Part.assert (x ∈ L) fun _ => Part.some ()).map Encodable.encode :=
      (Partrec.nat_iff.2 h).comp (Primrec.fst.comp Primrec.unpair).to_comp
    exact Partrec.nat_iff.1 hp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hF
  refine ⟨fun x => Code.curry c (Encodable.encode x),
    Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.encode, fun x => ?_⟩
  show (Code.eval (Code.curry c (Encodable.encode x)) 0).Dom ↔ x ∈ L
  rw [Code.eval_curry, hc]
  simp [Part.assert]

/-- **`RE ⊆ MIPClass ω`, given a halting reduction of `RE` shape to the value**: compose the
many-one reduction of an r.e. language to the halting problem with the reduction. -/
theorem re_subset_mipclass_of_reduction (ω : ValueModel) (hred : ω.HaltingReductionRE)
    {L : Set BitStr} (h : IsRE L) : MIPClass ω L := by
  obtain ⟨r, hr, hrL⟩ := exists_code_halts_of_isRE h
  obtain ⟨g, hg, hgap⟩ := hred
  refine ⟨fun x => g (r x), hg.comp hr, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact (hgap (r x)).1 ((hrL x).2 hx)
  · exact (hgap (r x)).2 fun hd => hx ((hrL x).1 hd)

/-- **`coRE ⊆ MIPClass ω`, given a halting reduction of `coRE` shape to the value**: the
complement of a co-r.e. language reduces to halting on the empty input, and the reduction
sends halting machines to value at most `1/2` and the others to value `1`. -/
theorem core_subset_mipclass_of_reduction (ω : ValueModel) (hred : ω.HaltingReductionCoRE)
    {L : Set BitStr} (h : IsCoRE L) : MIPClass ω L := by
  obtain ⟨r, hr, hrL⟩ := exists_code_halts_of_isRE h
  obtain ⟨g, hg, hgap⟩ := hred
  refine ⟨fun x => g (r x), hg.comp hr, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact (hgap (r x)).2 fun hd => absurd hx ((hrL x).1 hd)
  · exact (hgap (r x)).1 ((hrL x).2 hx)

/-- **`MIPClass ω = RE`**, given a lower semidecider for the value and a halting reduction of
`RE` shape: the two classes coincide, as predicates on languages. -/
theorem mipclass_eq_re_of_reduction (ω : ValueModel) (hlow : ω.LowerRE)
    (hred : ω.HaltingReductionRE) : MIPClass ω = IsRE :=
  funext fun _ => propext ⟨MIPClass.isRE hlow, re_subset_mipclass_of_reduction ω hred⟩

/-- **`MIPClass ω = coRE`**, given an upper semidecider for the value and a halting reduction
of `coRE` shape. -/
theorem mipclass_eq_core_of_reduction (ω : ValueModel) (hup : ω.UpperRE)
    (hred : ω.HaltingReductionCoRE) : MIPClass ω = IsCoRE :=
  funext fun _ => propext ⟨MIPClass.isCoRE hup, core_subset_mipclass_of_reduction ω hred⟩

include G U in
/-- **`RE ⊆ MIP*`**, conditionally on compression: the `RE` inclusion at the tensor-product
model, with the halting reduction of `cor:main-quantum`. -/
theorem re_subset_mipstarComputable_of {L : Set BitStr} (h : IsRE L) :
    MIPStarComputable L :=
  re_subset_mipclass_of_reduction .tensor (halting_reduction_quantum_of G U) h

include G U in
/-- **`MIP* = RE`** (blueprint `thm:mipstar-eq-re`), conditionally on compression: the two
classes coincide, as predicates on languages. -/
theorem mipstarComputable_eq_re_of : MIPStarComputable = IsRE :=
  mipclass_eq_re_of_reduction .tensor ValueModel.tensor_lowerRE (halting_reduction_quantum_of G U)

end Halting

end MIPRE

end

/- MIPRE.Tailored.Sofic.Undecidable -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The sofic value is not approximable, from a halting reduction to tailored games

The argument of Corollary I:2144 without the measure side. Suppose a computable `f` approximates
the sofic value of every test to within `1/(k+1)`, and let `g` be a computable reduction from the
halting problem to tailored games (`TailoredGameValue.TailoredHaltingReduction`). Main
Theorem II separates the associated tests of the two kinds of games:

* a halting machine gives a game with a perfect ZPC strategy, whose test has sofic value `1`;
* a non-halting machine gives a game of value at most `1/2`, whose test has sofic value at most
  `1 − 1/(2K)`, with `K = K(Λ)` a computable function of the answer length.

Approximating to within `1/(4K + 1)` tells the two apart, which decides the halting problem.
`not_sofValueApproximable_of` takes the two clauses of Main Theorem II as hypotheses, in the form
`MainTheoremII K`.
-/

namespace MIPRE.Tailored.Sofic

open SubgroupTestValue TailoredGameValue HaltingGameValue

/-- **The two clauses of Main Theorem II** (Theorem I:2126) in the form the corollary uses, for a
gap function `K` of the answer length: perfect ZPC games have tests of sofic value `1`, and games
of synchronous value at most `1/2` have tests of sofic value at most `1 − 1/(2K(Λ))`. -/
structure MainTheoremII (K : ℕ → ℕ) : Prop where
  one_le : ∀ Λ, 1 ≤ K Λ
  complete : ∀ g : TailoredGameData, g.HasPerfectZPC → (assocTest g).valSof = 1
  sound : ∀ g : TailoredGameData, gameValue g.toGame ≤ 1 / 2 →
    (assocTest g).valSof ≤ 1 - 1 / (2 * (K g.ansLen : ℝ))

/-- The decision: approximating at `k = 4K` lands at or above `k/(k+1)` exactly for the tests of
sofic value `1`. -/
theorem le_iff_of_gap {v : ℝ} {K F : ℕ} (hK : 1 ≤ K) (happ : |v - F / ((4 * K : ℕ) + 1 : ℝ)| ≤
    1 / ((4 * K : ℕ) + 1 : ℝ)) :
    (v = 1 → 4 * K ≤ F) ∧ (v ≤ 1 - 1 / (2 * (K : ℝ)) → F < 4 * K) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set k : ℝ := ((4 * K : ℕ) : ℝ) with hk
  have hk4 : k = 4 * (K : ℝ) := by rw [hk]; push_cast; ring
  have hkpos : 0 < k + 1 := by rw [hk4]; linarith
  rw [abs_le] at happ
  obtain ⟨h1, h2⟩ := happ
  constructor
  · intro hv
    subst hv
    have : (k : ℝ) ≤ F := by
      have h3 : 1 - 1 / (k + 1) ≤ F / (k + 1) := by linarith
      rw [show 1 - 1 / (k + 1) = k / (k + 1) by field_simp; ring] at h3
      exact (div_le_div_iff_of_pos_right hkpos).1 h3
    rw [hk] at this
    exact_mod_cast this
  · intro hv
    have h3 : (F : ℝ) / (k + 1) ≤ 1 - 1 / (2 * K) + 1 / (k + 1) := by linarith
    have h4 : 1 - 1 / (2 * (K : ℝ)) + 1 / (k + 1) < k / (k + 1) := by
      have e : k / (k + 1) = 1 - 1 / (k + 1) := by field_simp; ring
      have e2 : 2 / (k + 1) = 1 / (k + 1) + 1 / (k + 1) := by ring
      have h5 : 2 / (k + 1) < 1 / (2 * (K : ℝ)) := by
        rw [div_lt_div_iff₀ hkpos (by positivity), hk4]
        nlinarith
      rw [e]
      linarith
    have : (F : ℝ) < k := (div_lt_div_iff_of_pos_right hkpos).1 (h3.trans_lt h4)
    rw [hk] at this
    exact_mod_cast this

/-- **The sofic value is not approximable** (the measure-free part of Corollary I:2144): from a
halting reduction to tailored games and Main Theorem II with a primitive recursive gap function,
no computable function approximates the sofic value of every subgroup test. -/
theorem not_sofValueApproximable_of {K : ℕ → ℕ} (hK : Primrec K) (hMT : MainTheoremII K)
    (hred : TailoredHaltingReduction) : ¬ SofValueApproximable := by
  rintro ⟨f, hf, happ⟩
  obtain ⟨g, hg, hgap⟩ := hred
  have hT : Computable fun c => assocTest (g c) := primrec_assocTest.to_comp.comp hg
  have hk : Computable fun c => 4 * K (g c).ansLen :=
    (Primrec.nat_mul.comp (Primrec.const 4) (hK.comp primrec_ansLen)).to_comp.comp hg
  have hF : Computable fun c => f (assocTest (g c)) (4 * K (g c).ansLen) := hf.comp hT hk
  have hdec : Computable fun c =>
      decide (4 * K (g c).ansLen ≤ f (assocTest (g c)) (4 * K (g c).ansLen)) :=
    (Primrec.nat_le.decide.to_comp).comp hk hF
  refine MIPRE.halting_undecidable (ComputablePred.computable_iff.2 ⟨_, hdec, ?_⟩)
  funext c
  apply propext
  have hgap' := le_iff_of_gap (hMT.one_le (g c).ansLen)
    (happ (assocTest (g c)) (4 * K (g c).ansLen))
  constructor
  · intro hc
    exact decide_eq_true (hgap'.1 (hMT.complete _ ((hgap c).1 hc)))
  · intro hb
    by_contra hc
    have := hgap'.2 (hMT.sound _ ((hgap c).2 hc))
    exact absurd (of_decide_eq_true hb) (Nat.not_le.2 this)

end MIPRE.Tailored.Sofic

end

/- MIPRE.Tailored.Sofic.MainII -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Main Theorem II, and the sofic value is not approximable from a halting reduction

Theorem I:2126 for the tailored games of `MIPRE/TailoredGameValue.lean`, assembled from its two
halves:

* completeness (`valSof_eq_one_of_hasPerfectZPC`): a perfect ZPC strategy lifts to an action of
  value `1` (`exists_value_one_of_hasPerfectZPC`), and no action has value above `1`;
* soundness (`gameValue_ge_of_valSof`): an action of value `1 − ε` is perturbed into one passing
  Checks 1–3 (`exists_checks_of_value`), whose quotient by `J` is a strategy for the game
  (`gameValue_ge_of_checks`), so the game's synchronous value is at least
  `1 − 600 (Λ+1)^4 2^{6(Λ+1)} ε`, `Λ` the answer length.

So `MainTheoremII` holds with the gap function `gapK Λ = 600 (Λ+1)^4 2^{6(Λ+1)}`, which is
primitive recursive, and `not_sofValueApproximable_of` gives `not_sofValueApproximable`: a halting
reduction to tailored games makes the sofic value not approximable.
-/

namespace MIPRE.Tailored.Sofic

open SubgroupTestValue TailoredGameValue HaltingGameValue

/-! ## Values lie in `[0, 1]` -/

theorem sum_mul_le_sum {l : List (ℕ × List Word × List (List (ℕ × Bool)))} (p : _ → ℝ)
    (hp : ∀ c, p c ≤ 1) :
    (l.map fun c => (c.1 : ℝ) * p c).sum ≤ ((l.map (·.1)).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons]
    have : (c.1 : ℝ) * p c ≤ c.1 := mul_le_of_le_one_right (Nat.cast_nonneg _) (hp c)
    linarith

/-- **No action has value above `1`.** -/
theorem value_le_one (T : SubgroupTestData) (σ : FiniteAction T.nGen) : T.value σ ≤ 1 := by
  unfold SubgroupTestData.value
  rcases Nat.eq_zero_or_pos T.totalWeight with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    have := sum_mul_le_sum (l := T.challenges) _ fun c => passProb_le_one σ c.2.1 c.2.2
    rw [SubgroupTestData.totalWeight, Nat.cast_list_sum, List.map_map]
    exact this

/-- The trivial action, on one point. -/
def trivialAction (n : ℕ) : FiniteAction n := ⟨1, Nat.one_pos, fun _ => 1⟩

instance (n : ℕ) : Nonempty (FiniteAction n) := ⟨trivialAction n⟩

theorem bddAbove_value (T : SubgroupTestData) : BddAbove (Set.range T.value) :=
  ⟨1, by rintro _ ⟨σ, rfl⟩; exact value_le_one T σ⟩

theorem valSof_le_one (T : SubgroupTestData) : T.valSof ≤ 1 :=
  ciSup_le fun σ => value_le_one T σ

/-! ## Main Theorem II -/

/-- **Completeness of Main Theorem II** (Theorem I:2126 (1)). -/
theorem valSof_eq_one_of_hasPerfectZPC (g : TailoredGameData) (h : g.HasPerfectZPC) :
    (assocTest g).valSof = 1 := by
  obtain ⟨σ, hσ⟩ := exists_value_one_of_hasPerfectZPC g h
  refine le_antisymm (valSof_le_one _) ?_
  have : (assocTest g).value σ ≤ (assocTest g).valSof :=
    le_ciSup (f := (assocTest g).value) (bddAbove_value _) σ
  rw [hσ] at this
  exact this

/-- The constant of Main Theorem II's soundness. -/
def CII : ℝ := 600

/-- **Soundness of Main Theorem II** (Theorem I:2126 (2)): a sofic value of at least `1 − ε` gives
a synchronous value of at least `1 − 600 (Λ+1)^4 2^{6(Λ+1)} ε`. -/
theorem gameValue_ge_of_valSof (g : TailoredGameData) (ε : ℝ)
    (h : 1 - ε ≤ (assocTest g).valSof) :
    1 - CII * ((g.ansLen : ℝ) + 1) ^ 4 * 2 ^ (6 * (g.ansLen + 1)) * ε ≤ gameValue g.toGame := by
  set A : ℝ := CII * ((g.ansLen : ℝ) + 1) ^ 4 * 2 ^ (6 * (g.ansLen + 1)) with hA
  have hA0 : 0 ≤ A := by rw [hA, CII]; positivity
  -- for every slack `δ > 0`
  have key : ∀ δ > 0, 1 - A * (ε + δ) ≤ gameValue g.toGame := by
    intro δ hδ
    obtain ⟨σ, hσ⟩ := exists_lt_of_lt_ciSup (f := (assocTest g).value)
      (show (assocTest g).valSof - δ < ⨆ σ, (assocTest g).value σ by
        change (assocTest g).valSof - δ < (assocTest g).valSof; linarith)
    obtain ⟨σ', hc, hv⟩ := exists_checks_of_value g σ (ε + δ) (by linarith)
    have hg := gameValue_ge_of_checks g σ' hc
    have e : Cq * 2 ^ (2 * (g.ansLen + 1)) * (Cp * ((g.ansLen : ℝ) + 1) ^ 4 *
        2 ^ (4 * (g.ansLen + 1))) = A := by
      rw [hA, Cq, Cp, CII, show 6 * (g.ansLen + 1) = 2 * (g.ansLen + 1) + 4 * (g.ansLen + 1) by
        ring, pow_add]
      ring
    have hK : 0 ≤ Cq * (2 : ℝ) ^ (2 * (g.ansLen + 1)) := by rw [Cq]; positivity
    have : 1 - (assocTest g).value σ' ≤ Cp * ((g.ansLen : ℝ) + 1) ^ 4 *
        2 ^ (4 * (g.ansLen + 1)) * (ε + δ) := by linarith
    calc 1 - A * (ε + δ) = 1 - Cq * 2 ^ (2 * (g.ansLen + 1)) * (Cp * ((g.ansLen : ℝ) + 1) ^ 4 *
          2 ^ (4 * (g.ansLen + 1)) * (ε + δ)) := by rw [← e]; ring
      _ ≤ 1 - Cq * 2 ^ (2 * (g.ansLen + 1)) * (1 - (assocTest g).value σ') := by
          have := mul_le_mul_of_nonneg_left this hK
          linarith
      _ ≤ gameValue g.toGame := hg
  -- let `δ → 0`
  by_contra hlt
  push Not at hlt
  set d := 1 - A * ε - gameValue g.toGame with hd
  have hdpos : 0 < d := by linarith
  have := key (d / (2 * (A + 1))) (by positivity)
  have h2 : A * (d / (2 * (A + 1))) < d := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-! ## The gap function -/

/-- The gap function of Main Theorem II: `600 (Λ+1)^4 2^{6(Λ+1)}`. -/
def gapK (Λ : ℕ) : ℕ := 600 * (Λ + 1) ^ 4 * 2 ^ (6 * (Λ + 1))

theorem primrec_gapK : Primrec gapK :=
  (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 600)
    (Cost.primrec_nat_pow.comp Primrec.succ (Primrec.const 4)))
    (Cost.primrec_nat_pow.comp (Primrec.const 2)
      (Primrec.nat_mul.comp (Primrec.const 6) Primrec.succ))).of_eq fun _ => rfl

/-- **Main Theorem II** (Theorem I:2126), in the form the corollary uses. -/
theorem mainTheoremII : MainTheoremII gapK where
  one_le Λ := by
    have : 0 < gapK Λ := by unfold gapK; positivity
    omega
  complete := valSof_eq_one_of_hasPerfectZPC
  sound g hg := by
    by_contra hlt
    push Not at hlt
    have hK : (gapK g.ansLen : ℝ) = CII * ((g.ansLen : ℝ) + 1) ^ 4 * 2 ^ (6 * (g.ansLen + 1)) := by
      unfold gapK CII; push_cast; ring
    have hKpos : (0 : ℝ) < gapK g.ansLen := by
      have : 0 < gapK g.ansLen := by unfold gapK; positivity
      exact_mod_cast this
    set ε := 1 - (assocTest g).valSof with hε
    have hε' : ε < 1 / (2 * (gapK g.ansLen : ℝ)) := by linarith
    have h1 := gameValue_ge_of_valSof g ε (by linarith)
    rw [← hK] at h1
    have h2 : (gapK g.ansLen : ℝ) * ε < 1 / 2 := by
      have := mul_lt_mul_of_pos_left hε' hKpos
      rwa [show (gapK g.ansLen : ℝ) * (1 / (2 * gapK g.ansLen)) = 1 / 2 by field_simp] at this
    linarith

/-- **The sofic value is not approximable, from a halting reduction to tailored games**
(Corollary I:2144, measure-free). -/
theorem not_sofValueApproximable (hred : TailoredHaltingReduction) : ¬ SofValueApproximable :=
  not_sofValueApproximable_of primrec_gapK mainTheoremII hred

end MIPRE.Tailored.Sofic

end


