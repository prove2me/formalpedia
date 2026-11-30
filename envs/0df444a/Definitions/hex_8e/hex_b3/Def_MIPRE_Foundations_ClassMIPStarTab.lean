-- Prove2me | Definitions.hex_8e.hex_b3.Def_MIPRE_Foundations_ClassMIPStarTab
-- name    : MIPRE_Foundations_ClassMIPStarTab
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-15T18:44:12.781993+00:00
-- url     : https://prove2.me/theorems/8eb39621-1d3d-4572-878d-424e922d62c7
-- title:
--   Tabulating the game of a polynomial-time verifier: indices, budgeted runs and the table of $G_z$
-- statement:
--   Let `V : PolyVerifier` (sampler and decider programs, polynomial `bound`), `V.B z = V.bound.eval z.length`, `Answers T = {a : BitStr // a.length ≤ T}`, `bitStrsLE T` the strings of length at most $T$ with `answerEquiv T` its indexing of `Answers T`, `runForD pd x k` the budgeted machine run, `weightList` from the tabulation bundle, `GameData = (nX, nA, w, acc)` a game description.
--
--   Indices (`MIPRE.PolyVerifier`). `N T := (bitStrsLE T).length`; `qIdx T tg x := (bitStrsLE T).idxOf x + N T * (if tg then 1 else 0)`, the index of the tagged question `(tg, x)`; `qEquiv T : Fin (2 * N T) ≃ Bool × Answers T` and `aEquiv T : Fin (N T) ≃ Answers T`.
--
--   Budgeted runs. `sampleC sd T z r : BitStr × BitStr` reads the pair off `runForD sd (encode (z, r)) T` (`([], [])` if the run does not finish with a pair of strings). `accC pd P z x y a b : Bool := decide (runForD pd (encode (z, x, y, a, b)) (P.eval (|z| + |x| + |y| + |a| + |b|)) = some (encode true))`. `accListLE T fA fB acc?` lists `(fA x, fB y, idxOf a, idxOf b)` over the four-fold product of `bitStrsLE T` where `acc? x y a b = true`; `tuplesLE T` is that product, flat.
--
--   The table. `tabOf sd pd P z : GameData` has `nX = 2 * N (P.eval |z|) - 1`, `nA = N (P.eval |z|) - 1`, `w = weightList (P.eval |z|) fA fB` where `fA r`, `fB r` are the `qIdx` of the components of `sampleC sd (P.eval (|z| + P.eval |z|)) z r` tagged `false`, `true`, and `acc = accListLE (P.eval |z|) (qIdx _ false) (qIdx _ true) (accC pd P z)`. `V.tab z := tabOf (encode V.sampler) (encode V.decider) V.bound z`; `V.eX z : Fin ((V.tab z).nX + 1) ≃ Bool × Answers (V.B z)` and `V.eA z : Fin ((V.tab z).nA + 1) ≃ Answers (V.B z)` are the relabelings, built on
--
--   $$(V.\mathrm{tab}\ z).n_X + 1 = 2\, N(B\, z), \qquad (V.\mathrm{tab}\ z).n_A + 1 = N(B\, z)$$
--
--   (`tab_nX`, `tab_nA`); the third lemma is `length_answerList_eq`. This is the tabulation behind blueprint `lem:mipstar-poly-sub`, the inclusion of the paper's class in the computable one, hence in RE.
--
--   **Formalization Note**. The questions are doubled: a `GameData` is read as a synchronous game while $G_z$ is a general bipartite game; tagging Alice's questions `false` and Bob's `true` puts no weight on the diagonal and keeps the value. The sampler's budget `P.eval (|z| + P.eval |z|)` is the bound `Efficient.sampler_runs` gives at seed length `B z`; one unit of weight per seed. The table's correctness and the inclusion theorem are in the module, not in this bundle.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/ClassMIPStarTab.lean; blueprint lem:mipstar-poly-sub

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/ClassMIPStarTab.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_07.hex_8f.Def_MIPRE_Foundations_Cost_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_3c.hex_5c.Def_MIPRE_Foundations_Cost_Encoding
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_bd.hex_92.Def_MIPRE_Foundations_ValueApprox_RawInt
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_11.hex_6e.Def_MIPRE_Foundations_ValueApprox
import Definitions.hex_f3.hex_eb.Def_MIPRE_Foundations_ValueApprox_Cayley
import Definitions.hex_8e.hex_81.Def_MIPRE_Foundations_ValueApprox_Projective
import Definitions.hex_42.hex_a2.Def_MIPRE_Foundations_ValueApprox_Gaussian
import Definitions.hex_db.hex_b0.Def_MIPRE_Foundations_ValueApprox_Norms
import Definitions.hex_a5.hex_27.Def_MIPRE_Foundations_ValueApprox_Dense
import Definitions.hex_2c.hex_96.Def_MIPRE_Foundations_ValueApprox_Strategy
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_e1.hex_3c.Def_MIPRE_HaltingGameValue
import Definitions.hex_a8.hex_f0.Def_MIPRE_Foundations_GameDescription
import Definitions.hex_6e.hex_c5.Def_MIPRE_Foundations_ValueApprox_RawStrategy
import Definitions.hex_52.hex_ca.Def_MIPRE_Foundations_ValueApprox_RawSemantics
import Definitions.hex_d9.hex_4b.Def_MIPRE_Foundations_ValueApprox_RawComplete
import Definitions.hex_6e.hex_e8.Def_MIPRE_Foundations_ValueApprox_RawPrimrec
import Definitions.hex_92.hex_c4.Def_MIPRE_Foundations_ValueApprox_RE
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_de.hex_62.Def_MIPRE_Foundations_Cost_Toolkit
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_4c.hex_18.Def_MIPRE_Foundations_Cost_Machine
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_c8.hex_6e.Def_MIPRE_Foundations_Cost_Loops
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_b8.hex_3f.Def_MIPRE_Foundations_Cost_Codable
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_92.hex_62.Def_MIPRE_Foundations_Cost_MachineData
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_e3.hex_d4.Def_MIPRE_Foundations_Cost_Interpreter
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_34.hex_54.Def_MIPRE_Foundations_Cost_MachineBound
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_b6.hex_7e.Def_MIPRE_Foundations_Cost_Universal
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_a9.hex_d0.Def_MIPRE_Foundations_Cost_Kleene
import Definitions.hex_03.hex_d1.Def_MIPRE_Foundations_Cost_Kleene_B
import Definitions.hex_12.hex_52.Def_MIPRE_Foundations_Cost_FromPartrec
import Definitions.hex_4a.hex_af.Def_MIPRE_Foundations_Cost_FromPartrec_B
import Definitions.hex_e9.hex_c9.Def_MIPRE_Foundations_Cost_Partrec
import Definitions.hex_46.hex_3e.Def_MIPRE_Foundations_Cost_Partrec_B
import Definitions.hex_f6.hex_12.Def_MIPRE_Foundations_Cost_Semidecide
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_2d.hex_c8.Def_MIPRE_Foundations_VerifierValue
import Definitions.hex_74.hex_ed.Def_MIPRE_Foundations_Halting_Freeze
import Definitions.hex_ac.hex_3b.Def_MIPRE_Foundations_Halting_Classes
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_87.hex_02.Def_MIPRE_Foundations_Cost_Numeric
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_7c.hex_54.Def_MIPRE_Foundations_Halting_Lists
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_a1.hex_f9.Def_MIPRE_Foundations_Halting_Arith
import Definitions.hex_72.hex_40.Def_MIPRE_Foundations_Halting_Wrapper
import Definitions.hex_99.hex_d6.Def_MIPRE_Foundations_Halting_Enumerate
import Definitions.hex_cd.hex_25.Def_MIPRE_Foundations_ClassMIPStar
import Definitions.hex_84.hex_6c.Def_MIPRE_Foundations_Cost_BoundedEval
import Definitions.hex_d2.hex_ed.Def_MIPRE_Foundations_Halting_Tabulate

/-!
# The paper's class is contained in the computable one: tabulation

Blueprint `lem:mipstar-poly-sub`: `MIPStar L → MIPStarComputable L`, hence `MIPStar L → IsRE L`
through `MIPStarComputable.isRE`. A polynomial-time verifier is in particular a computable map from
strings to explicit games: on the input `z`, run the sampler on every seed of length `B z` and
the decider on every tuple of strings of length at most `B z`, each under the budget the
efficiency clause supplies, and write the result down as a `GameData`.

Two things about the table, both inherited from `Halting/Tabulate.lean`:

* **The questions are doubled.** A `GameData` is read as a synchronous game, where unequal
  answers to equal questions lose by fiat, and `G_z` is a general bipartite game; tagging
  Alice's questions with `false` and Bob's with `true` puts no weight on the diagonal and
  `quantumValue_doubled` says the value is unchanged (`Foundations/GameDouble.lean`).
* **Budgeted runs decide everything.** `Machine.runForD` under the bound of
  `PolyVerifier.Efficient` returns the sampler's pair and the decider's verdict
  (`Machine.runForD_eq_some_iff`), so the table is primitive recursive in `z` and, on an
  efficient verifier, correct (`quantumValue_tab`).

The indexing: questions and answers are both indexed among the strings of length at most `B z`
(`Data.bitStrsLE`), a tagged question `(tg, x)` at `idxOf x + N · tg` with `N` the number of
such strings (`qIdx`, `qEquiv`), an answer at `idxOf a` (`aEquiv`).
-/

namespace MIPRE

open MIPRE.Cost Verifier
open HaltingGameValue (GameData)

namespace PolyVerifier

/-! ## Indexing the tagged strings of length at most `T` -/

/-- The number of strings of length at most `T`. -/
abbrev N (T : ℕ) : ℕ := (Data.bitStrsLE T).length

theorem length_answerList_eq (T : ℕ) : (answerList T).length = N T := List.length_map ..

/-- The index of the tagged question `(tg, x)`. -/
def qIdx (T : ℕ) (tg : Bool) (x : BitStr) : ℕ :=
  (Data.bitStrsLE T).idxOf x + N T * (if tg then 1 else 0)

/-- The tagged question alphabet, indexed. -/
noncomputable def qEquiv (T : ℕ) : Fin (2 * N T) ≃ Bool × Answers T :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr finTwoEquiv ((finCongr (length_answerList_eq T).symm).trans (answerEquiv T)))

/-- The answer alphabet, indexed among the strings of length at most `T`. -/
noncomputable def aEquiv (T : ℕ) : Fin (N T) ≃ Answers T :=
  (finCongr (length_answerList_eq T).symm).trans (answerEquiv T)

/-! ## The table -/

/-- The sampler's pair on `(z, r)` under the budget `T`, read off a budgeted run; `([], [])`
if the run does not finish or its result is not a pair of strings. -/
def sampleC (sd : Data) (T : ℕ) (z r : BitStr) : BitStr × BitStr :=
  ((Machine.runForD sd (encode (z, r)) T).bind fun d =>
    (SizedEncoding.decode d.left : Option BitStr).bind fun x =>
      (SizedEncoding.decode d.right : Option BitStr).map fun y => (x, y)).getD ([], [])

/-- The decider's verdict on `(z, x, y, a, b)` under the budget `P(|z| + |x| + |y| + |a| + |b|)`. -/
def accC (pd : Data) (P : Polynomial ℕ) (z x y a b : BitStr) : Bool :=
  decide (Machine.runForD pd (encode (z, x, y, a, b))
    (P.eval (z.length + x.length + y.length + a.length + b.length)) = some (encode true))

/-- The acceptance table over four copies of the strings of length at most `T`. -/
def accListLE (T : ℕ) (fA fB : BitStr → ℕ)
    (acc? : BitStr → BitStr → BitStr → BitStr → Bool) : List (ℕ × ℕ × ℕ × ℕ) :=
  (Data.bitStrsLE T).flatMap fun x =>
    (Data.bitStrsLE T).flatMap fun y =>
      (Data.bitStrsLE T).flatMap fun a =>
        (Data.bitStrsLE T).filterMap fun b =>
          if acc? x y a b then
            some (fA x, fB y, (Data.bitStrsLE T).idxOf a, (Data.bitStrsLE T).idxOf b)
          else none

/-- The four-fold product of the enumeration, as one flat list. -/
def tuplesLE (T : ℕ) : List (BitStr × BitStr × BitStr × BitStr) :=
  (Data.bitStrsLE T).flatMap fun x =>
    (Data.bitStrsLE T).flatMap fun y =>
      (Data.bitStrsLE T).flatMap fun a =>
        (Data.bitStrsLE T).map fun b => (x, y, a, b)

/-- **The table of `G_z`**, from the two programs and the polynomial: doubled questions indexed
by `qIdx`, one unit of weight per seed, and the acceptance table by budgeted runs. -/
def tabOf (sd pd : Data) (P : Polynomial ℕ) (z : BitStr) : GameData where
  nX := 2 * N (P.eval z.length) - 1
  nA := N (P.eval z.length) - 1
  w := weightList (P.eval z.length)
        (fun r => qIdx (P.eval z.length) false
          (sampleC sd (P.eval (z.length + P.eval z.length)) z r).1)
        (fun r => qIdx (P.eval z.length) true
          (sampleC sd (P.eval (z.length + P.eval z.length)) z r).2)
  acc := accListLE (P.eval z.length) (qIdx (P.eval z.length) false) (qIdx (P.eval z.length) true)
        (accC pd P z)

/-! ## The table is primitive recursive in the input -/

/-! ## The table of a verifier, and its correctness on an efficient input -/

variable (V : PolyVerifier)

/-- The table of `G_z`. -/
def tab (z : BitStr) : GameData := tabOf (encode V.sampler) (encode V.decider) V.bound z

theorem tab_nX (z : BitStr) : (V.tab z).nX + 1 = 2 * N (V.B z) := by
  show 2 * N (V.B z) - 1 + 1 = _
  have := Data.length_bitStrsLE_pos (V.B z)
  unfold N at this ⊢
  omega

theorem tab_nA (z : BitStr) : (V.tab z).nA + 1 = N (V.B z) := by
  show N (V.B z) - 1 + 1 = _
  have := Data.length_bitStrsLE_pos (V.B z)
  unfold N at this ⊢
  omega

/-- The question relabeling. -/
noncomputable def eX (z : BitStr) : Fin ((V.tab z).nX + 1) ≃ Bool × Answers (V.B z) :=
  (finCongr (V.tab_nX z)).trans (qEquiv (V.B z))

/-- The answer relabeling. -/
noncomputable def eA (z : BitStr) : Fin ((V.tab z).nA + 1) ≃ Answers (V.B z) :=
  (finCongr (V.tab_nA z)).trans (aEquiv (V.B z))

end PolyVerifier

end MIPRE


