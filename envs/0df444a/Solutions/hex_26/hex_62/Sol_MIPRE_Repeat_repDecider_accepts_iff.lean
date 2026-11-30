-- Prove2me | solution 1 for MIPRE.Repeat.repDecider_accepts_iff
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-16T15:50:34.55364+00:00
-- url     : https://prove2.me/submissions/4c2201ff-959d-4dc0-ba57-f36208d88312

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Repeat/RepDecider.lean (solution of MIPRE.Repeat.repDecider_accepts_iff);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_2d.hex_c8.Def_MIPRE_Foundations_VerifierValue
import Definitions.hex_33.hex_a5.Def_MIPRE_Foundations_Pipeline_Budget
import Definitions.hex_05.hex_f3.Def_MIPRE_Foundations_Pipeline_Repetition
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_7c.hex_54.Def_MIPRE_Foundations_Halting_Lists
import Definitions.hex_8f.hex_7f.Def_MIPRE_Foundations_Halting_Lists_B
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_a1.hex_f9.Def_MIPRE_Foundations_Halting_Arith
import Definitions.hex_4f.hex_d9.Def_MIPRE_Foundations_Repeat_Prims
import Definitions.hex_27.hex_87.Def_MIPRE_Foundations_Repeat_MapLoop
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_06.hex_2c.Def_MIPRE_Foundations_Repeat_Sampler
import Definitions.hex_e0.hex_49.Def_MIPRE_Foundations_CL_Repeat
import Definitions.hex_7f.hex_2c.Def_MIPRE_Foundations_Repeat_Bits
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_62.hex_97.Def_MIPRE_Foundations_Repeat_RepSampler
import Definitions.hex_03.hex_d1.Def_MIPRE_Foundations_Cost_Kleene_B
import Definitions.hex_50.hex_f1.Def_MIPRE_Foundations_Repeat_DecLoop
import Definitions.hex_80.hex_33.Def_MIPRE_Foundations_Halting_Serial
import Definitions.hex_4b.hex_49.Def_MIPRE_Foundations_Repeat_DecMain
import Definitions.hex_a4.hex_30.Def_MIPRE_Foundations_Repeat_RepDecider
import Theorems.hex_7e.hex_7d.Thm_MIPRE_CL_chunk_map
import Theorems.hex_0a.hex_bd.Thm_MIPRE_Cost_Data_toList_encode_bitStr
import Theorems.hex_49.hex_db.Thm_MIPRE_Cost_Eval_deterministic
import Theorems.hex_c2.hex_b9.Thm_MIPRE_Cost_Prog_coordLoop_inv
import Theorems.hex_53.hex_16.Thm_MIPRE_Cost_Prog_coordLoop_of_acc
import Theorems.hex_fc.hex_a0.Thm_MIPRE_Cost_Prog_decMain_inv
import Theorems.hex_e8.hex_22.Thm_MIPRE_Cost_Prog_prepProg_runs
import Theorems.hex_91.hex_ee.Thm_MIPRE_Cost_Prog_repDecCore_inv
import Theorems.hex_65.hex_4b.Thm_MIPRE_Cost_Prog_repDecCore_runs
import Theorems.hex_fd.hex_df.Thm_MIPRE_Cost_Prog_repDecCore_wellScoped
import Theorems.hex_73.hex_93.Thm_MIPRE_Cost_hardcode_time
import Theorems.hex_47.hex_be.Thm_MIPRE_Cost_hardcode_time_rev
import Theorems.hex_ab.hex_3f.Thm_MIPRE_Repeat_DecAcc_iff

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.Cost.Prog
section
open Data
theorem bitWalkBody_wellScoped : bitWalkBody.WellScoped 1 := by
  simp [bitWalkBody, WellScoped]
end
end MIPRE.Cost.Prog

namespace MIPRE.Cost.Prog
section
open Data
theorem bitWalkProg_wellScoped : bitWalkProg.WellScoped 1 :=
  ⟨Nat.zero_lt_one, bitWalkBody_wellScoped⟩
end
end MIPRE.Cost.Prog

namespace MIPRE.Cost.Prog
section
open Data
theorem pairTakeProg_wellScoped : pairTakeProg.WellScoped 1 := by
  simp [pairTakeProg, WellScoped, takeBody, callVar, revProg, revOntoProg, revOntoBody]
end
end MIPRE.Cost.Prog

namespace MIPRE.Cost.Prog
section
open Data
theorem finalProg_wellScoped : finalProg.WellScoped 1 := by simp [finalProg, WellScoped]
end
end MIPRE.Cost.Prog

namespace MIPRE.Cost.Prog
section
open Data
theorem preProg_wellScoped : preProg.WellScoped 1 := by
  simp only [preProg, WellScoped, callVar]
  refine ⟨by omega, trivial, by omega, trivial, by omega, trivial, by omega, trivial, by omega,
    trivial, by omega, trivial, by omega, trivial, by omega, trivial, by omega, trivial, by omega,
    trivial, ⟨by omega, by omega, by omega⟩, ⟨by omega, pairTakeProg_wellScoped.mono (by omega) _⟩,
    ⟨by omega, by omega⟩, ⟨by omega, bitWalkProg_wellScoped.mono (by omega) _⟩, by omega, trivial,
    by omega, ⟨⟨by omega, by omega⟩, ⟨by omega, bitWalkProg_wellScoped.mono (by omega) _⟩, by omega,
      trivial, by omega, ⟨by omega, trivial, by omega, trivial, by omega, trivial,
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩, trivial⟩, trivial⟩
end
end MIPRE.Cost.Prog

namespace MIPRE.Cost.Prog
section
open Data
theorem stepProg_wellScoped {univ : Prog} (hU : univ.WellScoped 1) :
    (stepProg univ).WellScoped 1 := by
  simp only [stepProg, WellScoped, callVar]
  exact ⟨⟨by omega, preProg_wellScoped.mono (by omega) _⟩, by omega, ⟨trivial, trivial⟩,
    ⟨by omega, hU.mono (by omega) _⟩, by omega, ⟨trivial, trivial⟩, by omega, ⟨by omega,
      ⟨⟨trivial, trivial⟩, by omega⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial⟩⟩
end
end MIPRE.Cost.Prog

namespace MIPRE.Cost.Prog
section
open Data
theorem coordBody_wellScoped {univ : Prog} (hU : univ.WellScoped 1) :
    (coordBody univ).WellScoped 1 := by
  simp only [coordBody, WellScoped, callVar]
  exact ⟨by omega, trivial, by omega, ⟨by omega, finalProg_wellScoped.mono (by omega) _⟩,
    ⟨by omega, by omega⟩, by omega, (stepProg_wellScoped hU).mono (by omega) _⟩
end
end MIPRE.Cost.Prog

namespace MIPRE.Cost.Prog
section
open Data
theorem prepState_eq (dP : Data) (lam tau beta n s : ℕ) (x y a b : BitStr) :
    prepState dP lam tau beta n s x y a b =
      decState (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)))) (x.map ofBool) (y.map ofBool)
        (toList (parse a)) (toList (parse b))
        (decCtx dP (encode n) s (2 ^ (beta * (Nat.size lam + Nat.size n)))) := by
  simp [prepState, decState, encode_bitStr_eq_list, list_toList]
end
end MIPRE.Cost.Prog

namespace MIPRE.Cost.Prog
section
open Data
theorem coordLoop_wellScoped {univ : Prog} (hU : univ.WellScoped 1) :
    (Prog.loop (coordBody univ)).WellScoped 1 := ⟨Nat.zero_lt_one, coordBody_wellScoped hU⟩
end
end MIPRE.Cost.Prog

namespace MIPRE.Cost.Prog
section
open Data
theorem decMain_runs_state {univ : Prog} (hU : univ.WellScoped 1) (inp st₀ st₁ : Data) {t₀ t₁ : ℕ}
    (hp : Eval [inp] (prepProg univ) (.cons st₀ st₁) t₀) {r : Data}
    (hl : Eval [Data.cons st₀ st₁] (.loop (coordBody univ)) r t₁) :
    Eval [inp] (decMain univ) r (t₀ + t₁ + (Data.cons st₀ st₁).size + 4) :=
  (Eval.let_ hp (Eval.elim_cons (i := 0) (a := st₀) (b := st₁) (by simp)
    (callVar_eval (coordLoop_wellScoped hU) (i := 2) (v := .cons st₀ st₁) (by simp) hl))).cast_cost
    (by omega)
end
end MIPRE.Cost.Prog

namespace MIPRE.Repeat
section
open Cost Cost.Data Cost.Prog CL
/-- The run of the repeated decider on a well-formed input, from a run of `decMain`. -/
theorem repDeciderProg_runs (sp dp : Prog) (lam tau beta n : ℕ) (x y a b : BitStr) {r : Data} {t : ℕ}
    (h : Eval [decInput (encode sp) (encode dp) (encode lam) (encode tau) (encode beta) (encode n)
      (encode x) (encode y) (encode a) (encode b)] (decMain selfUniversal.univ) r t) :
    ∃ t', (repDeciderProg sp dp lam tau beta).Runs (encode (n, x, y, a, b)) r t' :=
  ⟨_, hardcode_time (repDecCore_wellScoped selfUniversal.closed)
    (repDecCore_runs selfUniversal.closed _ _ _ _ _ _ _ _ _ _ h)⟩
end
end MIPRE.Repeat

namespace MIPRE.Repeat
section
open Cost Cost.Data Cost.Prog CL
/-- Conversely, a run of the repeated decider on a well-formed input is a run of `decMain`. -/
theorem repDeciderProg_inv (sp dp : Prog) (lam tau beta n : ℕ) (x y a b : BitStr) {r : Data} {t : ℕ}
    (h : (repDeciderProg sp dp lam tau beta).Runs (encode (n, x, y, a, b)) r t) :
    ∃ t', Eval [decInput (encode sp) (encode dp) (encode lam) (encode tau) (encode beta) (encode n)
      (encode x) (encode y) (encode a) (encode b)] (decMain selfUniversal.univ) r t' := by
  obtain ⟨t₁, -, h₁⟩ := hardcode_time_rev (repDecCore_wellScoped selfUniversal.closed) h
  exact repDecCore_inv selfUniversal.closed _ _ _ _ _ _ _ _ _ _ h₁
end
end MIPRE.Repeat

namespace MIPRE.Repeat
section
open Cost Cost.Data Cost.Prog CL
variable {ℓ : ℕ} (S : CL.Sampler ℓ) (D : Decider)
/-- The universal machine accepts a coordinate query iff the input decider does. -/
theorem univ_accepts_iff (n : ℕ) (xi yi ai bi : BitStr) :
    (∃ t, Eval [decQuery (encode D.prog) (encode n) (encode xi) (encode yi) (encode ai) (encode bi)]
      selfUniversal.univ (.cons .nil .nil) t) ↔ D.Accepts n xi yi ai bi := by
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨t', h'⟩ := selfUniversal.halts_of _ _ _ _ h
    exact ⟨t', h'⟩
  · rintro ⟨t, h⟩
    obtain ⟨t', -, h'⟩ := selfUniversal.time_le _ _ _ _ h
    exact ⟨t', h'⟩
end
end MIPRE.Repeat

namespace MIPRE.Repeat
section
open Cost Cost.Data Cost.Prog CL
variable {ℓ : ℕ} (S : CL.Sampler ℓ) (D : Decider)
theorem bitsOf_toList_encode (x : BitStr) : bitsOf (toList (encode x)) = x := by
  rw [toList_encode_bitStr, bitsOf_map_ofBool]
end
end MIPRE.Repeat

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.Repeat
open Cost Cost.Data Cost.Prog CL
variable {ℓ : ℕ} (S : CL.Sampler ℓ) (D : Decider)
theorem _root_.solution (lam tau beta n : ℕ) (x y a b : BitStr) :
    (repDecider S.prog D.prog lam tau beta).Accepts n x y a b ↔ RepAcc S D lam tau beta n x y a b := by
  obtain ⟨td, hdim⟩ := dim_call S n
  obtain ⟨tp, -, hp⟩ := prepProg_runs selfUniversal.closed (encode S.prog) (encode D.prog) lam tau beta
    n (S.dim n) (encode x) (encode y) (encode a) (encode b) hdim
  simp only [bitsOf_toList_encode] at hp
  -- the loop's predicate, in tuple form
  have hloop : DecAcc selfUniversal.univ (encode D.prog) (encode n) (S.dim n)
      (Repetition.parseBound lam beta n) (Repetition.reps lam tau n) (x.map ofBool) (y.map ofBool)
      (toList (parse a)) (toList (parse b)) ↔
      ∃ aa bb : Fin (Repetition.reps lam tau n) → BitStr,
        parse a = list (List.ofFn fun i => encode (aa i)) ∧ parse b = list (List.ofFn fun i => encode (bb i)) ∧
        ∀ i, (aa i).length ≤ Repetition.parseBound lam beta n ∧
          (bb i).length ≤ Repetition.parseBound lam beta n ∧
          D.Accepts n (chunk (S.dim n) i x) (chunk (S.dim n) i y) (aa i) (bb i) := by
    rw [DecAcc_iff]
    constructor
    · rintro ⟨aa, bb, hA, hB, hall⟩
      refine ⟨aa, bb, ?_, ?_, fun i => ?_⟩
      · rw [← list_toList (parse a), hA]
      · rw [← list_toList (parse b), hB]
      · obtain ⟨h1, h2, h3⟩ := hall i
        refine ⟨h1, h2, ?_⟩
        rw [← univ_accepts_iff]
        simpa [chunk_map, encode_bitStr_eq_list] using h3
    · rintro ⟨aa, bb, hA, hB, hall⟩
      refine ⟨aa, bb, ?_, ?_, fun i => ?_⟩
      · rw [hA, toList_list]
      · rw [hB, toList_list]
      · obtain ⟨h1, h2, h3⟩ := hall i
        refine ⟨h1, h2, ?_⟩
        rw [← univ_accepts_iff] at h3
        simpa [chunk_map, encode_bitStr_eq_list] using h3
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨t₁, h₁⟩ := repDeciderProg_inv S.prog D.prog lam tau beta n x y a b h
    obtain ⟨p, t₀, hp', hcase⟩ := decMain_inv selfUniversal.closed _ h₁
    obtain ⟨rfl, -⟩ := hp'.deterministic hp
    by_cases hok : prepOk lam tau n (S.dim n) x y a b = true
    · rw [show prepResult (encode D.prog) lam tau beta n (S.dim n) x y a b =
          prepState (encode D.prog) lam tau beta n (S.dim n) x y a b by simp [prepResult, hok]] at hcase
      rcases hcase with ⟨h, -⟩ | ⟨st₀, st₁, hst, t₂, h₂⟩
      · simp [prepState] at h
      · rw [← hst, prepState_eq] at h₂
        have hacc := coordLoop_inv selfUniversal.closed (encode D.prog) (encode n) (S.dim n) _ _
          (x.map ofBool) (y.map ofBool) (toList (parse a)) (toList (parse b)) [] h₂
        simp only [prepOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        obtain ⟨⟨⟨hx, hy⟩, ha⟩, hb⟩ := hok
        obtain ⟨aa, bb, hA, hB, hall⟩ := hloop.mp hacc
        exact ⟨hx, hy, aa, bb, by rw [← hA, ha], by rw [← hB, hb], hall⟩
    · rw [show prepResult (encode D.prog) lam tau beta n (S.dim n) x y a b = .nil by
          simp [prepResult, hok]] at hcase
      rcases hcase with ⟨-, h⟩ | ⟨st₀, st₁, hst, -⟩
      · cases h
      · cases hst
  · rintro ⟨hx, hy, aa, bb, hA, hB, hall⟩
    have hpa : parse a = list (List.ofFn fun i => encode (aa i)) := by rw [hA, parse_toBitsPost]
    have hpb : parse b = list (List.ofFn fun i => encode (bb i)) := by rw [hB, parse_toBitsPost]
    have hok : prepOk lam tau n (S.dim n) x y a b = true := by
      simp only [prepOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨⟨hx, hy⟩, by rw [hpa, ← hA]⟩, by rw [hpb, ← hB]⟩
    rw [show prepResult (encode D.prog) lam tau beta n (S.dim n) x y a b =
        prepState (encode D.prog) lam tau beta n (S.dim n) x y a b by simp [prepResult, hok]] at hp
    have hacc := hloop.mpr ⟨aa, bb, hpa, hpb, hall⟩
    obtain ⟨t₂, h₂⟩ := coordLoop_of_acc selfUniversal.closed (encode D.prog) (encode n) (S.dim n) _ _
      (x.map ofBool) (y.map ofBool) (toList (parse a)) (toList (parse b)) [] hacc
    rw [← prepState_eq] at h₂
    obtain ⟨t', h'⟩ := repDeciderProg_runs S.prog D.prog lam tau beta n x y a b
      (decMain_runs_state selfUniversal.closed _ _ _ hp h₂)
    exact ⟨t', h'⟩
end MIPRE.Repeat
