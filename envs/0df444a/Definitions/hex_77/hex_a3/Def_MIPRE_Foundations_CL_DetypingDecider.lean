-- Prove2me | Definitions.hex_77.hex_a3.Def_MIPRE_Foundations_CL_DetypingDecider
-- name    : MIPRE_Foundations_CL_DetypingDecider
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T02:50:39.00643+00:00
-- url     : https://prove2.me/theorems/77a3c271-a6c9-4548-9773-19d6dd090e87
-- title:
--   Definitions of DetypingDecider: Acceptance and global answer bounds for the detyping compiler
-- statement:
--   The definitions of the module `MIPRE.Foundations.CL.DetypingDecider` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). # Acceptance and global answer bounds for the detyping compiler
--
--   **Definitions** (1): `MIPRE.CL.Detyping.DeciderProgram.verifier` (The executable sampler and decider form a normal-form ambient verifier.).
--
--   **Embedded lemmas** (4): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `accepts_iff`, `decisionStage_accepts_direct`, `decisionStage_accepts_indirect`, `prog_accepts_iff_stage`.
--
--   **Formalization Note** The bundle is the module `MIPRE.Foundations.CL.DetypingDecider` (`MIPRE/Foundations/CL/DetypingDecider.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 48 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/CL/DetypingDecider.lean; blueprint lem:detype-executable-decider

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/CL/DetypingDecider.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_05.hex_e0.Def_MIPRE_Foundations_CL_DetypingGame
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_a2.hex_39.Def_MIPRE_Foundations_CL_TypedSampler
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_ff.hex_b2.Def_MIPRE_Foundations_Cost_BinaryCompare
import Definitions.hex_7d.hex_88.Def_MIPRE_Foundations_Cost_TreeBits
import Definitions.hex_83.hex_82.Def_MIPRE_Foundations_CL_DetypingProgFinite
import Definitions.hex_aa.hex_18.Def_MIPRE_Foundations_CL_DetypingProgParse
import Definitions.hex_47.hex_48.Def_MIPRE_Foundations_CL_DetypingQueries
import Definitions.hex_66.hex_b7.Def_MIPRE_Foundations_CL_DetypingProgBits
import Definitions.hex_7d.hex_85.Def_MIPRE_Foundations_CL_DetypingProgCall
import Definitions.hex_23.hex_73.Def_MIPRE_Foundations_CL_DetypingProgRoute
import Definitions.hex_2d.hex_c8.Def_MIPRE_Foundations_VerifierValue
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_CL_DetypingProgQueries
import Definitions.hex_37.hex_30.Def_MIPRE_Foundations_CL_DetypingProgSampler
import Definitions.hex_6a.hex_53.Def_MIPRE_Foundations_CL_DetypingDeciderRoute
import Definitions.hex_b9.hex_e1.Def_MIPRE_Foundations_CL_DetypingDeciderProg
import Theorems.hex_49.hex_db.Thm_MIPRE_Cost_Eval_deterministic
import Theorems.hex_d7.hex_a8.Thm_MIPRE_Cost_encode_injective
import Theorems.hex_c6.hex_e7.Thm_MIPRE_CL_Detyping_DeciderProgram_decisionStage_direct
import Theorems.hex_fc.hex_aa.Thm_MIPRE_CL_Detyping_DeciderProgram_decisionStage_halts
import Theorems.hex_89.hex_fc.Thm_MIPRE_CL_Detyping_DeciderProgram_decisionStage_indirect
import Theorems.hex_9f.hex_8d.Thm_MIPRE_CL_Detyping_DeciderProgram_post_apply
import Theorems.hex_22.hex_83.Thm_MIPRE_CL_Detyping_DeciderProgram_prog_runs
import Theorems.hex_b7.hex_ee.Thm_MIPRE_CL_Detyping_DeciderProgram_route_context
import Theorems.hex_51.hex_a5.Thm_MIPRE_CL_Detyping_Program_readNat_encode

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

end MIPRE.CL.Detyping.DeciderProgram


