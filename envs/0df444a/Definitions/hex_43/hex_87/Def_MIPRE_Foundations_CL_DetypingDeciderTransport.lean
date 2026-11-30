-- Prove2me | Definitions.hex_43.hex_87.Def_MIPRE_Foundations_CL_DetypingDeciderTransport
-- name    : MIPRE_Foundations_CL_DetypingDeciderTransport
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T02:53:11.42246+00:00
-- url     : https://prove2.me/theorems/438717af-0add-4dd9-9cbf-cdb50940ee0b
-- title:
--   Definitions of DetypingDeciderTransport: Same-state soundness for the actual detyped verifier The actual sampler's numbered CL presentations have precisely the…
-- statement:
--   The definitions of the module `MIPRE.Foundations.CL.DetypingDeciderTransport` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Same-state soundness for the actual detyped verifier. The actual sampler's numbered CL presentations have precisely the finite detyping distribution after the coordinate permutation. Together with the proved executable predicate law, this transports the existing finite-game restriction to strategies for the compiled ambient verifier.
--
--   **Definitions** (6): `MIPRE.CL.Detyping.DeciderProgram.doubledVectorEquiv` (Undo coordinate numbering while preserving the doubling tag.); `MIPRE.CL.Detyping.DeciderProgram.fromFiniteSync` (Transport a synchronous finite-game strategy to the actual compiled verifier.); `MIPRE.CL.Detyping.DeciderProgram.restrictAmbient` (Restrict an actual compiled-verifier strategy to valid typed graph views.); `MIPRE.CL.Detyping.DeciderProgram.sourceFamily`; `MIPRE.CL.Detyping.DeciderProgram.toFinite` (Read the actual compiled-verifier strategy in the unnumbered finite game.); `MIPRE.CL.Detyping.DeciderProgram.vectorEquiv` (The coordinate numbering is an equivalence of the complete question spaces.).
--
--   **Formalization Note** The bundle is the module `MIPRE.Foundations.CL.DetypingDeciderTransport` (`MIPRE/Foundations/CL/DetypingDeciderTransport.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 52 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/CL/DetypingDeciderTransport.lean

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/CL/DetypingDeciderTransport.lean (definition bundle: declarations the uploaded statements rest on);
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
import Definitions.hex_77.hex_a3.Def_MIPRE_Foundations_CL_DetypingDecider
import Definitions.hex_bd.hex_d5.Def_MIPRE_Foundations_CL_DetypingDeciderGame
import Definitions.hex_25.hex_fa.Def_MIPRE_Foundations_CL_DetypingCompleteSupport
import Definitions.hex_6b.hex_a6.Def_MIPRE_Foundations_CL_DetypingComplete
import Theorems.hex_4c.hex_35.Thm_MIPRE_SyncStrategy_isPCC_relabel
import Theorems.hex_b4.hex_2b.Thm_MIPRE_SyncStrategy_value_relabel

/-! # Same-state soundness for the actual detyped verifier

The actual sampler's numbered CL presentations have precisely the finite
detyping distribution after the coordinate permutation. Together with the
proved executable predicate law, this transports the existing finite-game
restriction to strategies for the compiled ambient verifier.
-/

noncomputable section

namespace MIPRE.CL.Detyping.DeciderProgram

open Cost Finset
set_option linter.unusedSectionVars false

variable {T : Type*} [Fintype T] [DecidableEq T] [SizedEncoding T]
variable {ℓ : ℕ} (E : T → T → Prop) [DecidableRel E]
variable (S : TypedSampler ℓ T) (D : TypedDecider T) (C : CutoffProgram)

/-- The coordinate numbering is an equivalence of the complete question spaces. -/
def vectorEquiv (s : ℕ) : (Coord T (Fin s) → 𝔽₂) ≃ (Fin (graphDim T + s) → 𝔽₂) where
  toFun := push (registerEquiv s).toEmbedding
  invFun := pull (registerEquiv s).toEmbedding
  left_inv := pull_push _
  right_inv z := by
    funext i
    obtain ⟨q, rfl⟩ := (registerEquiv (T := T) s).surjective i
    exact push_apply _ _ q

def sourceFamily (n : ℕ) (w : Bool) := S.cl n (Player.ofBool w)

/-- Read the actual compiled-verifier strategy in the unnumbered finite game. -/
def toFinite (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (R : TensorProductStrategy ((verifier E S D C hℓ hD).game n (C.outer n))) :
    TensorProductStrategy (Detyping.game E (sourceFamily S n) (typedPredicate S D C n)) :=
  R.relabel _ (vectorEquiv (S.dim n)) (vectorEquiv (S.dim n)) (.refl _) (.refl _)

/-- Restrict an actual compiled-verifier strategy to valid typed graph views. -/
def restrictAmbient (hne : (Graph.edges E).Nonempty) (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (R : TensorProductStrategy ((verifier E S D C hℓ hD).game n (C.outer n))) :
    TensorProductStrategy (typedGame E hne (sourceFamily S n) (typedPredicate S D C n)) :=
  Detyping.restrict E hne _ _ (toFinite E S D C hℓ hD n R)

/-- Undo coordinate numbering while preserving the doubling tag. -/
def doubledVectorEquiv (s : ℕ) :
    (Bool × (Fin (graphDim T + s) → 𝔽₂)) ≃ (Bool × (Coord T (Fin s) → 𝔽₂)) :=
  Equiv.prodCongr (.refl Bool) (vectorEquiv s).symm

/-- Transport a synchronous finite-game strategy to the actual compiled verifier. -/
def fromFiniteSync (hℓ : 0 < ℓ) (hD : D.Total) (n : ℕ)
    (R : SyncStrategy (Detyping.game E (sourceFamily S n) (typedPredicate S D C n)).doubled) :
    SyncStrategy ((verifier E S D C hℓ hD).game n (C.outer n)).doubled :=
  R.relabel _ (doubledVectorEquiv (S.dim n)) (.refl _)

end MIPRE.CL.Detyping.DeciderProgram


