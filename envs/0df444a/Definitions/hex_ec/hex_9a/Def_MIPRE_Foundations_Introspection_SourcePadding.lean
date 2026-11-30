-- Prove2me | Definitions.hex_ec.hex_9a.Def_MIPRE_Foundations_Introspection_SourcePadding
-- name    : MIPRE_Foundations_Introspection_SourcePadding
-- status  : Definition
-- author  : @thomasvidick
-- created : 2026-10-17T01:54:39.521174+00:00
-- url     : https://prove2.me/theorems/ec9ac5e5-7f74-43f7-befd-92025ce6a6b2
-- title:
--   Definitions of SourcePadding: Padding the original CL source game without changing its strategy Unused seed coordinates are ignored
-- statement:
--   The definitions of the module `MIPRE.Foundations.Introspection.SourcePadding` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Padding the original CL source game without changing its strategy. Unused seed coordinates are ignored. On every sampled padded question pair, the pulled-back questions have one common original seed. This suffices to preserve perfect PCC play with exactly the original Hilbert-space dimension.
--
--   **Definitions** (4): `MIPRE.Introspection.SourcePadding.decider`; `MIPRE.Introspection.SourcePadding.depthFamily` (Consume unused coordinates by the zero part of the existing first factor.); `MIPRE.Introspection.SourcePadding.family`; `MIPRE.Introspection.SourcePadding.strategy` (The common source measurement rule just restricts question coordinates.).
--
--   **Embedded lemmas** (1): the small results the bodies of these definitions need (proof fields, `simp` rules, decidability and finiteness instances), proved inside the bundle so that it imports no unproved statement: `positive_seed`.
--
--   **Formalization Note** The bundle is the module `MIPRE.Foundations.Introspection.SourcePadding` (`MIPRE/Foundations/Introspection/SourcePadding.lean`) with every declaration not listed removed, imports rewritten to the bundles of the module's import closure; the declarations keep their names, statements and bodies; the source module is split over 62 imported bundle(s).
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Introspection/SourcePadding.lean

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Introspection/SourcePadding.lean (definition bundle: declarations the uploaded statements rest on);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_dd.hex_51.Def_MIPRE_Foundations_PerfectStrategy
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_5a.hex_a0.Def_MIPRE_Foundations_OpBound_B
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_06.hex_9d.Def_MIPRE_Foundations_StateDistance_B
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_6f.hex_54.Def_MIPRE_Foundations_Sign
import Definitions.hex_88.hex_14.Def_MIPRE_Foundations_CrossConsistency
import Definitions.hex_26.hex_fb.Def_MIPRE_Foundations_CrossConsistency_B
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_f7.hex_ce.Def_MIPRE_Foundations_PVM_B
import Definitions.hex_39.hex_6c.Def_MIPRE_Foundations_Commutation
import Definitions.hex_98.hex_26.Def_MIPRE_Foundations_Dilation
import Definitions.hex_8b.hex_2e.Def_MIPRE_Foundations_Expanded
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_c1.hex_af.Def_MIPRE_Foundations_LowDegree_Anticomm
import Definitions.hex_19.hex_15.Def_MIPRE_Foundations_Weyl
import Definitions.hex_20.hex_9a.Def_MIPRE_Foundations_Parseval
import Definitions.hex_c6.hex_1c.Def_MIPRE_Foundations_Linearity
import Definitions.hex_d3.hex_02.Def_MIPRE_Foundations_Sandwich
import Definitions.hex_a6.hex_42.Def_MIPRE_Foundations_Pasting
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_2f.hex_4a.Def_MIPRE_Foundations_WeylEPR
import Definitions.hex_9a.hex_ac.Def_MIPRE_Foundations_Introspection_Types
import Definitions.hex_07.hex_59.Def_MIPRE_Foundations_Introspection_SamplingPrefix
import Definitions.hex_3b.hex_f7.Def_MIPRE_Foundations_Introspection_TwirlDistance
import Definitions.hex_c3.hex_dc.Def_MIPRE_Foundations_Introspection_LinearMeasurement
import Definitions.hex_a9.hex_84.Def_MIPRE_Foundations_Introspection_CommutatorParseval
import Definitions.hex_8c.hex_83.Def_MIPRE_Foundations_Introspection_BlockTwirl
import Definitions.hex_96.hex_68.Def_MIPRE_Foundations_Introspection_BlockPOVM
import Definitions.hex_c9.hex_dd.Def_MIPRE_Foundations_Introspection_EPR
import Definitions.hex_d3.hex_09.Def_MIPRE_Foundations_Introspection_BlockRetention
import Definitions.hex_fc.hex_53.Def_MIPRE_Foundations_Introspection_PauliMixing
import Definitions.hex_df.hex_2a.Def_MIPRE_Foundations_Introspection_RegisterTransport
import Definitions.hex_9e.hex_b8.Def_MIPRE_Foundations_Introspection_RegisterEPR
import Definitions.hex_d7.hex_eb.Def_MIPRE_Foundations_Introspection_RegisterMixing
import Definitions.hex_b1.hex_fc.Def_MIPRE_Foundations_Introspection_RegisterCoordinates
import Definitions.hex_a1.hex_30.Def_MIPRE_Foundations_Introspection_AuxiliaryChecks
import Definitions.hex_c1.hex_77.Def_MIPRE_Foundations_Introspection_TypedPredicate
import Definitions.hex_ee.hex_c9.Def_MIPRE_Foundations_Introspection_Readout
import Definitions.hex_34.hex_51.Def_MIPRE_Foundations_Introspection_FinalExtraction
import Definitions.hex_24.hex_34.Def_MIPRE_Foundations_Introspection_TypeGraph
import Definitions.hex_e2.hex_cd.Def_MIPRE_Foundations_Introspection_HonestCore
import Theorems.hex_c3.hex_bc.Thm_MIPRE_CL_CLFun_ExactlyOn_directSum
import Theorems.hex_9f.hex_22.Thm_MIPRE_SampledGame_dist_eq_card
import Theorems.hex_23.hex_1d.Thm_MIPRE_tracialValue_eq_one_of_re_eq_zero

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

/-- Consume unused coordinates by the zero part of the existing first factor.
Unlike `fullFamily`, this construction preserves the original depth. -/
def depthFamily (w : Bool) : CL.CLFun F J ℓ :=
  (family e L w).directSum (CL.CLFun.zeroOn (univ.map e)ᶜ ℓ)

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

end MIPRE.Introspection.SourcePadding
end


