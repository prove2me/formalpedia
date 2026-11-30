-- Prove2me | Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T03:44:13.914129+00:00
-- url     : https://prove2.me/theorems/5db23d2d-34ec-491e-8522-623ce37eb051
-- title:
--   Reflection Transpose Entries Mem
-- statement:
--   Definitions and structural lemmas for Reflection Transpose Entries Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ReflectionTransposeEntriesMem.lean

import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Fr
section Alg
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
def entSub (𝒜 : StarSubalgebra ℂ A) : Subalgebra ℂ (SlopeTestRemainingChoices S A) where
  carrier := {M | ∀ i j, M i j ∈ 𝒜}
  mul_mem' {M N} hM hN i j := by
    rw [Matrix.mul_apply]
    exact 𝒜.sum_mem fun k _ => 𝒜.mul_mem (hM i k) (hN k j)
  add_mem' {M N} hM hN i j := 𝒜.add_mem (hM i j) (hN i j)
  algebraMap_mem' a i j := by
    rw [Matrix.algebraMap_matrix_apply]
    split_ifs
    · exact 𝒜.algebraMap_mem a
    · exact 𝒜.zero_mem
variable {𝒜 : StarSubalgebra ℂ A}
def E2 (𝒜 : StarSubalgebra ℂ A) (M : M2 (SlopeTestRemainingChoices S A)) : Prop := ∀ i j, M i j ∈ entSub 𝒜
def Gens (𝒜 : StarSubalgebra ℂ A) (L : LevelData A r) (st : Start A) : Prop :=
  (∀ g ∈ zfns L, g ∈ 𝒜) ∧ (∀ Y : ℂ, star Y = Y → ∀ i j, st.QQ Y i j ∈ 𝒜) ∧
    (∀ Y : ℂ, star Y = Y → st.x Y ∈ 𝒜) ∧ (∀ Y ∈ st.inv, star Y = Y → st.xi Y ∈ 𝒜)
def Cl (𝒜 : StarSubalgebra ℂ A) (st : Start A) (f : FrameData S A) : Prop :=
  f.F ∈ entSub 𝒜 ∧ f.Fi ∈ entSub 𝒜 ∧ f.c ∈ entSub 𝒜 ∧ f.ci ∈ entSub 𝒜 ∧
    (∀ Y : ℂ, star Y = Y → E2 𝒜 (f.TT Y)) ∧ (∀ Y : ℂ, star Y = Y → f.x Y ∈ entSub 𝒜) ∧
    (∀ Y ∈ st.inv, star Y = Y → f.xi Y ∈ entSub 𝒜)
end Alg
section Top
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
end Top
end Formalism.FourierDecayAlt.P5.HerA


