-- Prove2me | Definitions.hex_23.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFP
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:32:09.874737+00:00
-- url     : https://prove2.me/theorems/23efdf39-b7bf-5b90-ba79-05087e87f8c5
-- title:
--   Cut FP
-- statement:
--   Definitions and structural lemmas for Cut FP, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutFP.lean

import Definitions.hex_ff.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothGConst
import Definitions.hex_8f.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvMemOfKappa
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutFP
def GoodFnLeaf : Prop :=
  ∀ (k ρ : ℕ) (z z' : Fin (2 * ρ + k + 1) → ℂ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (π : Q.Mx k ρ → (Wp →L[ℂ] Wp)) (π' : Q.Mx k ρ → (Wq →L[ℂ] Wq)),
    0 ≤ Tz k ρ z * Tz k ρ z' → ∀ (X : Q.ActualOps k ρ z z' π π') (j : Fin 6), ParameterFamilyAlgebra.Good z z' π π' (X.fn j)
def GoodTLeaf : Prop :=
  ∀ (k ρ : ℕ) (z z' : Fin (2 * ρ + k + 1) → ℂ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (π : Q.Mx k ρ → (Wp →L[ℂ] Wp)) (π' : Q.Mx k ρ → (Wq →L[ℂ] Wq)),
    (∀ c : Fin ρ → ℂ, c ∈ OmX ρ) → (∀ c c' : Fin ρ → ℂ, c = c') →
    ∀ (X : Q.ActualOps k ρ z z' π π') (Y : ℂ) (a b : Fin 2), ParameterFamilyAlgebra.Good z z' π π' (X.t Y a b)
def RdVLeaf : Prop :=
  ∀ (k ρ : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (X : Q.Mx k ρ),
    Formalism.FourierDecayAlt.P.Qx3.LieLev (Fin.last ρ) X → ParameterFamilyAlgebra.ParOK k ρ (E := E) (RdV X)
section Asm
open Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Fr
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end Asm
end Formalism.FourierDecayAlt.P.CutFP


