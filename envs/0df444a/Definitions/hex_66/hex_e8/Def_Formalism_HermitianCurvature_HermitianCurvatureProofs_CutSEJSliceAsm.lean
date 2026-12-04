-- Prove2me | Definitions.hex_66.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceAsm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceAsm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T06:51:31.249026+00:00
-- url     : https://prove2.me/theorems/66e8496c-27ab-5614-8ff7-d546bb5c9f00
-- title:
--   Cut SEJSlice Asm
-- statement:
--   Definitions and structural lemmas for Cut SEJSlice Asm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSliceAsm.lean

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
section Sob
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
def Dx (X : ActualOps k r z z' π π') (l : Fin r) (Ξ : RadSp k r z z' π π') : RadSp k r z z' π π' :=
  dT X l Ξ + dTb X l Ξ
def Dy (X : ActualOps k r z z' π π') (l : Fin r) (Ξ : RadSp k r z z' π π') : RadSp k r z z' π π' :=
  Complex.I • (dT X l Ξ - dTb X l Ξ)
def wd7 (X : ActualOps k r z z' π π') (l : Fin r) (Ξ : RadSp k r z z' π π') : Fin 7 → RadSp k r z z' π π' :=
  ![Ξ, dT X l Ξ, dTb X l Ξ, dT X l (dT X l Ξ), dTb X l (dT X l Ξ), dT X l (dTb X l Ξ), dTb X l (dTb X l Ξ)]
end Sob
section Dom
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
end Dom
section Main
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
end Main
section Gen
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
def wlist7 : Fin 7 → List (Fin 6) :=
  ![[], [2, 0], [5, 3], [2, 0, 2, 0], [5, 3, 2, 0], [2, 0, 5, 3], [5, 3, 5, 3]]
end Gen
end Formalism.FourierDecayAlt.P.CutSE


