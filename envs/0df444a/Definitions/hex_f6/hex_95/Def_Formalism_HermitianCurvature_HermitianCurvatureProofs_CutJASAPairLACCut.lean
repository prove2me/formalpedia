-- Prove2me | Definitions.hex_f6.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACCut
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACCut
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T21:15:37.472128+00:00
-- url     : https://prove2.me/theorems/f6959ad4-773f-55ce-9473-86c388485583
-- title:
--   Cut JASAPair LACCut
-- statement:
--   Definitions and structural lemmas for Cut JASAPair LACCut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLACCut.lean

import Definitions.hex_bf.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLExh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open Formalism.FourierDecayAlt
open Formalism.REAL Formalism.QuantumDeterminants
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def ACProper : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (C C' : Set (B.Mat k r)),
    IsCompact C → IsCompact C' → C' ⊆ JF.Om k r D.z D.z' →
    ∃ P : Set (B.SS k r), IsCompact P ∧ ∀ p, D.inSS p → ∀ g ∈ C', B.sgs p g ∈ C → p ∈ P
def ACBump : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (K : Set ((Fin r → ℂ) × ℂ)),
    IsCompact K → K ⊆ JF.QDom k r D.z D.z' →
    ∃ φ₀ : B.Mat k r → ℝ, ContDiff ℝ ∞ φ₀ ∧ (∀ g, 0 ≤ φ₀ g) ∧ HasCompactSupport φ₀ ∧
      tsupport φ₀ ⊆ Q.OmPlus k r D.z D.z' ∧ ∀ q ∈ K, 0 < φ₀ (B.gq D q)
def ACInv : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (φ₀ : B.Mat k r → ℝ), Continuous φ₀ →
    ∀ p₀, D.inSS p₀ → ∀ g : B.Mat k r, ∫ p, φ₀ (B.sgs p (B.sgs p₀ g)) ∂D.μSS = ∫ p, φ₀ (B.sgs p g) ∂D.μSS
def ACInt : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (φ₀ : B.Mat k r → ℝ), Continuous φ₀ → HasCompactSupport φ₀ →
    ∀ g ∈ JF.Om k r D.z D.z', Integrable (fun p => φ₀ (B.sgs p g)) D.μSS
def ACHaarPos : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (O : Set (B.SS k r)), IsOpen O → oneP ∈ O → 0 < D.μSS O
def ACSmooth : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (φ₀ : B.Mat k r → ℝ),
    ContDiff ℝ ∞ φ₀ → HasCompactSupport φ₀ → tsupport φ₀ ⊆ Q.OmPlus k r D.z D.z' →
    ∀ g₀ ∈ JF.Om k r D.z D.z', ∃ (U : Set (B.Mat k r)) (I' : B.Mat k r → ℝ), IsOpen U ∧ g₀ ∈ U ∧
      ContDiffOn ℝ ∞ I' U ∧ ∀ g ∈ U, g ∈ B.GV k r → ∫ p, φ₀ (B.sgs p g) ∂D.μSS = I' g
end Formalism.FourierDecayAlt.P.CutMP.JA.SA


