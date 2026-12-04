-- Prove2me | Definitions.hex_76.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPair
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:55:21.922225+00:00
-- url     : https://prove2.me/theorems/76914abe-10f7-5b2b-a7eb-4db87be852dd
-- title:
--   Cut SERDSPair
-- statement:
--   Definitions and structural lemmas for Cut SERDSPair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPair.lean

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_74.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDBeta
import Definitions.hex_5a.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDResRad
import Definitions.hex_b2.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportInClassGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
def eR (k r : ℕ) (x : (Fin r → ℂ) × Mx k r) : B.Mat k r := wCell k r (Fin.last r) x.1 * x.2
def RDSPIpSwap : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (π : Mx k r → (Wp →L[ℂ] Wp)) (π' : Mx k r → (Wq →L[ℂ] Wq)) (μ : Measure (Mt k r))
    (Φ Ψ : RadSp k r z z' π π') (c : Fin r → ℂ), radIp μ Φ Ψ = LocFacts₂ μ 0 Ψ Φ c
def RDSPEOm : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq),
    (∀ x ∈ DomR k r D.z D.z', eR k r x ∈ JF.Om k r D.z D.z') ∧ ContinuousOn (eR k r) (DomR k r D.z D.z') ∧
      JF.Om k r D.z D.z' ⊆ B.GPos D
def RDSPZeroR : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
    (X Y : B.Mat k r → (Wq →L[ℂ] Wp)), X ∈ Q.FFl k r D.z D.z' D.π D.π' 0 (JF.Om k r D.z D.z') →
      Y ∈ Q.FFl k r D.z D.z' D.π D.π' 0 (JF.Om k r D.z D.z') →
      (∀ x ∈ DomR k r D.z D.z', X (eR k r x) = Y (eR k r x)) → ∀ g ∈ JF.Om k r D.z D.z', X g = Y g
def RDSPExh : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq),
    ∀ X ∈ Q.FFl k r D.z D.z' D.π D.π' 0 (JF.Om k r D.z D.z'), ∀ C : Set (B.Mat k r), IsCompact C →
      C ⊆ JF.Om k r D.z D.z' →
      ∃ (F : B.Mat k r → (Wq →L[ℂ] Wp)) (U : Set (B.Mat k r)), B.CkOn ⊤ (B.GV k r) F ∧ HasCompactSupport F ∧
        tsupport F ⊆ JF.Om k r D.z D.z' ∧ IsOpen U ∧ C ⊆ U ∧
        (∀ p, D.inSS p → ∀ g ∈ JF.Om k r D.z D.z', B.sgs p g ∈ U → g ∈ U) ∧
        ∀ g ∈ JF.Om k r D.z D.z', (g ∈ U → B.JF D F g = X g) ∧ (X g = 0 → B.JF D F g = 0)
def RDSPJFMem : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
    (F : B.Mat k r → (Wq →L[ℂ] Wp)), B.CkOn ⊤ (B.GV k r) F → HasCompactSupport F → tsupport F ⊆ JF.Om k r D.z D.z' →
      B.JF D F ∈ Q.FFl k r D.z D.z' D.π D.π' 0 (JF.Om k r D.z D.z') ∧
      ∀ g ∈ JF.Om k r D.z D.z', B.JF D F g ≠ 0 → ∃ p, D.inSS p ∧ B.sgs p g ∈ tsupport F
def RDSPOp : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
    (Θ : B.DiffOp k r Wp Wq), B.SmoothCoef (B.GPos D) Θ → B.Commutes D (B.GPos D) Θ →
    ∀ F : B.Mat k r → (Wq →L[ℂ] Wp), B.CkOn ⊤ (B.GV k r) F → HasCompactSupport F → tsupport F ⊆ JF.Om k r D.z D.z' →
      (B.CkOn ⊤ (B.GV k r) (B.opApply Θ F) ∧ HasCompactSupport (B.opApply Θ F) ∧
        tsupport (B.opApply Θ F) ⊆ tsupport F) ∧
      (B.CkOn ⊤ (B.GV k r) (B.opAdj Θ F) ∧ HasCompactSupport (B.opAdj Θ F) ∧
        tsupport (B.opAdj Θ F) ⊆ tsupport F) ∧
      ∀ g ∈ JF.Om k r D.z D.z', B.opApply Θ (B.JF D F) g = B.JF D (B.opApply Θ F) g ∧
        B.opAdj Θ (B.JF D F) g = B.JF D (B.opAdj Θ F) g
def RDSPLoc : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (Θ : B.DiffOp k r Wp Wq)
    (U : Set (B.Mat k r)) (X Y : B.Mat k r → (Wq →L[ℂ] Wp)), IsOpen U → (∀ g ∈ U, g ∈ B.GV k r → X g = Y g) →
      ∀ g ∈ U, g ∈ B.GV k r → B.opApply Θ X g = B.opApply Θ Y g ∧ B.opAdj Θ X g = B.opAdj Θ Y g
section Help
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end Help
end Formalism.FourierDecayAlt.P.CutSE


