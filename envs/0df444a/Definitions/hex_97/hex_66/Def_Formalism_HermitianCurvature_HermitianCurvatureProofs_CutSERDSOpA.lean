-- Prove2me | Definitions.hex_97.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpA
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpA
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T13:41:39.329753+00:00
-- url     : https://prove2.me/theorems/97669430-a600-5362-8d90-085a7ac70eb1
-- title:
--   Cut SERDSOp A
-- statement:
--   Definitions and structural lemmas for Cut SERDSOp A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSOpA.lean

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_ab.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAAll
import Definitions.hex_64.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatPolyOK
import Definitions.hex_5d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDCCLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
def RDSPolyProp : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
    (o κ : ℕ) (Θ : B.DiffOp k r Wp Wq), CutMP.PolyOp o κ Θ → B.Commutes D (B.GPos D) Θ → OpProp1 D Θ
def RDSAGrp : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par)
    (D : B.RealPlaceData P.k P.r Wp Wq), IsPlace P D.z D.z' D.π D.π' → ∀ y : ℂ,
    ∃ Θ Θv : B.DiffOp P.k P.r Wp Wq, (∃ o κ : ℕ, CutMP.PolyOp o κ Θ) ∧ (∃ o κ : ℕ, CutMP.PolyOp o κ Θv) ∧
      B.Commutes D (B.GPos D) Θ ∧ B.Commutes D (B.GPos D) Θv ∧
      ∀ J : B.Mat P.k P.r → (Wq →L[ℂ] Wp), J ∈ Q.FFl P.k P.r D.z D.z' D.π D.π' 0 (JF.Om P.k P.r D.z D.z') →
        ∀ x ∈ DomR P.k P.r D.z D.z',
          resG P.k P.r (Fin.last P.r) (B.opApply Θ J) x.1 x.2 =
              CutMP.dMul (CutMP.drF P.r) (Q.crd (Q.cmp (Q.vAB P.r y P.r) 0) (resG P.k P.r (Fin.last P.r) J)) x.1 x.2 ∧
            resG P.k P.r (Fin.last P.r) (B.opApply Θv J) x.1 x.2 =
              CutMP.dMul (CutMP.drbF P.r) (Q.crd (Q.cmp (CutMP.vABm P.r y P.r) 0) (resG P.k P.r (Fin.last P.r) J))
                x.1 x.2
def RDSARad : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (X : ActualOps P.k P.r z z' π π')
    (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r), IsActualLevel X L →
    ∀ (y : ℂ) (Φ : RadSp P.k P.r z z' π π'),
      (((L.Ahat y).1 Φ : RadSp P.k P.r z z' π π') : Fn P.k P.r (Wq →L[ℂ] Wp)) =
          CutMP.dMul (CutMP.drF P.r) (Q.crd (Q.cmp (Q.vAB P.r y P.r) 0) (Φ : Fn P.k P.r (Wq →L[ℂ] Wp))) ∧
        (((L.Ahatv y).1 Φ : RadSp P.k P.r z z' π π') : Fn P.k P.r (Wq →L[ℂ] Wp)) =
          CutMP.dMul (CutMP.drbF P.r) (Q.crd (Q.cmp (CutMP.vABm P.r y P.r) 0) (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)))
def RDSALoc : Prop :=
  ∀ (r : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (y : ℂ) (f f' : (Fin r → ℂ) → E),
    (∀ c ∈ OmX r, f c = f' c) → ∀ c ∈ OmX r,
      (Q.vAB r y r).1 f c = (Q.vAB r y r).1 f' c ∧ (CutMP.vABm r y r).1 f c = (CutMP.vABm r y r).1 f' c
end Formalism.FourierDecayAlt.P.CutSE


