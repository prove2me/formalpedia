-- Prove2me | Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T08:24:50.69805+00:00
-- url     : https://prove2.me/theorems/3c2794d5-d3cb-40ad-ad70-8bf6cadd80f0
-- title:
--   Support Phi Zero Subset
-- statement:
--   Definitions and structural lemmas for Support Phi Zero Subset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SupportPhiZeroSubset.lean

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_55.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatNormBound
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBI
open Finset Filter Topology MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
open Classical
def gPoly {r : ℕ} (TT : ℝ) (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : ℝ :=
  Complex.normSq M.det - TT * Complex.normSq (M.submatrix Fin.castSucc Fin.castSucc).det
section fibre
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def fibInt (Bs : B.RealPlaceData k r Wp Wq) (μ0 μ0' : Measure (Mt k r)) (F : B.Mat k r → (Wq →L[ℂ] Wp))
    (g : B.Mat k r) : Wq →L[ℂ] Wp :=
  ∫ p, B.rho Bs p F g ∂((Bs.μW.prod μ0).prod (Bs.μW'.prod μ0'))
def phi0 (Bs : B.RealPlaceData k r Wp Wq) (μ0 μ0' : Measure (Mt k r)) (sec : G.Mat (r + 1) → Mt k r)
    (F : B.Mat k r → (Wq →L[ℂ] Wp)) : G.Mat (r + 1) → (Wq →L[ℂ] Wp) := fun Z =>
  if 0 < gPoly (Tz k r Bs.z * Tz k r Bs.z') (Matrix.of Z) then fibInt Bs μ0 μ0' F (Matrix.of (sec Z)) else 0
def IsSec (Bs : B.RealPlaceData k r Wp Wq) (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r)
    (sec : G.Mat (r + 1) → Mt k r) : Prop :=
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) sec {Z | 0 < gPoly (Tz k r Bs.z * Tz k r Bs.z') (Matrix.of Z)} ∧
    ∀ Z, 0 < gPoly (Tz k r Bs.z * Tz k r Bs.z') (Matrix.of Z) →
      Matrix.of (sec Z) ∈ B.GV k r ∧ Zhat k r Bs.z Bs.z' (Matrix.of (sec Z)) = Matrix.of Z ∧
        D.IsDFrame Bs ν' m₀ (Matrix.of (sec Z))
end fibre
def SectionExists : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r),
    D.IsBaseFrame Bs ν' m₀ → ∃ sec : G.Mat (r + 1) → Mt k r, IsSec Bs ν' m₀ sec
def FibIntSmooth : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq)
    (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) (μ0 μ0' : Measure (Mt k r)) (sec : G.Mat (r + 1) → Mt k r)
    (F : B.Mat k r → (Wq →L[ℂ] Wp)),
    D.IsBaseFrame Bs ν' m₀ → B.IsHaarOn (C2.N0set k r Bs.z) μ0 → B.IsHaarOn (C2.N0set k r Bs.z') μ0' →
    IsSec Bs ν' m₀ sec → KB.CptCoef Bs F → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (phi0 Bs μ0 μ0' sec F)
def FibIntCells : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq),
    ∃ (μ0 μ0' : Measure (Mt P.k P.r)) (c : ℂ), B.IsHaarOn (C2.N0set P.k P.r p.T.base.z) μ0 ∧
      B.IsHaarOn (C2.N0set P.k P.r p.T.base.z') μ0' ∧
      ∀ sec : G.Mat (P.r + 1) → Mt P.k P.r, IsSec p.T.base p.ν' p.m₀ sec →
      ∀ F, KB.CptCoef p.T.base F →
      ∀ (a : C.LPt) (σ : Equiv.Perm (Fin (P.r + 1))) (d : Fin (P.r + 1) → ℂ), D.IsLocPt a (P.r + 1) →
        U.hMat σ d = D.ptMatN a (P.r + 1) →
        p.V F a = U.PhiTop (p := P.r + 1) (s := 0) U.betaU σ d (c • phi0 p.T.base μ0 μ0' sec F)
          fun x => x.elim0
def Phi0Support : Prop :=
  ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r)
    (μ0 μ0' : Measure (Mt k r)) (sec : G.Mat (r + 1) → Mt k r) (F : B.Mat k r → (Wq →L[ℂ] Wp)),
    B.IsHaarOn (C2.N0set k r Bs.z) μ0 → B.IsHaarOn (C2.N0set k r Bs.z') μ0' → IsSec Bs ν' m₀ sec →
    KB.CptCoef Bs F → HasCompactSupport (phi0 Bs μ0 μ0' sec F) ∧
      ∀ Z ∈ tsupport (phi0 Bs μ0 μ0' sec F), G.detM Z ≠ 0
def PhiZeroOfParts : Prop := SectionExists → FibIntSmooth → FibIntCells → KB.PhiZero
end
end Formalism.FourierDecayAlt.P.PBI
namespace Formalism.FourierDecayAlt.P
open MeasureTheory Formalism.FourierDecayAlt
end Formalism.FourierDecayAlt.P


