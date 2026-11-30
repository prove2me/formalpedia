-- Prove2me | Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
-- name    : Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:45:36.043418+00:00
-- url     : https://prove2.me/theorems/d2d8189c-6d31-4dab-ac9d-298d51d5dd5a
-- title:
--   Basic Lift All
-- statement:
--   Definitions and structural lemmas for Basic Lift All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/BasicLiftAll.lean

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_45.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatOpA
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.HatNF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
noncomputable section
section actual
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def PolyLift (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (o κ : ℕ) (a : RA P Bs) : Prop :=
  ∃ Θ : B.DiffOp P.k P.r Wp Wq, Formalism.FourierDecayAlt.P.CutMP.PolyOp o κ Θ ∧ TL.RadIs P Bs Θ a.1
end actual
def BasicLiftAll (a : ℕ → ℕ) : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par)
    (Bs : B.RealPlaceData P.k P.r Wp Wq) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (μ : Measure (Mt P.k P.r))
    (L : LevelData (RA P Bs) P.r) (st : Start (RA P Bs)) (l0 : ℕ) (d : Q.NFData P (RA P Bs)),
    P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 → IsNF X d → ∀ x ∈ basics d,
      x ∈ nfSpan d {θ | PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) θ} 0 (a P.r) 1
def CutPow (e : ℕ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ x, x < δ → φ x = 0) ∧
    ∃ a R : ℝ, ∀ x, R ≤ x → φ x = a * x ^ e
def mulG {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) (φ : ℝ → ℝ) (f : B.Mat k r → (Wq →L[ℂ] Wp)) :
    B.Mat k r → (Wq →L[ℂ] Wp) :=
  fun g => ((φ (Gf k r Bs.z Bs.z' g) : ℝ) : ℂ) • f g
def WordBound {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq) (a : ℕ)
    (w : List C.Letter) (C : ℝ) (J : ℕ) (Θs : List (B.DiffOp P.k P.r Wp Wq))
    (K : (ℝ → ℝ) → (B.Mat P.k P.r → (Wq →L[ℂ] Wp)) → Prop) : Prop :=
  0 ≤ C ∧ (∀ Θ ∈ Θs, Formalism.FourierDecayAlt.P.CutMP.PolyOp (w.length * (2 * P.r + P.k + 1))
      (w.length * (8 * (P.r + 1) * (2 * P.r + P.k + 1))) Θ) ∧
    ∀ φ f, K φ f → ∀ (e : Ix (Fin w.length)) (c : Fin (P.r + 1) → ℂ), (∀ l, c l ≠ 0) →
      0 < TBB.Gp p (TBB.bigPt P.r c) →
      ‖B.hsVec (p.V (p.Θ.Θ w e (mulG p.T.base φ f)) (TBB.bigPt P.r c))‖ ≤
        C * (‖∏ l, c l‖⁻¹ ^ w.length * (TBB.Gp p (TBB.bigPt P.r c))⁻¹ ^ (a * w.length)) *
          (∑ j ∈ Finset.range (J + 1), |LE.ld j φ (TBB.Gp p (TBB.bigPt P.r c))|) *
          (Θs.map fun Θ => ‖B.hsVec (p.V (B.opApply Θ f) (TBB.bigPt P.r c))‖).sum
end
end GlobalTheory.HatNF


