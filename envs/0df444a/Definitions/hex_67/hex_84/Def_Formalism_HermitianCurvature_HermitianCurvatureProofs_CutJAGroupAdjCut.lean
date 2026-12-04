-- Prove2me | Definitions.hex_67.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjCut
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjCut
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T15:16:28.360263+00:00
-- url     : https://prove2.me/theorems/67845fdf-786f-546f-840d-ba4645251bd2
-- title:
--   Cut JAGroup Adj Cut
-- statement:
--   Definitions and structural lemmas for Cut JAGroup Adj Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGroupAdjCut.lean

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.JA.GA
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
noncomputable section
def gaChi (x : ℝ) : ℝ := Real.smoothTransition (2 * x - 1)
def GACutGraded : Prop :=
  ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (k r : ℕ) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq)
    (χ₀ : ℝ → ℝ), C6.IsCut0 χ₀ → ∀ (ε A Bg : ℝ) (F : B.Mat k r → (Wq →L[ℂ] Wp)), 0 < ε → Cg * ((r : ℝ) + 1) ≤ Bg →
      B.CkOn ⊤ (B.GV k r) F → (∀ m : ℕ, B.InCC (A - Bg * m) m F) →
      B.CkOn ⊤ (B.GV k r) (D.cutF Bs χ₀ F ε) ∧ ∀ m : ℕ, B.InCC (A - Bg * m) m (D.cutF Bs χ₀ F ε)
def GAJComm : Prop :=
  ∃ Cc Cg : ℝ, 0 ≤ Cc ∧ 0 ≤ Cg ∧ ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Wp Wq : InfinitePlace E → Type)
    [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
    [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
    [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
    (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (χ : ℝ → ℝ)
    (ν' : Fin S.f → Fin (2 * S.G.r + S.G.k + 1) → ℂ) (m₀ : Fin S.f → B.Mat S.G.k S.G.r)
    (top : ∀ v : Fin S.f, (B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) → List C.Letter → C.LPt → C.LPt → ℂ)
    (A₀ : ℝ),
    BuiltOW Cc S T f χ ν' m₀ top A₀ →
    ∀ v (Θ : (B.DiffOp S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))) (d Bg : ℝ), 0 ≤ d → Cg * ((S.G.r : ℝ) + 1) ≤ Bg →
      IsAAOp S T v Θ → CutCoef S T v Θ d Bg →
      ∀ (η : ℝ) (F : GFn S v), 0 < η → B.CkOn ⊤ (B.GV S.G.k S.G.r) F →
        CCg S v (B.AB S.G.k S.G.r + Cc * ((S.G.r : ℝ) + 1) * nDim S.G.k S.G.r ^ 2 +
          6 * (S.G.r : ℝ) * ((B.opOrder Θ : ℝ) + 5) + d + 2 * Bg * ((B.opOrder Θ : ℝ) + 5)) Bg F →
        (∀ g ∈ B.GV S.G.k S.G.r, F g ≠ 0 → η ≤ GfP S T v g) →
      ∀ (U : Set ℝ) (J : GFn S v), IsOpen U → J ∈ smoothFormsPositiveCone S T v →
        (∀ x ∈ MA.Qset (D.parOf S v).r (D.parOf S v).TT, GfP S T v (B.gq (T v).base x) ∈ U →
          J (B.gq (T v).base x) = B.JF (T v).base F (B.gq (T v).base x)) →
        ∀ x ∈ MA.Qset (D.parOf S v).r (D.parOf S v).TT, GfP S T v (B.gq (T v).base x) ∈ U →
          B.opApply Θ J (B.gq (T v).base x) = B.JF (T v).base (B.opApply Θ F) (B.gq (T v).base x) ∧
          B.opAdj Θ J (B.gq (T v).base x) = B.JF (T v).base (B.opAdj Θ F) (B.gq (T v).base x)
def GAPair : Prop :=
  ∀ (Cc : ℝ) (E : Type) [Field E] [NumberField E] [IsCMField E] (Wp Wq : InfinitePlace E → Type)
    [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
    [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
    [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
    (S : C.HidaSetting E Wp Wq) (T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v)))
    (f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (χ : ℝ → ℝ)
    (ν' : Fin S.f → Fin (2 * S.G.r + S.G.k + 1) → ℂ) (m₀ : Fin S.f → B.Mat S.G.k S.G.r)
    (top : ∀ v : Fin S.f, (B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) → List C.Letter → C.LPt → C.LPt → ℂ)
    (A₀ : ℝ),
    BuiltOW Cc S T f χ ν' m₀ top A₀ →
    ∀ v (e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))), IsFrame S T v e →
    ∀ X Y F F' : GFn S v, X ∈ smoothFormsPositiveCone S T v → Y ∈ smoothFormsPositiveCone S T v →
      B.InCC (B.AB S.G.k S.G.r) 5 F → B.InCC (B.AB S.G.k S.G.r) 5 F' →
      (∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure (MA.E (D.parOf S v).r)),
        x ∈ MA.Qset (D.parOf S v).r (D.parOf S v).TT →
          X (B.gq (T v).base x) = B.JF (T v).base F (B.gq (T v).base x) ∧
          (X (B.gq (T v).base x) ≠ 0 → Y (B.gq (T v).base x) = B.JF (T v).base F' (B.gq (T v).base x))) →
      MA.ipA (D.parOf S v) (trJ S T v e X) (trJ S T v e Y) = B.beta (T v).base F F'
section zero
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end zero
end
end Formalism.FourierDecayAlt.P.CutMP.JA.GA


