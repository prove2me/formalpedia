-- Prove2me | Definitions.hex_d0.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:46:10.024468+00:00
-- url     : https://prove2.me/theorems/d03a8115-658a-5d77-85e2-942fc6f84bf6
-- title:
--   Level Forms Joint Continuity
-- statement:
--   Definitions and structural lemmas for Level Forms Joint Continuity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelFormsJointContinuity.lean

import Definitions.hex_1c.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmLongContinuousOn
import Definitions.hex_3d.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CcCoefMMono
import Definitions.hex_4e.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermPartsCompactSupport
import Definitions.hex_4e.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormLevLimit
import Definitions.hex_a5.hex_17.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDefectNonneg
import Definitions.hex_eb.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LimitOfModuleForms
import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_23.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCutInside
import Definitions.hex_9c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSettingBis
import Theorems.hex_ac.hex_1b.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_ptSize_append
import Theorems.hex_fc.hex_e2.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptSize_append

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.LastBlockContinuity
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBE NumberField
section setting
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
end setting
section place
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end place
section below
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
theorem hc_app {r i : ℕ} (h0 : C.LPt) (m : ℕ) (hsz : D.ptSize h0 + m = i) (t : ℂ) :
    r - i = r - D.ptSize (h0 ++ [(m, t)]) := by
  rw [Formalism.FourierDecayAlt.P.Dx2.SL.ptSize_append, hsz]
def SlcOK {k r : ℕ} (T : D.LevTower k r Wp Wq) (χ : ℝ → ℝ) (ε : ℝ) (i : ℕ) (hi : i ≤ r) (w : List C.Letter)
    (N : ℕ) (P0 : M.Par) (h0 : C.LPt) (m : ℕ) (hsz : D.ptSize h0 + m = i) (hcf : B.Mat k r → (Wq →L[ℂ] Wp))
    (t0 : ℂ) : Prop :=
  ∃ ε' : ℝ, 0 < ε' ∧ ∀ a : Wd.Ix (Fin w.length), ∃ (δ Kb : ℝ) (Dd : ℂ → ℝ), 0 < δ ∧ Tendsto Dd (𝓝 t0) (𝓝 0) ∧
    ∀ t : ℂ, dist t t0 < δ → t ≠ 0 ∧
      JC.CCCoefM (T.bs i) (P5.Auser P0 N + 1) (P5.mmUser P0 N) ε' (xs T χ ε i hi w (h0 ++ [(m, t)]) (hc_app h0 m hsz t) hcf a) ∧
      B.CCle (P5.Auser P0 N + 1) (P5.mmUser P0 N) (xs T χ ε i hi w (h0 ++ [(m, t)]) (hc_app h0 m hsz t) hcf a) Kb ∧
      JC.CCCoefM (T.bs i) (P5.Auser P0 N + 1) (P5.mmUser P0 N) ε'
        (xs T χ ε i hi w (h0 ++ [(m, t)]) (hc_app h0 m hsz t) hcf a - xs T χ ε i hi w (h0 ++ [(m, t0)]) (hc_app h0 m hsz t0) hcf a) ∧
      B.CCle (P5.Auser P0 N + 1) (P5.mmUser P0 N)
        (xs T χ ε i hi w (h0 ++ [(m, t)]) (hc_app h0 m hsz t) hcf a - xs T χ ε i hi w (h0 ++ [(m, t0)]) (hc_app h0 m hsz t0) hcf a) (Dd t)
end below
section final
end final
end Formalism.FourierDecayAlt.P.LastBlockContinuity


