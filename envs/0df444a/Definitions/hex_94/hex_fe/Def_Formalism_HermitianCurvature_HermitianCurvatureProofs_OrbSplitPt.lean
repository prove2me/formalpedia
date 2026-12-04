-- Prove2me | Definitions.hex_94.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbSplitPt
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbSplitPt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T18:03:33.038256+00:00
-- url     : https://prove2.me/theorems/94fe1c2f-1917-5a92-854c-76ad0a84565c
-- title:
--   Orb Split Pt
-- statement:
--   Definitions and structural lemmas for Orb Split Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbSplitPt.lean

import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_a6.hex_b3.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_fub
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
noncomputable section
namespace Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section dom
end dom
section fub
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def lint (Bs : B.RealPlaceData k r Wp Wq) (γ : B.Mat k r) (θL : Mt k r × Mt k r → ℝ) (F : B.Mat k r → (Wq →L[ℂ] Wp))
    (x : Mt k r × Mt k r) : Wq →L[ℂ] Wp :=
  (((θL x : ℝ) : ℂ) * psi k r Bs.z cStd (Matrix.of x.2)) •
    (Bs.π (Matrix.of x.1)).comp (PBG.Kr Bs F ((Matrix.of x.1)⁻¹ * (Matrix.of x.2)⁻¹ * γ))
def rint (Bs : B.RealPlaceData k r Wp Wq) (F : B.Mat k r → (Wq →L[ℂ] Wp)) (x : B.Mat k r) (y : Mt k r × Mt k r) :
    Wq →L[ℂ] Wp :=
  star (psi k r Bs.z' cStd (Matrix.of y.2)) • (F (x * Matrix.of y.2 * Matrix.of y.1)).comp (Bs.π' (Matrix.of y.1)⁻¹)
end fub
section inner
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end inner
end Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral


