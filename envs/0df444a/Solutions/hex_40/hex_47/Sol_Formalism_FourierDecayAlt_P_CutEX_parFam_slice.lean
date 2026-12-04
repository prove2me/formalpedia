-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEX.parFam_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:44:32.805243+00:00
-- url     : https://prove2.me/submissions/ad8ce6fd-5b1e-4f81-a7e3-d736acc519e7

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_6d.hex_2d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXp
import Definitions.hex_ac.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameTransportToLastLevel
import Definitions.hex_3d.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstBasisVectorIsRadialSlice
import Definitions.hex_db.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbRadHeadOf
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_56.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXAsm
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutEX
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k r : ℕ}
    {z z' : Fin (2 * (r - r) + k + 1) → ℂ} {f : (Fin r → Fin r → ℂ) × Mt k (r - r) → E}
    (hf : PBI.ParFam k (r - r) (UT k r z z') f) (Z : Fin r → Fin r → ℂ) (hZ : (Matrix.of Z).det ≠ 0) :
    ∀ g₀ : Q.Mx k (r - r), g₀ ∈ Q.Glev k (r - r) (Fin.last (r - r)) → 0 < Q.GGl k (r - r) z z' g₀ →
      ∃ (U : Set (Q.Mx k (r - r))) (F : Q.Mx k (r - r) → E), IsOpen U ∧ g₀ ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
        ∀ g ∈ U, g ∈ Q.Glev k (r - r) (Fin.last (r - r)) → f (Z, Matrix.of.symm g) = F g := by
  intro g₀ hg₀ hG
  obtain ⟨U', F', hU', hq, hF', hag⟩ := hf (Z, Matrix.of.symm g₀) ⟨hZ, hG⟩ hg₀
  have hc : Continuous fun g : Q.Mx k (r - r) => ((Z, Matrix.of.symm g) : (Fin r → Fin r → ℂ) × Mt k (r - r)) :=
    continuous_const.prodMk continuous_id
  have hcd : ContDiff ℝ ∞ fun g : Q.Mx k (r - r) => ((Z, Matrix.of.symm g) : (Fin r → Fin r → ℂ) × Mt k (r - r)) :=
    contDiff_const.prodMk contDiff_id
  refine ⟨(fun g => ((Z, Matrix.of.symm g) : (Fin r → Fin r → ℂ) × Mt k (r - r))) ⁻¹' U', fun g => F' (Z, Matrix.of.symm g),
    hU'.preimage hc, hq, hF'.comp hcd.contDiffOn (fun g hg => hg), fun g hg hgG => hag _ hg hgG⟩
end Formalism.FourierDecayAlt.P.CutEX
