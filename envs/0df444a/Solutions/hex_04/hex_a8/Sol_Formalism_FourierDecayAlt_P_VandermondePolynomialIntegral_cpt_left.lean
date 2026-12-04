-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.cpt_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:30:50.268254+00:00
-- url     : https://prove2.me/submissions/482c5efa-df75-4624-8db2-eadde975677e

import Definitions.hex_5e.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixRightTranslate
import Definitions.hex_e9.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VecVSplit
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_b0.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingCompactSupport
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_ab.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CharacterStabilizerEqOne
import Theorems.hex_2d.hex_41.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_inSS_pL
import Theorems.hex_4f.hex_4a.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_sgs_pL
import Theorems.hex_4d.hex_88.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_contDiff_lmul
import Theorems.hex_b1.hex_9f.Thm_Formalism_FourierDecayAlt_P_B6_gN_mul_le
import Theorems.hex_d8.hex_ca.Thm_Formalism_FourierDecayAlt_P_B6_gN_nonneg
import Theorems.hex_1c.hex_52.Thm_Formalism_FourierDecayAlt_P_B7_sgs_mem
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_fc.hex_eb.Thm_Formalism_FourierDecayAlt_P_JCx1_needs_gf_sgs
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_67.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B6
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_f1.hex_b6.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_gN_mul_le
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_d2.hex_52.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_gN_nonneg
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_6f.hex_c5.Thm_PI_PolynomialProperness_GN_gN_mul_le
import Theorems.hex_e0.hex_4e.Thm_PI_PolynomialProperness_GN_gN_nonneg
import Theorems.hex_2b.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_XI_gN_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
theorem _root_.solution (Bs : B.RealPlaceData k r Wp Wq) {G : B.Mat k r → (Wq →L[ℂ] Wp)} (hG : KB.CptCoef Bs G)
    {x : Mt k r × Mt k r}
    (hx : (Matrix.of x.1 : B.Mat k r) ∈ UWset k r Bs.z ∧ (Matrix.of x.2 : B.Mat k r) ∈ Formalism.QuantumDeterminants.Nset k r) :
    KB.CptCoef Bs (fun g => G ((Matrix.of x.1 : B.Mat k r)⁻¹ * (Matrix.of x.2 : B.Mat k r)⁻¹ * g)) := by
  set σ : B.Mat k r := (Matrix.of x.1 : B.Mat k r)⁻¹ * (Matrix.of x.2 : B.Mat k r)⁻¹ with hσ
  have hp := inSS_pL Bs hx
  have hmem : ∀ g ∈ B.GV k r, σ * g ∈ B.GV k r := fun g hg => by
    have := Formalism.FourierDecayAlt.P.B7.sgs_mem Bs hp hg
    rwa [sgs_pL] at this
  have hgf : ∀ g, Gf k r Bs.z Bs.z' (σ * g) = Gf k r Bs.z Bs.z' g := fun g => by
    have := Formalism.FourierDecayAlt.P.JCx1.needs.gf_sgs Bs hp g
    rwa [sgs_pL] at this
  obtain ⟨hs, ⟨R, hR⟩, ⟨ε, hε, hGf⟩⟩ := hG
  refine ⟨fun g₀ hg₀ => ?_, ⟨B.gN (Matrix.of x.2 : B.Mat k r) * B.gN (Matrix.of x.1 : B.Mat k r) * max R 0,
    fun g hg hne => ?_⟩, ⟨ε, hε, fun g hg hne => ?_⟩⟩
  · obtain ⟨U, f', hU, hgU, hf', hfe⟩ := hs (σ * g₀) (hmem g₀ hg₀)
    have hc : Continuous (fun g : B.Mat k r => σ * g) := (contDiff_lmul σ).continuous
    refine ⟨(fun g => σ * g) ⁻¹' U, fun g => f' (σ * g), hU.preimage hc, hgU, ?_, fun g hg hgG => hfe _ hg (hmem g hgG)⟩
    exact hf'.comp (contDiff_lmul σ).contDiffOn (fun g hg => hg)
  · have h1 := hR _ (hmem g hg) hne
    have hu1 : IsUnit (Matrix.of x.1 : B.Mat k r).det := Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hx.1.1
    have hu2 : IsUnit (Matrix.of x.2 : B.Mat k r).det := Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hx.2.1
    have e : g = (Matrix.of x.2 : B.Mat k r) * (Matrix.of x.1 : B.Mat k r) * (σ * g) := by
      rw [hσ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Matrix.of x.2 : B.Mat k r),
        Matrix.mul_nonsing_inv _ hu1, Matrix.mul_one, Matrix.mul_nonsing_inv _ hu2, Matrix.one_mul]
    calc B.gN g = B.gN ((Matrix.of x.2 : B.Mat k r) * (Matrix.of x.1 : B.Mat k r) * (σ * g)) := by rw [← e]
      _ ≤ B.gN ((Matrix.of x.2 : B.Mat k r) * (Matrix.of x.1 : B.Mat k r)) * B.gN (σ * g) :=
          Formalism.FourierDecayAlt.P.B6.gN_mul_le _ _
      _ ≤ (B.gN (Matrix.of x.2 : B.Mat k r) * B.gN (Matrix.of x.1 : B.Mat k r)) * max R 0 :=
          mul_le_mul (Formalism.FourierDecayAlt.P.B6.gN_mul_le _ _) (h1.trans (le_max_left _ _)) (Formalism.FourierDecayAlt.P.B6.gN_nonneg _)
            (mul_nonneg (Formalism.FourierDecayAlt.P.B6.gN_nonneg _) (Formalism.FourierDecayAlt.P.B6.gN_nonneg _))
  · have := hGf _ (hmem g hg) hne
    rwa [hgf] at this
end Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
