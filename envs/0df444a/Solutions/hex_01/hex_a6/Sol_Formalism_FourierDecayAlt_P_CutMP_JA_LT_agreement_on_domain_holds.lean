-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.LT.agreement_on_domain_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:05:47.982623+00:00
-- url     : https://prove2.me/submissions/4556997c-499f-4d42-bb48-9a7cdf55e82d

import Definitions.hex_67.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_JA_LocLemmas
import Definitions.hex_e6.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsAgree
import Theorems.hex_e2.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_LT_agree_sgs
import Theorems.hex_53.hex_52.Thm_Formalism_FourierDecayAlt_P5_Rad_glev0
import Theorems.hex_3e.hex_e2.Thm_Formalism_FourierDecayAlt_P5_jf_uEquiv
import Theorems.hex_8c.hex_02.Thm_Formalism_FourierDecayAlt_P_A6x4_psi_one
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_ae.hex_c5.Thm_Formalism_FourierDecayAlt_P_B5_haar_sigmaFinite
import Theorems.hex_ea.hex_ee.Thm_Formalism_FourierDecayAlt_P_B6_haar_sigmaFinite
import Theorems.hex_94.hex_51.Thm_Formalism_FourierDecayAlt_P_BesselCapelliCommutation_psi_one
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_70.hex_ea.Thm_Formalism_FourierDecayAlt_P_BigCellHermitian_gqDom
import Theorems.hex_59.hex_9b.Thm_Formalism_FourierDecayAlt_P_BigCellZetaMinors_dmin_sgs
import Theorems.hex_39.hex_ed.Thm_Formalism_FourierDecayAlt_P_CellSmoothness_glev0
import Theorems.hex_ad.hex_ee.Thm_Formalism_FourierDecayAlt_P_CutMP_jdc_of_om
import Theorems.hex_1b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_glev0
import Theorems.hex_17.hex_fa.Thm_Formalism_FourierDecayAlt_P_Dx1_SN_psi_one
import Theorems.hex_5d.hex_53.Thm_Formalism_FourierDecayAlt_P_JFxB_glev0
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_04.hex_64.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralIdentities_glev0
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_dc.Thm_Formalism_FourierDecayAlt_P_Qx4_glev0
import Theorems.hex_a0.hex_e9.Thm_Formalism_FourierDecayAlt_P_Qx4_psi_one
import Theorems.hex_b1.hex_ad.Thm_Formalism_FourierDecayAlt_P_Qx8_psi_one
import Theorems.hex_b3.hex_dc.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_sigmaFinite
import Theorems.hex_2c.hex_86.Thm_Formalism_FourierDecayAlt_P_WordKeyIdentity_glev0
import Theorems.hex_54.hex_2e.Thm_Formalism_FourierDecayAlt_P_psiOnto_true
import Theorems.hex_a2.hex_cd.Thm_Formalism_QuantumDeterminants_BesselUnipotentEquiv_psi_one
import Theorems.hex_81.hex_b6.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_one
import Theorems.hex_81.hex_3d.Thm_Formalism_QuantumDeterminants_bessel_unipotent_equiv_holds
import Theorems.hex_8d.hex_03.Thm_PI_UnitaryGroupMassFormula_QnFFZero_psi_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.LT
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP.JA.LT
theorem _root_.solution : AgreeOm := by
  intro k r Wp Wq _ _ _ _ _ _ Bs J F U hJ hag g hg hgU
  obtain ⟨p, hp, q, hq, rfl⟩ := Formalism.FourierDecayAlt.P.psiOnto_true k r Wp Wq Bs g hg
  have hgq := Formalism.FourierDecayAlt.P.BigCellHermitian.gqDom Bs hq
  have hGq : Gf k r Bs.z Bs.z' (B.gq Bs q) ∈ U := by
    have e : Gf k r Bs.z Bs.z' (B.sgs p (B.gq Bs q)) = Gf k r Bs.z Bs.z' (B.gq Bs q) := by
      unfold Gf
      rw [Formalism.FourierDecayAlt.P.BigCellZetaMinors.dmin_sgs Bs hp, Formalism.FourierDecayAlt.P.BigCellZetaMinors.dmin_sgs Bs hp]
    rw [← e]; exact hgU
  have hD : ∀ y ∈ JF.Om k r Bs.z Bs.z', y ∈ Q.Glev k r 0 ∩ {g | 0 < Gf k r Bs.z Bs.z' g ∧
      ∀ a : Fin r, Dmin k r Bs.z Bs.z' g ⟨(a : ℕ) + 1, by omega⟩ ≠ 0} := fun y hy =>
    ⟨Formalism.FourierDecayAlt.P.OrbitalIntegralIdentities.glev0 hy.1, Formalism.FourierDecayAlt.P.CutMP.jdc_of_om _ _ hy⟩
  have hNl : ∀ n ∈ Formalism.QuantumDeterminants.Nset k r, n ∈ Q.Nlev k r 0 := fun n hn => ⟨hn, Formalism.FourierDecayAlt.P.OrbitalIntegralIdentities.glev0 hn.1⟩
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bs.haarW
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bs.haarN
  have := Formalism.FourierDecayAlt.P.B5.haar_sigmaFinite Bs.haarW'
  have hN := bessel_unipotent_equiv_holds Wp Wq k r Bs.z Bs.z' cStd Bs.π Bs.π' Bs.μW Bs.μN Bs.μW' F Bs.z_mem Bs.z'_mem
    Bs.haarN.conc (fun n₀ h => Bs.haarN.left n₀ h)
  refine agree_sgs Bs J (B.JF Bs F)
    (fun y hy n hn => hJ.2.1 y (hD y hy) n (hNl n hn))
    (fun y hy n hn => hJ.2.2.1 y (hD y hy) n (hNl n hn))
    (fun y hy h hh h' hh' => hJ.2.2.2 y (hD y hy) h hh h' hh')
    (fun y _ n hn => ?_) (fun y _ n hn => ?_)
    (fun y _ h hh h' hh' => Formalism.FourierDecayAlt.P5.jf_uEquiv Bs F y hh hh')
    hp hgq (hag q hq hGq)
  · have e := hN y n hn 1 WeylGroupFacts.mem_n_one
    rw [Matrix.mul_one, Formalism.FourierDecayAlt.P.BesselCapelliCommutation.psi_one Bs.z'_mem, mul_one] at e
    exact e
  · have e := hN y 1 WeylGroupFacts.mem_n_one n hn
    rw [Matrix.one_mul, Formalism.FourierDecayAlt.P.BesselCapelliCommutation.psi_one Bs.z_mem, one_mul] at e
    exact e
end Formalism.FourierDecayAlt.P.CutMP.JA.LT
