-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.locA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:47:02.660883+00:00
-- url     : https://prove2.me/submissions/b5b59876-b4a6-42b3-af65-867d5ebdd8cc

import Definitions.hex_22.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_WbPartOfInWb
import Definitions.hex_93.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GramSchmidtFramesLocal
import Theorems.hex_68.hex_66.Thm_PI_UnitaryGroupMassFormula_GsFr_locA_point
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_64.hex_22.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_mul
import Theorems.hex_34.hex_9b.Thm_PI_UnitaryGroupMassFormula_GsFr_det_ne_of_G
import Theorems.hex_33.hex_a2.Thm_PI_UnitaryGroupMassFormula_GsFr_omW_ne
import Theorems.hex_d0.hex_cf.Thm_PI_UnitaryGroupMassFormula_GsFr_posV
import Theorems.hex_f4.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_prW_mem
import Theorems.hex_71.hex_f6.Thm_PI_UnitaryGroupMassFormula_GsFr_s_Am
import Theorems.hex_13.hex_25.Thm_PI_UnitaryGroupMassFormula_GsFr_s_Zhat
import Theorems.hex_3f.hex_d6.Thm_PI_UnitaryGroupMassFormula_GsFr_s_ct
import Theorems.hex_b2.hex_f7.Thm_PI_UnitaryGroupMassFormula_GsFr_s_det
import Theorems.hex_3c.hex_1a.Thm_PI_UnitaryGroupMassFormula_GsFr_s_herm
import Theorems.hex_2f.hex_a4.Thm_PI_UnitaryGroupMassFormula_GsFr_s_mmul
import Theorems.hex_19.hex_2c.Thm_PI_UnitaryGroupMassFormula_GsFr_s_omW
import Theorems.hex_de.hex_dc.Thm_PI_UnitaryGroupMassFormula_GsFr_s_re
import Theorems.hex_a0.hex_5d.Thm_PI_UnitaryGroupMassFormula_GsFr_uh_mul
import Theorems.hex_70.hex_a3.Thm_PI_UnitaryGroupMassFormula_GsFr_zhat_UW
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution : LocA := by
  intro k r z z' hk hr hz hz' D0 g₀ hg₀ hG₀ O bf hO hg₀O hbf hbP
  have Wz := Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z
  have hY : Sm (fun g => g * bf g) O := s_mmul contDiffOn_id hbf
  have hGr : ∀ (g β : B.Mat k r), β ∈ UWset k r z' → Gf k r z z' (g * β) = Gf k r z z' g := by
    intro g β hβ
    have e := zhat_UW Wz.one_mem hβ g
    rw [one_mul] at e
    unfold Gf Dmin; rw [e]
  let fd : B.Mat k r → ℂ := fun g => (Zhat k r z z' (g * bf g)).det
  let fn : B.Mat k r → ℝ := fun g => (herm (Hpk k r) (omW k r z z' (g * bf g)) (omW k r z z' (g * bf g))).re
  have cd : ContinuousOn fd O := (s_det (s_Zhat z z' hY)).continuousOn
  have cn : ContinuousOn fn O := (s_re (s_herm _ (s_omW z z' hY) (s_omW z z' hY))).continuousOn
  have hO1 : IsOpen (O ∩ fd ⁻¹' {0}ᶜ) := cd.isOpen_inter_preimage hO isOpen_compl_singleton
  have hO' : IsOpen ((O ∩ fd ⁻¹' {0}ᶜ) ∩ fn ⁻¹' Set.Ioi 0) :=
    (cn.mono Set.inter_subset_left).isOpen_inter_preimage hO1 isOpen_Ioi
  refine ⟨(O ∩ fd ⁻¹' {0}ᶜ) ∩ fn ⁻¹' Set.Ioi 0,
    fun g => Hpk k r * (Am k r z z' D0.nu (g * bf g))ᴴ * Hpk k r, fun g hg => hg.1.1, hO', ?_, ?_, ?_⟩
  · obtain ⟨hb0, -⟩ := hbP g₀ hg₀O hg₀ hG₀
    have hy0 : g₀ * bf g₀ ∈ B.GV k r := uh_mul _ hg₀ hb0.1
    have hG0 : 0 < Gf k r z z' (g₀ * bf g₀) := by rw [hGr _ _ hb0]; exact hG₀
    have hm : omW k r z z' (g₀ * bf g₀) ∈ Wsp k r z := prW_mem hz _
    exact ⟨⟨hg₀O, det_ne_of_G hz hz' hG0⟩, posV hz hm.1 hm.2 (omW_ne hz hz' hy0 hG0)⟩
  · exact s_mmul (s_mmul contDiffOn_const (s_ct (s_Am z z' D0.nu (hY.mono fun g hg => hg.1.1)
      (fun g hg => hg.1.2) (fun g hg => hg.2)))) contDiffOn_const
  · intro g hg hgG hgP
    beta_reduce
    obtain ⟨hbU, t, ht, hom'⟩ := hbP g hg.1.1 hgG hgP
    have hy : g * bf g ∈ B.GV k r := uh_mul _ hgG hbU.1
    have hG : 0 < Gf k r z z' (g * bf g) := by rw [hGr _ _ hbU]; exact hgP
    obtain ⟨h1, h2⟩ := locA_point hz hz' D0 hy hG ht hom'
    exact ⟨h1, by rw [Matrix.mul_assoc]; exact h2⟩
end PI.UnitaryGroupMassFormula.GsFr
