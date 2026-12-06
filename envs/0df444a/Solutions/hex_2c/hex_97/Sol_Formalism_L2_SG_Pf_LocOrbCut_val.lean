-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbCut.val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:44:00.402607+00:00
-- url     : https://prove2.me/submissions/d9b12ace-d15b-401f-ad34-4789adab8715

import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Definitions.hex_32.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbVal
import Theorems.hex_d5.hex_8f.Thm_Formalism_L2_SG_Pf_LocOrbCut_phase_eq
import Theorems.hex_47.hex_d0.Thm_Formalism_L2_SG_Pf_LocOrbCut_nIso_orb
import Theorems.hex_eb.hex_bf.Thm_Formalism_FourierDecayAlt_P_A5x6_pt_det_isUnit
import Theorems.hex_fb.hex_5b.Thm_Formalism_L2_SG_Pf_LocModel_uLow_det
import Theorems.hex_8f.hex_e2.Thm_Formalism_L2_SG_Pf_LocModel_uUp_det
import Theorems.hex_28.hex_45.Thm_Formalism_L2_SG_Pf_LocOrbCut_int_of_mem
import Theorems.hex_47.hex_0b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_det_eq
import Theorems.hex_d3.hex_e7.Thm_Formalism_MainNotions_LocalOrbitGerms_Cls_bbIntegrand_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbCut
open MeasureTheory Formalism.MainNotions.S Formalism.L2.SG.Pf.LocOrbSumPf
open Classical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] [IsTopologicalRing E]
namespace Formalism.L2.SG.Pf.LocOrbCut
theorem _root_.solution (M : Loc.Model F E) (hOK : M.OK) {m : ℕ} (a : Loc.Pt E (m + 1)) (c : M.Cls m) : IntegrandConstantOnOrbit M a c := by
  intro q xy hI hmem
  obtain ⟨l, ρ, hl, hρ, hq⟩ := hmem
  have hIq : ∀ i j, zQ M.R a q i j ∈ M.R := int_of_mem M hI ⟨l, ρ, hl, hρ, hq⟩
  have hdq : IsUnit (zQ M.R a q).det := Formalism.MainNotions.LocalOrbitGerms.Cls.isUnit_det_sub a _
  have hI' : ∀ i j, (Loc.uLow xy.1 * a.mat * Loc.uUp a xy.2) i j ∈ M.R := hI
  have hdz : IsUnit (Loc.uLow xy.1 * a.mat * Loc.uUp a xy.2).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Formalism.L2.SG.Pf.LocModel.uLow_det, Formalism.L2.SG.Pf.LocModel.uUp_det, one_mul,
      mul_one, Formalism.MainNotions.LocalModelPeriodLattices.det_eq]
    exact Formalism.FourierDecayAlt.P.A5x6.pt_det_isUnit _
  rw [Formalism.MainNotions.LocalOrbitGerms.Cls.bbIntegrand_eq]
  unfold valQ Formalism.MainNotions.LocalOrbitGerms.Cls.GG
  rw [dif_pos ⟨hIq, hdq⟩, dif_pos ⟨hI', hdz⟩, phase_eq M hOK a q xy l ρ hl hρ hq,
    nIso_orb M l ρ hl hρ hq hIq hdq hI' hdz]
  rfl
end Formalism.L2.SG.Pf.LocOrbCut
