-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_PushForwardOpen_pushforwardOpen_projLine_8251279a7134
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:24:01.788811+00:00
-- url     : https://prove2.me/submissions/23038451-b5cc-4512-be3d-94c89abf8b7b

import Mathlib
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_93.hex_ab.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_KerEqBotOfCoord
import Definitions.hex_52.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsPushForwardOpen
import Definitions.hex_41.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegular
import Definitions.hex_27.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegularFibre
import Definitions.hex_2b.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsProjRegularDens
import Definitions.hex_a2.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_DivPushResSideInhabitants
import Theorems.hex_63.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Targets_PushForwardOpen_hyps_inhabited_7418cd2b398c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
namespace GroundTheory.Heights₂.Heights.Targets
namespace PushForwardOpen
theorem _root_.solution (h : PushForwardOpen.Statement) :
    mInt p1 (fun _ : Fin 1 => fsPot) (fun _ => (1 : ℝ)) =
      ∫ y, ∑ᶠ x ∈ PushForwardOpen.projLineAffineCoordinate ⁻¹' {y} ∩ PushForwardOpen.finitePlane,
        (fun _ : OnePoint ℂ => (1 : ℝ)) x * pushDens p1 (fun _ : Fin 1 => fsPot)
          PushForwardOpen.projLineAffineCoordinate x := by
  obtain ⟨hΦ, hO, hq, hd, hf, hg⟩ := PushForwardOpen.hyps_inhabited
  exact (h p1 _ hΦ PushForwardOpen.projLineAffineCoordinate _ hO hq hd hf _ hg).2
end PushForwardOpen
end GroundTheory.Heights₂.Heights.Targets
