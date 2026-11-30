-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_proof_e65ad1f16803
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:47:06.820256+00:00
-- url     : https://prove2.me/submissions/42b79311-fcc4-4a09-9e59-79b0f5f629c9

import Mathlib
import Definitions.hex_72.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionDegree
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_9c.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionPotentials
import Definitions.hex_f6.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridge
import Definitions.hex_36.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFSMass
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_cf.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionDegree
import Theorems.hex_c0.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_mass_eq_691877d1a6fc
import Theorems.hex_6c.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionDegree_mass_pullFS_67bc6fcaba8a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M Filter Topology
open scoped ContDiff
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ResolutionDegree
theorem _root_.solution (hPF : PullFSExtension.Statement) (hPM : ProjFSMass.Statement) :
    ResolutionDegree.Statement := by
  intro D Ω _ _ κ _ d e m hfr hm
  obtain ⟨m₀, h₀, -, -, hFS⟩ := hPF D Ω κ d.x e hfr
  rw [ResolutionDegree.mass_eq d h₀ hm]
  exact ResolutionDegree.mass_pullFS hPM d hfr h₀ hFS
end ResolutionDegree
end GroundTheory.Heights₂.Heights.HilbertSamuel
