-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ProjPotMassEq_proof_284dc7daf9fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:24.626995+00:00
-- url     : https://prove2.me/submissions/194de997-01b5-4287-9029-b9477c167e94

import Mathlib
import Definitions.hex_c0.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PProjPotMassEqGen
import Definitions.hex_fd.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PProjPotMassEq
import Theorems.hex_d1.hex_52.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjPotMassEq_projPot_eq_9342cb7a07b6
import Theorems.hex_c2.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjPotMassEq_isPotential_multiprojPot_8c77fb2c6d01
import Theorems.hex_bd.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjPotMassEq_smooth_uFun_509cc27a5950
import Theorems.hex_96.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjPotMassEq_locDens_congr_germ_937c8719d207
import Theorems.hex_af.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjPotMassEq_massIndep_clopen_929448047c99
import Theorems.hex_d4.hex_62.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjRegular_lift_analyticAt_64b6a8ed765d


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
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
open scoped ContDiff
open GroundTheory.Heights₂.Heights.Targets.ProjPotMassEq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)}
  {n : ℕ} {R : AnLogRes P J (n + 1)}
namespace GroundTheory.Heights₂.Heights.Targets.ProjPotMassEq
theorem _root_.solution : ProjPotMassEq.Statement := by
  intro K _ ι _ P J n R Ψ V BV hH hV hΨ C hC
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV.isCompact
  refine massIndep_clopen BV (isPotential_multiprojPot hH) (projPot R Ψ V) (uFun R Ψ V)
    (smooth_uFun Ψ hH hΨ) hC fun j t ht _ => locDens_congr_germ BV _ _ j t ?_
  have hxs : (BV.chart j).symm t ∈ (BV.chart j).source := (BV.chart j).map_target ht
  have hU := (ProjRegular.lift_analyticAt hH ((BV.chart j).symm t) hxs).2
  rw [(BV.chart j).right_inv ht] at hU
  filter_upwards [hU] with t' ht'
  exact projPot_eq Ψ _ _ ht' (hΨ _ ((BV.chart j).symm t').2)
end GroundTheory.Heights₂.Heights.Targets.ProjPotMassEq
