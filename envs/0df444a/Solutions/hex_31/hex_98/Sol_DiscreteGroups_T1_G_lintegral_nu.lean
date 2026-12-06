-- Prove2me | solution 1 for DiscreteGroups.T1.G.lintegral_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:43:21.672122+00:00
-- url     : https://prove2.me/submissions/db498ceb-7a0d-4d47-b504-5f5e6e63b261

import Definitions.hex_c7.hex_db.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosU
import Definitions.hex_71.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosT
import Theorems.hex_7d.hex_d1.Thm_DiscreteGroups_T1_G_mp_eH
import Theorems.hex_20.hex_0d.Thm_DiscreteGroups_T1_G_isFundamentalDomain_pre
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] borelSpace_H
namespace DiscreteGroups.T1.G
theorem _root_.solution (D : Dom E n 0) (Φ : GA E n → ℝ≥0∞) (hΦ : ∀ γ ∈ (ratGL E n).range, ∀ g, Φ (γ * g) = Φ g) :
    ∫⁻ x, Φ x.1 ∂D.ν = ∫⁻ g in stdDom (ratGL E n).range, Φ g ∂muG D := by
  let eM : GA E n ≃ᵐ H E n 0 := (eH (E := E) (n := n)).toHomeomorph.toMeasurableEquiv
  have hm : (muG D).map eM = D.μ := (mp_eH D).map_eq
  rw [Dom.ν, ← hm, eM.restrict_map, lintegral_map_equiv]
  refine (isFundamentalDomain_pre D).setLIntegral_eq (isFundamentalDomain_stdDom _ _) (fun g => Φ g) fun γ g => ?_
  rw [Subgroup.smul_def, smul_eq_mul]
  exact hΦ γ γ.2 g
end DiscreteGroups.T1.G
