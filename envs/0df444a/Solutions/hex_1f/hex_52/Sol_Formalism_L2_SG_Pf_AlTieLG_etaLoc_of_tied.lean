-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieLG.etaLoc_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:14:10.446507+00:00
-- url     : https://prove2.me/submissions/48a25900-c1b8-47f2-9292-bf78a6dc4dcb

import Mathlib
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieLG
import Theorems.hex_df.hex_65.Thm_Formalism_L2_SG_Pf_AlTieLG_unit_iff_prime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieLG
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.AlTie
  Formalism.L2.SG.Pf.AlTieEta Filter Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.AlTieLG
theorem _root_.solution (hL : Formalism.L2.SG.Pf.LocCP.LocTied D) (p : PlF D) :
    (if ∀ x : (D.s.atP p).Ep, x ≠ 0 → IsUnit x then (-1 : ℝ) else 1) =
      Formalism.HermitianLattices.Ext.L3.etaF D.host.E D.host.F p.asIdeal := by
  have h1 : (∀ x : (D.s.atP p).Ep, x ≠ 0 → IsUnit x) ↔
      (p.asIdeal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E))).IsPrime := by
    rw [← unit_iff_prime p]
    obtain ⟨e⟩ := hL p
    constructor
    · intro h z hz
      have h2 := h (e.eE.symm z) ((map_ne_zero_iff _ e.eE.symm.injective).2 hz)
      have h4 := h2.map e.eE
      erw [RingEquiv.apply_symm_apply] at h4
      exact h4
    · intro h x hx
      have h2 := h (e.eE x) ((map_ne_zero_iff _ e.eE.injective).2 hx)
      have h4 := h2.map e.eE.symm
      erw [RingEquiv.symm_apply_apply] at h4
      exact h4
  unfold Formalism.HermitianLattices.Ext.L3.etaF
  by_cases hp : (p.asIdeal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E))).IsPrime
  · rw [if_pos (h1.2 hp), if_pos hp]
  · rw [if_neg (mt h1.1 hp), if_neg hp]
end Formalism.L2.SG.Pf.AlTieLG
