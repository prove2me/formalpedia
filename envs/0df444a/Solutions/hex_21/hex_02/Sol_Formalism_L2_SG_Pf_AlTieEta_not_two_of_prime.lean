-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieEta.not_two_of_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:06:04.978318+00:00
-- url     : https://prove2.me/submissions/f3061ce9-2aeb-4fc4-9e3f-5494d23b4706

import Mathlib
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieFD
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_4b.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlpBoundHolds
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieEta
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.AlTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.AlTieEta
theorem _root_.solution (𝔭 : Ideal (𝓞 D.host.F)) (h0 : 𝔭 ≠ ⊥)
    (hp : (𝔭.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E))).IsPrime) : ¬ TwoOver 𝔭 := by
  rintro ⟨P, Q, hPQ, hP, hQ, hPc, hQc⟩
  have hI0 : 𝔭.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot h0
  have hmax : (𝔭.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E))).IsMaximal := hp.isMaximal hI0
  have hle : ∀ R : Ideal (𝓞 D.host.E), R.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = 𝔭 →
      𝔭.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) ≤ R :=
    fun R hR => Ideal.map_le_iff_le_comap.2 (le_of_eq hR.symm)
  have e1 := hmax.eq_of_le hP.ne_top (hle P hPc)
  have e2 := hmax.eq_of_le hQ.ne_top (hle Q hQc)
  exact hPQ (e1.symm.trans e2)
end Formalism.L2.SG.Pf.AlTieEta
