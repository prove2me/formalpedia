-- Prove2me | solution 1 for CrystallineSemistableComparison.factsC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T01:42:56.901776+00:00
-- url     : https://prove2.me/submissions/d39582e9-0f50-48b0-b445-dcbdfbe1c179

import Mathlib
import Definitions.hex_aa.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_StmtPhi
import Definitions.hex_f5.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrBase
import Definitions.hex_47.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_Imports
import Definitions.hex_aa.hex_83.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_FcIsUnitSub
import Theorems.hex_13.hex_fc.Thm_P2M_CrystallineSemistableComparison_fc___c_975846c5912a
import Theorems.hex_07.hex_21.Thm_CrystallineSemistableComparison_fc_range
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_76.hex_8c.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_def
import Theorems.hex_7a.hex_48.Thm_GroundTheory_PAdicHodge_ACris_phi_algebraMap
import Theorems.hex_e5.hex_35.Thm_GroundTheory_PAdicHodge_ACris_phi_gal_smul
import Theorems.hex_e4.hex_c4.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_def
import Theorems.hex_83.hex_34.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat__B_139dece495e2
import Theorems.hex_5f.hex_ec.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat__B_5120b5ecd0b0
import Theorems.hex_a7.hex_36.Thm_P2M_Formalism_Per6_Loc2_map_mk__be6840e1db8c
import Theorems.hex_97.hex_30.Thm_period_ring_base_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison
theorem _root_.solution : BcrisPeriodFacts := fun l _ K r => by
  have hb := period_ring_base.base l
  refine ⟨⟨fun a => fc_ι_c a, fun z => hb.ι_q z, hb.ι_inj, Loc2.isUnit_right _ _,
      ?_, fun z => hb.φ_q z, ?_, ?_, fun g z => hb.σ_q g.1 z, ?_⟩, fc_range⟩
  · intro a
    show φB l (cB l a) = cB l (ACris.phi ℂ_[l] l a)
    exact Loc2.map_mk₀ _ _ _ _ _ a
  · intro z
    show ACris.phi ℂ_[l] l (algebraMap (AInf ℂ_[l] l) (ACris.ACris ℂ_[l] l)
      (IsPerfectoidField.padicIntToWitt l z)) =
      algebraMap (AInf ℂ_[l] l) (ACris.ACris ℂ_[l] l) (IsPerfectoidField.padicIntToWitt l z)
    rw [ACris.phi_algebraMap, ACris.frobenius_padicIntToWitt]
  · intro g a
    show Formalism.Per6.σB g.1 (cB l a) = cB l (ACris.galCris (IntermediateField.fixingSubgroupEquiv K g) a)
    exact Loc2.map_mk₀ _ _ _ _ _ a
  · intro g a
    show ACris.phi ℂ_[l] l (ACris.galCris (IntermediateField.fixingSubgroupEquiv K g) a) =
      ACris.galCris (IntermediateField.fixingSubgroupEquiv K g) (ACris.phi ℂ_[l] l a)
    rw [← ACris.gal_smul_def, ← ACris.gal_smul_def, ACris.phi_gal_smul]
end CrystallineSemistableComparison
