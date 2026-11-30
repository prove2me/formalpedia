-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.levelStatement_of_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:09:32.666442+00:00
-- url     : https://prove2.me/submissions/e4dac7a9-71ea-481a-b742-2a6d0c895b0b

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_68.hex_f8.Thm_Formalism_MainNotions_StandardLattice_levelPartB_holds
import Theorems.hex_1b.hex_70.Thm_Formalism_MainNotions_StandardLattice_levelPartE_holds
import Theorems.hex_99.hex_96.Thm_Formalism_MainNotions_StandardLattice_hostDegree_of_finrank
import Theorems.hex_7b.hex_59.Thm_Formalism_MainNotions_StandardLattice_levelDimension_of_admissible
import Theorems.hex_c7.hex_cb.Thm_Formalism_MainNotions_StandardLattice_levelRowCard_holds
import Theorems.hex_04.hex_1d.Thm_Formalism_MainNotions_StandardLattice_lastLine_of_massAndDegree
import Theorems.hex_f4.hex_1c.Thm_Formalism_MainNotions_StandardLattice_level_rank_of_trivial_stabilisers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (Lv : LevelData D) (C3 : ℝ)
    (hfin : Module.finrank ℚ D.host.E = 2 * D.R.f)
    (hp : Conclusion4p D Lv) (hn : ClassNumberFormula₂ D Lv) (hg : OrthonormalLatticeRankK D) : ThetaChernBoundOfLastLine D Lv C3 := by
  intro h2 h3 h17
  have hd := levelDimension_of_admissible D Lv h17 hp
  exact ⟨levelRowCard_holds D, levelPartB_holds D, hostDegree_of_finrank D hfin, hp, hd, levelPartE_holds D, hn, level_rank_of_trivial_stabilisers D Lv hd hn, hg,
    lastLine_of_massAndDegree D C3 h2.2.1 h3⟩
end Formalism.MainNotions.StandardLattice
