-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingBounds.lifting_hyps_of_wach_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:22:42.89943+00:00
-- url     : https://prove2.me/submissions/fdf84e9f-c44f-4d17-adf4-5271daeba498

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingBounds
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
namespace Formalism.MainNotions.CrystallineLiftingBounds
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (h : Formalism.MainNotions.DeltaInvariantLattices.ConclusionL D.loc HW D.locA F Cm) (h17 : adm17 D HW F) (h18 : adm18 D HW F)
    (h19 : adm19 D HW F) (h20 : adm20 D HW F) (h21 : adm21 D HW F) (h22 : adm22 D HW F) (h23 : adm23 D HW F) : admitted D HW F Cm := by
  unfold admitted
  unfold Formalism.MainNotions.DeltaInvariantLattices.ConclusionL at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h17, h18, h19, h20, h21, h22, h23⟩
  all_goals intro l _ K s LL hg
  all_goals obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hc, ⟨ha, hb, hcc, hd⟩, hl⟩ := h l K s LL hg
  · intro T hT
    obtain ⟨a, -, -⟩ := h1
    exact a T hT
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · intro T hT
    obtain ⟨a, -⟩ := h10
    exact a T hT
  · intro T hT
    obtain ⟨-, a, -⟩ := hc T hT
    exact a
  · exact ha
  · exact hb
  · exact hcc
  · exact hd
  · exact hl
end Formalism.MainNotions.CrystallineLiftingBounds
