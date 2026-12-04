-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.secRestL_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:30:28.702916+00:00
-- url     : https://prove2.me/submissions/d8ff8d0f-8fab-4e58-835b-2df5466cca7c

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_5a.hex_c1.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_secRest_of
import Theorems.hex_4d.hex_25.Thm_Formalism_MainNotions_N_T2_litGoodO
import Theorems.hex_70.hex_5d.Thm_Formalism_MainNotions_UnusedSlot80_ring_condition_uniformizer_polynomial
import Theorems.hex_91.hex_3f.Thm_Formalism_MainNotions_WachCoordinates_Br_valRing_rec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.UnivC
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hAdm : AdmUnivA D HW F Cm) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F)
    (hH : Formalism.MainNotions.LiftingTheory.ConclusionH D HW F) (hKW : KillWinL D HW) : SecRestL D HW := by
  intro l _ K LL hG hA h5 _
  obtain ⟨⟨hdom, hdvr, hfrac⟩, -⟩ := Formalism.MainNotions.N.T2.litGoodO l LL
  have hR := ring_condition_uniformizer_polynomial D HW F h9 l K LL hA
  exact UnivF.secRest_of _ (IsFractionRing.injective _ _) (Formalism.MainNotions.WachCoordinates.Br.valRing_rec (D.loc l) LL).2.1
    (hAdm.2.2.2 l K LL hG hA h5).1 hR (h9 l K 1 LL hG) (hH l K 1 LL hG) (hKW l K LL hG hA h5)
end Formalism.MainNotions.UnusedSlot80
