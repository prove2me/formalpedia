-- Prove2me | solution 1 for Formalism.MainNotions.DeltaInvariantLattices.herr_prop_two_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:15:59.222301+00:00
-- url     : https://prove2.me/submissions/5f0062ad-5454-4202-b0ec-0a35780c87ac

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations PowerSeries Module TensorProduct
namespace Formalism.MainNotions.DeltaInvariantLattices
theorem _root_.solution (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : prop2 D HW F ↔ Pr2a D HW F ∧ Pr2b D HW F ∧ Pr2c D HW F ∧ Pr2d D HW F := by
  unfold prop2 prop2L Prop2W Pr2a Pr2b Pr2c Pr2d p2aL p2bL p2cL p2dL
  constructor
  · intro h
    exact ⟨fun l _ K s LL hg => (h l K s LL hg).1,
      fun l _ K s LL hg => (h l K s LL hg).2.1,
      fun l _ K s LL hg => (h l K s LL hg).2.2.1,
      fun l _ K s LL hg => (h l K s LL hg).2.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩ l _ K s LL hg
    exact ⟨h1 l K s LL hg, h2 l K s LL hg, h3 l K s LL hg, h4 l K s LL hg⟩
end Formalism.MainNotions.DeltaInvariantLattices
