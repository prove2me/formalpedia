-- Prove2me | Definitions.hex_6b.hex_1f.Def_Formalism_SharpRestriction_SmoothDesignExistence_ClosedLinkSOfClosedPeriodAndFiltration
-- name    : Formalism_SharpRestriction_SmoothDesignExistence_ClosedLinkSOfClosedPeriodAndFiltration
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:57:06.203315+00:00
-- url     : https://prove2.me/theorems/6b1fd828-5e6b-5688-8648-6da36ef17080
-- title:
--   Closed Link SOf Closed Period And Filtration
-- statement:
--   Definitions and structural lemmas for Closed Link SOf Closed Period And Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/ClosedLinkSOfClosedPeriodAndFiltration.lean

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_0d.hex_3a.Def_Formalism_SharpRestriction_SmoothDesignExistence_PlaceDegreeData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Pk
open Formalism.BasicNotions
structure FamS (𝒞 : FamClass) (C0 : ℝ) (ca : List ℝ → AdmissibleBoundsFromSource.AdmC) : Prop where
  caOk : ∀ {eps : ℝ} (Fm : FamP eps), (ca Fm.cOut).Ok (Fm.CYL + 1)
  resid : Closed 𝒞 fun Fm _ => S.ResidEv Fm
  rowsTie : Closed 𝒞 fun Fm _ => ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, ∃ X, PlaceDegreeData.RowsTie (Fm.D x i) X

  p76 : Closed 𝒞 fun Fm _ => AdmissibleBoundsFromSource.PeriodFamilyStatement Fm (S.gcOf Fm C0) (ca Fm.cOut)
  familyClosedAdmissibleFirst : Closed 𝒞 fun Fm _ => AdmissibleBoundsFromSource.admF1 Fm (S.gcOf Fm C0)
  familyClosedAdmissibleSecond : Closed 𝒞 fun Fm _ => AdmissibleBoundsFromSource.admF2 Fm (S.gcOf Fm C0)
  familyClosedAdmissibleThird : Closed 𝒞 fun Fm _ => AdmissibleBoundsFromSource.admF3 Fm (S.gcOf Fm C0)
  familyClosedAdmissibleFourth : Closed 𝒞 fun Fm _ => AdmissibleBoundsFromSource.admF4 Fm (S.gcOf Fm C0)
  familyClosedAdmissibleFifth : Closed 𝒞 fun Fm _ => AdmissibleBoundsFromSource.admF5 Fm (S.gcOf Fm C0)
  familyClosedAdmissibleSixth : Closed 𝒞 fun Fm _ => AdmissibleBoundsFromSource.admF6 Fm (S.gcOf Fm C0) (ca Fm.cOut).A5 (ca Fm.cOut).cL
  familyClosedAdmissibleSeventh : Closed 𝒞 fun Fm _ => AdmissibleBoundsFromSource.admF7 Fm (S.gcOf Fm C0) (ca Fm.cOut).cN (ca Fm.cOut).CN
  familyClosedAdmissibleEighth : Closed 𝒞 fun Fm _ => AdmissibleBoundsFromSource.admF8 Fm (S.gcOf Fm C0) (ca Fm.cOut).CE
  familyClosedAdmissibleNinth : Closed 𝒞 fun Fm _ => AdmissibleBoundsFromSource.admF9 Fm (S.gcOf Fm C0) (ca Fm.cOut).CA (ca Fm.cOut).CA' (ca Fm.cOut).Ce
  familyClosedAdmissibleEleventh : Closed 𝒞 fun Fm _ => AdmissibleBoundsFromSource.FamilyWeylAndVandermonde Fm (S.gcOf Fm C0) (ca Fm.cOut).ep0 (ca Fm.cOut).CV
  familyClosedAdmissibleThirteenth : Closed 𝒞 fun Fm _ => AdmissibleBoundsFromSource.FamilyThirteenthHypothesis Fm (S.gcOf Fm C0) (ca Fm.cOut).C1 (ca Fm.cOut).C2 (ca Fm.cOut).c5
    (ca Fm.cOut).CA
  familyClosedAdmissibleFourteenth : Closed 𝒞 fun Fm _ => AdmissibleBoundsFromSource.FamilyFourteenthHypothesis Fm (S.gcOf Fm C0)
  familyClosedAdmissibleFifteenth : Closed 𝒞 fun Fm _ => AdmissibleBoundsFromSource.FamilyFifteenthHypothesis Fm (S.gcOf Fm C0)
end Formalism.MainNotions.Pk
end


