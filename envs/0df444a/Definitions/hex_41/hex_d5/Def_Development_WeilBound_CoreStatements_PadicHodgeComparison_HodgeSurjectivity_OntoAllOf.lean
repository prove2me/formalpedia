-- Prove2me | Definitions.hex_41.hex_d5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_OntoAllOf
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_OntoAllOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T21:01:07.119176+00:00
-- url     : https://prove2.me/theorems/41d55cf8-f085-5821-b659-f8f7f8b39e62
-- title:
--   Onto All Of
-- statement:
--   Definitions and structural lemmas for Onto All Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/OntoAllOf.lean

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace CrystallineSemistableComparison.Onto
structure Parts : Prop where
  mv : MVBij
  surj : OneSurj
  cov : CovDesc
  site : SiteLaws
  on : OnIso
  zar : ZarAbs
  aff : AffOm
  nat : OmNat
  laws : FormLaws
  dw : DWedge
  dl : DLog
  kun : OmKun
  fc : FormCup
  c1 : FirstChernCoboundary
  div : DivCover
  chart : ChartLaws
  bij : ChartBij
  iso : IsoBij
  cup : CupLaws
  zarRel : ZarRelOf
  affRel : AffRelOf
  lift : RelLiftOf
  inj : RelInjOf
  cone : ConeKillOf
  kill : RelKillOf
  kunAff : KunAffOf
  slant : SlantOf
  killOf : KillOf3
  onto : OntoOf3
  low : OntoLow
  retr : Retract
end CrystallineSemistableComparison.Onto


