-- Prove2me | Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
-- name    : Formalism_AdmissibleDesigns_SelfGood
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:36:18.572313+00:00
-- url     : https://prove2.me/theorems/fe93d455-95b7-58c7-9018-44585f804f8d
-- title:
--   Self Good
-- statement:
--   Definitions and structural lemmas for Self Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/SelfGood.lean

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions
namespace Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.N
def SelfGood {D : D7} (i : D.nd.Loc) : Prop :=
  ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)),
    (TruncatedSeriesCountingIdentities.CoefExt.self i w hw).IsGood
end Formalism.MainNotions.N.K
end


