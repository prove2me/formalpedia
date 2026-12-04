-- Prove2me | Definitions.hex_fa.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GalRulGalRul
-- name    : Development_AbelianVarietyTheory_Definitions_ThetaValues_GalRulGalRul
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:04:57.757139+00:00
-- url     : https://prove2.me/theorems/fa2f358b-c9f7-51b0-a697-afd89787e449
-- title:
--   Gal Rul Gal Rul
-- statement:
--   Definitions and structural lemmas for Gal Rul Gal Rul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/GalRulGalRul.lean

import Mathlib
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_cd.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConjugateSectionValuesSemilinear
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Theorems.hex_99.hex_1b.Thm_GlobalTheory_CoefChangeCompare_evR_map
import Theorems.hex_90.hex_f4.Thm_GlobalTheory_CoefChangeCompare_evR_not
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_CoefChangeCompare_evR_spec
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_CoefChangeCompare_map_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace GlobalTheory.GalTw.Test
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CoefChangeCompare (Natural FromT ValueWD map_trans evR_spec evR_not evR_map)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem fixes_trans {s t : c.F ≃+* c.F} (hs : Fixes c s) (ht : Fixes c t) : Fixes c (s.trans t) :=
  ⟨fun τ a => by rw [RingEquiv.trans_apply, hs.emb τ a, ht.emb τ a],
    fun a => by rw [RingEquiv.trans_apply, hs.base a, ht.base a]⟩
end GlobalTheory.GalTw.Test


