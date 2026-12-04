-- Prove2me | Definitions.hex_9c.hex_2d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NStageTrivialCharacterCoeffEq
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NStageTrivialCharacterCoeffEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T09:54:43.075456+00:00
-- url     : https://prove2.me/theorems/9c2dfd45-bc4a-5125-b9eb-e9a7b639d931
-- title:
--   NStage Trivial Character Coeff Eq
-- statement:
--   Definitions and structural lemmas for NStage Trivial Character Coeff Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NStageTrivialCharacterCoeffEq.lean

import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_88.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_SignSplitEquivInl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain Formalism.MainNotions.S
structure TwGap (D : D7) where
  ntw : NTw D.R D.host D.what₂ D.LL0 D.nd
  nexp : NExp D.R D.host D.what₂ D.LL0 D.nd ntw
  nth : NTh D.R D.host D.what₂ D.LL0 D.nd ntw nexp
  ntwbr : ∀ (i : ntw.Tw) (w : HeightOneSpectrum (𝓞 D.host.E)), w ∈ placesOver D.host.E (ntw.l i) →
    LocBridge (ntw.l i) D.host.E D.nd.Om (ReciprocityTheory.Gal.Dec (F := D.host.E) (D.nd.plOm.1 w)) (ntw.O0 i)

  ntwbr_ind : ∀ (i : ntw.Tw) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (ntw.l i))
    (x : D.nd.Om), x ∈ D.nd.plOm.1 w ↔ ‖(ntwbr i w hw).j x‖ ≤ 1
  nStage_trivialCharacter_coeff_eq : ∀ g : G0g D.nd, D.what₂.embLL ((nexp.eLL0 g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g
  cover : NTw.TwCover ntw
def withTw (D : D7) (W : TwGap D) : D7 :=
  { D with ntw := W.ntw, nexp := W.nexp, nth := W.nth, ntwbr := W.ntwbr, ntwbr_ind := W.ntwbr_ind, nStage_trivialCharacter_coeff_eq := W.nStage_trivialCharacter_coeff_eq }
theorem galTop (D : D7) (h : D.LL0 = ⊤) : IsGalois ℚ ↥D.LL0 :=
  h ▸ IsGalois.of_algEquiv (IntermediateField.topEquiv (F := ℚ) (E := D.what₂.LL)).symm
end Formalism.BasicNotions.Examples₂


