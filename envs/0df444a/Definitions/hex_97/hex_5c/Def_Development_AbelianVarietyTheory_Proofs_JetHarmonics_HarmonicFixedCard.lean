-- Prove2me | Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:17:54.379186+00:00
-- url     : https://prove2.me/theorems/975c155d-7c67-424b-9826-e097ae560906
-- title:
--   Harmonic Fixed Card
-- statement:
--   Definitions and structural lemmas for Harmonic Fixed Card, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean

import Mathlib
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
namespace GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
section Exp
variable {k : Type} [CommRing k] [Algebra ℚ k] {d n : ℕ}
end Exp
section Frames
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k]
end Frames
section Letters
variable {E : Type} [Field E] [NumberField E] {k : Type} [Field k]
end Letters
section Bases
variable {k V ι : Type} [Field k] [AddCommGroup V] [Module k V]
end Bases
end GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion


