-- Prove2me | Definitions.hex_7a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsBiadditiveSeriesJetEqOfBiadditiveJet
-- name    : Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsBiadditiveSeriesJetEqOfBiadditiveJet
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:20:45.186576+00:00
-- url     : https://prove2.me/theorems/7a9feedc-918b-484d-96aa-68abb5c12841
-- title:
--   Exists Biadditive Series Jet Eq Of Biadditive Jet
-- statement:
--   Definitions and structural lemmas for Exists Biadditive Series Jet Eq Of Biadditive Jet, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/ExistsBiadditiveSeriesJetEqOfBiadditiveJet.lean

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_f5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalCompApplyEqMvPowerSeriesSubst
import Definitions.hex_fe.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_PderivSecondEvFirstPointEqZero
import Definitions.hex_8e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetEqBilinearSeriesOfBiadditiveStatement
import Definitions.hex_21.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesJetEqCalculus
import Definitions.hex_ed.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalGroupLogEndomorphismLinear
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
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin IsInvPair)
open GlobalTheory.ChartCmp GlobalTheory.FBMap
namespace GlobalTheory.ChartBilin
variable {k : Type} [CommRing k] {d : ℕ}
def evP {m n : ℕ} (b : Fin m → Pt k n d) (u : Pt k m d) : Pt k n d := fun i => ev b (u i)
def lin {n : ℕ} (A : Matrix (Fin d) (Fin d) k) (u : Pt k n d) : Pt k n d := fun i => ∑ j, C (A i j) * u j
end GlobalTheory.ChartBilin


