-- Prove2me | Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerComparison
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerComparison
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:47:40.022223+00:00
-- url     : https://prove2.me/theorems/cda08a60-e309-566a-a4c0-a0ff358da97e
-- title:
--   Kodaira Spencer Comparison
-- statement:
--   Definitions and structural lemmas for Kodaira Spencer Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerComparison.lean

import Mathlib
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_7e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransl
import Definitions.hex_4c.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamPairingPullbackStatement
import Definitions.hex_3c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechKodairaSpencerMatrixEqZeroOffConjBlocksStatement
import Definitions.hex_be.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerRowOfKodairaSpencerValueHodgeFilStatement
import Definitions.hex_40.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentDerivationAffineChartStatement
import Definitions.hex_71.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeformationGluingOfLogKodairaSpencerStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LogPole
end GlobalTheory.LogPole


