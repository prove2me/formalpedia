-- Prove2me | Definitions.hex_76.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormBoundedMbar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormBoundedMbar
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T06:52:49.915274+00:00
-- url     : https://prove2.me/theorems/766b8921-5b42-5b34-8444-c2128d4e2f6f
-- title:
--   Finite Norm Bounded Mbar
-- statement:
--   Definitions and structural lemmas for Finite Norm Bounded Mbar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormBoundedMbar.lean

import Mathlib
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QDivBdQ
import Definitions.hex_85.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLogSumAndPrimeBoundStatement
import Definitions.hex_55.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRootSymbolDifferenceHeightStatement
import Definitions.hex_00.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedFiniteNormAlmostAllStatement
import Definitions.hex_b5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormLeExpWeightGapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CovHt.Link
end GlobalTheory.CovHt.Link


