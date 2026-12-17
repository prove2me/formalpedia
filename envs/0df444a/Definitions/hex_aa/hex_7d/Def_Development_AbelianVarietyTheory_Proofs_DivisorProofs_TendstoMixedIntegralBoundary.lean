-- Prove2me | Definitions.hex_aa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoMixedIntegralBoundary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoMixedIntegralBoundary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T16:21:53.676483+00:00
-- url     : https://prove2.me/theorems/aa7d368f-dae7-51be-bbe8-f78af29c9b8c
-- title:
--   Tendsto Mixed Integral Boundary
-- statement:
--   Definitions and structural lemmas for Tendsto Mixed Integral Boundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoMixedIntegralBoundary.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ce.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBoundStatement
import Definitions.hex_54.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiPolynomialBoundInDirectionStatement
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
import Definitions.hex_92.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyRegularityCauchyEstimate
import Definitions.hex_82.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
noncomputable section
namespace GlobalTheory.DetLineIntZero
end GlobalTheory.DetLineIntZero
namespace GlobalTheory.DetLineIntZero
end GlobalTheory.DetLineIntZero


