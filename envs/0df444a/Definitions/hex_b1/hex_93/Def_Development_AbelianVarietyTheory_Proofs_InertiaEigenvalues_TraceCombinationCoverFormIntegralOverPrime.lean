-- Prove2me | Definitions.hex_b1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceCombinationCoverFormIntegralOverPrime
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceCombinationCoverFormIntegralOverPrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:38:41.55813+00:00
-- url     : https://prove2.me/theorems/b19330fa-c1d0-5a2f-94a5-e57df54582f1
-- title:
--   Trace Combination Cover Form Integral Over Prime
-- statement:
--   Definitions and structural lemmas for Trace Combination Cover Form Integral Over Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceCombinationCoverFormIntegralOverPrime.lean

import Mathlib
import Definitions.hex_b4.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoefMove
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_47.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCoverFormPullbackCombinationStatement
import Definitions.hex_d9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceIntegralOfSmallAtOtherPlacesStatement
import Definitions.hex_30.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseSectionsValuesIntegralAtCoverLiftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.NX Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.CoverRead GlobalTheory.TowerCov GlobalTheory.Member
open scoped TensorProduct Matrix
open Classical
noncomputable section
namespace GlobalTheory.TraceIdem
end GlobalTheory.TraceIdem


