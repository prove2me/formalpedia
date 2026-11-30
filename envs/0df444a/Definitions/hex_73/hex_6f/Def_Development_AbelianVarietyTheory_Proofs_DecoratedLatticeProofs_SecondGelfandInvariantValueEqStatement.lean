-- Prove2me | Definitions.hex_73.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondGelfandInvariantValueEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondGelfandInvariantValueEqStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T22:58:42.547251+00:00
-- url     : https://prove2.me/theorems/736fbc99-e0cb-5ba0-bce0-500077b20ac3
-- title:
--   Second Gelfand Invariant Value Eq Statement
-- statement:
--   Definitions and structural lemmas for Second Gelfand Invariant Value Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SecondGelfandInvariantValueEqStatement.lean

import Mathlib
import Definitions.hex_d2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondGelfandInvariantValueEq
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta Matrix GlobalTheory.RealPar GlobalTheory.CoverDS
open GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters (SignedPar IsDSPar)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin IsKStableOn IsWtOn IsKTypeOf IsDS IsSqIntOn UJset)


