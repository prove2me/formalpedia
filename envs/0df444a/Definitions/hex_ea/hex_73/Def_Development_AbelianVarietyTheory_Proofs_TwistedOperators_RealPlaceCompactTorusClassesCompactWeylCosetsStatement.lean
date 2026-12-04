-- Prove2me | Definitions.hex_ea.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceCompactTorusClassesCompactWeylCosetsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceCompactTorusClassesCompactWeylCosetsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:46:46.444211+00:00
-- url     : https://prove2.me/theorems/ea733980-acea-5a4a-b4bc-0ab2acd2917c
-- title:
--   Real Place Compact Torus Classes Compact Weyl Cosets Statement
-- statement:
--   Definitions and structural lemmas for Real Place Compact Torus Classes Compact Weyl Cosets Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealPlaceCompactTorusClassesCompactWeylCosetsStatement.lean

import Mathlib
import Definitions.hex_f3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceCompactTorusClassesCompactWeylCosets
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar


