-- Prove2me | Definitions.hex_00.hex_8c.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_GoodPlacesOutsideFiniteSet
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_GoodPlacesOutsideFiniteSet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T05:57:57.593387+00:00
-- url     : https://prove2.me/theorems/008c90cb-57bd-5901-932a-33a0fdbb7a3a
-- title:
--   Good Places Outside Finite Set
-- statement:
--   Definitions and structural lemmas for Good Places Outside Finite Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/GoodPlacesOutsideFiniteSet.lean

import Definitions.hex_d4.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionEigenfunctionMaximalCompact
import Definitions.hex_10.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_ConjUnitIdeleAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CompanionTheory.Jp
end


