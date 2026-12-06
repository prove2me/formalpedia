-- Prove2me | Definitions.hex_be.hex_37.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_StrLeStrAddTwo
-- name    : Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_StrLeStrAddTwo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:43:39.374163+00:00
-- url     : https://prove2.me/theorems/be373629-6068-52b7-92bd-42900bd80fad
-- title:
--   Str Le Str Add Two
-- statement:
--   Definitions and structural lemmas for Str Le Str Add Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/StrLeStrAddTwo.lean

import Mathlib
import Definitions.hex_9c.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_EigenSplitStrings
import Definitions.hex_dc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsParamDefinite
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalDoubleCosetLabelIffDecreasingStatement
import Definitions.hex_df.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIdempotentVacuumHyperspecialDictionaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.EigenSplitStrings GlobalTheory.DownLift
namespace GlobalTheory.PtStringTest
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
end GlobalTheory.PtStringTest
end


