-- Prove2me | Definitions.hex_2b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationSplitSupportProjectsVacuumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationSplitSupportProjectsVacuumStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:56:07.527779+00:00
-- url     : https://prove2.me/theorems/2ba5a7a8-424d-505d-a7ba-87c910f7a620
-- title:
--   Weil Representation Split Support Projects Vacuum Statement
-- statement:
--   Definitions and structural lemmas for Weil Representation Split Support Projects Vacuum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationSplitSupportProjectsVacuumStatement.lean

import Mathlib
import Definitions.hex_6f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationSplitSupportProjectsVacuum
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar


