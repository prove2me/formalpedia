-- Prove2me | Definitions.hex_77.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelExtensionSecond
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelExtensionSecond
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:22:35.342505+00:00
-- url     : https://prove2.me/theorems/7797da0c-73dc-5050-b3e3-a38f6c48b6cd
-- title:
--   Oscillator Model Extension Second
-- statement:
--   Definitions and structural lemmas for Oscillator Model Extension Second, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OscillatorModelExtensionSecond.lean

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_ed.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelMapExtension
import Definitions.hex_32.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignThirdStatement
import Definitions.hex_9c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelExtensionFirstStatement
import Definitions.hex_7a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesFifthStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.AdTh.SerAll
end GlobalTheory.AdTh.SerAll


