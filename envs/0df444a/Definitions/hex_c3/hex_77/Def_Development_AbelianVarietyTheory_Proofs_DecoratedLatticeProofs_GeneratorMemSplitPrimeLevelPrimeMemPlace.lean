-- Prove2me | Definitions.hex_c3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GeneratorMemSplitPrimeLevelPrimeMemPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GeneratorMemSplitPrimeLevelPrimeMemPlace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T22:02:31.249721+00:00
-- url     : https://prove2.me/theorems/c37772d8-954b-54ed-9226-c7d365f0fdc9
-- title:
--   Generator Mem Split Prime Level Prime Mem Place
-- statement:
--   Definitions and structural lemmas for Generator Mem Split Prime Level Prime Mem Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GeneratorMemSplitPrimeLevelPrimeMemPlace.lean

import Mathlib
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_dd.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointsLieOverDistinctPlaces
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdForm.GenOver
end GlobalTheory.AdForm.GenOver


