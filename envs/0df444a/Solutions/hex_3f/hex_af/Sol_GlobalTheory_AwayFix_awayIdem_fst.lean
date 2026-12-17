-- Prove2me | solution 1 for GlobalTheory.AwayFix.awayIdem_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:01:14.818798+00:00
-- url     : https://prove2.me/submissions/e63bfeed-7cd7-4b5c-a63a-bf81b909eebc

import Mathlib
import Definitions.hex_c9.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMemSecFinHyperbolic
import Definitions.hex_c2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinAwayIdemOfNotMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.WeilM GlobalTheory.LocIntw
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.SWLit
open GlobalTheory GlobalTheory.AwayFix
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.AwayFix
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 F))) : (awayIdem S).1 = 0 := rfl
end GlobalTheory.AwayFix
