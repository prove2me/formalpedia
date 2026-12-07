-- Prove2me | solution 1 for GlobalTheory.HeckeLocStep.hat_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:17:42.32761+00:00
-- url     : https://prove2.me/submissions/53b275f1-9dc3-4bed-9316-daa6790c0ac6

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_0c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceHeckeDoubleCosetCardGaussBinom
import Definitions.hex_e6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneSubIdempotentSmulMemCompletionPrimeMulStatement
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeElementIdempotentPartSplitPlaceLatticStatement
import Definitions.hex_3a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeElementKeepsOneSubIdempotentPartLatticeStatement
import Definitions.hex_55.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjPrimeSmulLatticeHeckeElementLeStatement
import Definitions.hex_05.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeElementLatticeBetweenPrimeMulSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.HeckeLocStep
open Formalism.L2.Theta
open scoped TensorProduct
namespace GlobalTheory.HeckeLocStep
theorem _root_.solution {D : D7} {n : ℕ} {L L' : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} (h : L ≤ L') :
    GlobalTheory.AdLat.hat D.host.F (L : Set (Fin n → D.host.E)) ≤ GlobalTheory.AdLat.hat D.host.F (L' : Set (Fin n → D.host.E)) := by
  refine AddSubgroup.closure_mono ?_
  rintro _ ⟨a, ha, x, hx, rfl⟩
  exact ⟨a, ha, x, h hx, rfl⟩
end GlobalTheory.HeckeLocStep
