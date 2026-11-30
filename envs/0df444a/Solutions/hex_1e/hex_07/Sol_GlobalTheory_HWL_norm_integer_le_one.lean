-- Prove2me | solution 1 for GlobalTheory.HWL.norm_integer_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:51:17.235053+00:00
-- url     : https://prove2.me/submissions/1aacebd3-abf2-4f02-a6c3-82a306f0291a

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries Filter Disc
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
namespace GlobalTheory.HWL
theorem _root_.solution (x : ↥(OL LL)) : ‖algebraMap ↥(OL LL) ↥LL.1 x‖ ≤ 1 := by
  have h : IsIntegral ℤ_[l] ((x : ↥LL.1) : Om l) :=
    IsIntegral.map (LL.1.val.restrictScalars ℤ_[l]) (show IsIntegral ℤ_[l] (x : ↥LL.1) from x.2)
  have hx : IsIntegral ℚ_[l] ((x : ↥LL.1) : Om l) := Algebra.IsIntegral.isIntegral _
  change ‖((x : ↥LL.1) : Om l)‖ ≤ 1
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm, spectralValue_le_one_iff (minpoly.monic hx)]
  intro n
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[l] h, Polynomial.coeff_map]
  exact ((minpoly ℤ_[l] _).coeff n).2
end GlobalTheory.HWL
