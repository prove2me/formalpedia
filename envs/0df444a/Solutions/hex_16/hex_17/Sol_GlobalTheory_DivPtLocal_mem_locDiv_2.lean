-- Prove2me | solution 2 for GlobalTheory.DivPtLocal.mem_locDiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:49:40.972508+00:00
-- url     : https://prove2.me/submissions/501f8431-fba5-4a82-9b68-3902dd2c6767

import Mathlib
import Definitions.hex_24.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousComplEquivSymm
import Definitions.hex_26.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsIotaAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DivPtLocal
variable {E : Type} [Field E] [NumberField E] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E))
theorem solution {N m n : ℕ} {X : Matrix (Fin m) (Fin n) (w.adicCompletion E)} :
    X ∈ locDiv w N m n ↔ ∀ i j, (N : w.adicCompletion E) * X i j ∈ w.adicCompletionIntegers E := by 
  exact Iff.rfl
