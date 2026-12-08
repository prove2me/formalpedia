-- Prove2me | solution 3 for GlobalTheory.DivPtLocal.mem_locDiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:10:11.10065+00:00
-- url     : https://prove2.me/submissions/887f7454-891a-4c2f-b0ed-d10c8b2ac4cc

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold w.adicCompletion; try unfold w.adicCompletionIntegers; first | tauto | simp_all | grind | aesop)
