-- Prove2me | solution 1 for MassDataMassesW.SplitW.continuous_mix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:03.655341+00:00
-- url     : https://prove2.me/submissions/80eabbfd-7a1e-48f2-abe0-6d59b80a1e60

import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
import Definitions.hex_9a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG
import Theorems.hex_de.hex_e6.Thm_MassDataMassesW_SplitW_continuous_QQ_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.SplitW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable (R1 R2 : Type) [CommRing R1] [Algebra F R1] [CommRing R2] [Algebra F R2]
namespace MassDataMassesW.SplitW
theorem _root_.solution {X : Type} [TopologicalSpace X] [TopologicalSpace R1] [TopologicalSpace R2]
    {A : X → Matrix (Fin n) (Fin n) (R1 ⊗[F] E)} {B : X → Matrix (Fin n) (Fin n) (R2 ⊗[F] E)}
    (hA : Continuous A) (hB : Continuous B) : Continuous fun x => mix R1 R2 (A x) (B x) := by
  refine continuous_matrix fun i j => ?_
  exact (continuous_QQ_symm R1 R2).comp ((hA.matrix_elem i j).prodMk (hB.matrix_elem i j))
end MassDataMassesW.SplitW
