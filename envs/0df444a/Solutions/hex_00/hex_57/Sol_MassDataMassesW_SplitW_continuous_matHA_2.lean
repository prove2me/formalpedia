-- Prove2me | solution 2 for MassDataMassesW.SplitW.continuous_matHA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:00:02.56531+00:00
-- url     : https://prove2.me/submissions/1cf42c5f-abb9-49db-a7c2-15395cb05462

import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
import Definitions.hex_9a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG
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
theorem solution (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] :
    Continuous fun g : HA R σ J => ((HA.mat R σ J g : GL (Fin n) (R ⊗[F] E)) : Matrix (Fin n) (Fin n) (R ⊗[F] E)) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
