-- Prove2me | solution 1 for GlobalTheory.T.finitarySheaf_continuous_baseChange_levelwiseQcqs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:31:41.90881+00:00
-- url     : https://prove2.me/submissions/6f6e2e35-783a-4cb7-8927-3b5a7fc1c543

import Mathlib
import Definitions.hex_c1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitarySheafContinuousBaseChangeLevelwiseQcqs
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitarySheafContinuousBaseChangeLevelwiseQcqsStatement
import Theorems.hex_4d.hex_8b.Thm_GlobalTheory_EtC_contCone_bc_qcqsOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (S : Scheme.{0}) (E : Spc) (p : E ⟶ sch.obj S), QcqsOver p → (∀ (I : Type) [SmallCategory I] [IsCofiltered I] (G : I ⥤ Over S) (c : Cone G), IsLimit c → (∀ i, IsAffine (G.obj i).left) → ContCone R F ((bc p).mapCone c)) := by
  first
  | exact @GlobalTheory.EtC.contCone_bc_qcqsOver
  | exact GlobalTheory.EtC.contCone_bc_qcqsOver
  | (intros; apply GlobalTheory.EtC.contCone_bc_qcqsOver <;> assumption)
end _root_.GlobalTheory.T
