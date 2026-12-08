-- Prove2me | solution 3 for CompanionTheory.SWFin.HR_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:03:44.796893+00:00
-- url     : https://prove2.me/submissions/0437a0ce-af87-4249-8292-f2d175ed8be0

import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_0e.hex_70.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.SWFin
open NumberField GroundTheory.Automorphic Module MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped TensorProduct NumberField.AdeleRing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
theorem solution {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (R : Type) [CommRing R] [Algebra F R] :
    HR R (conj F E).toAlgHom J = unitaryPoints F E J R := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold conj; try unfold toAlgHom; try unfold unitaryPoints; first | rfl | omega | ring | norm_num | simp_all | grind)
