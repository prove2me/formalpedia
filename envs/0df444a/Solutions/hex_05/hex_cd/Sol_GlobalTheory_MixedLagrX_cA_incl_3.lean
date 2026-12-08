-- Prove2me | solution 3 for GlobalTheory.MixedLagrX.cA_incl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:50:47.049577+00:00
-- url     : https://prove2.me/submissions/b5e9eca6-4087-44f6-b40e-efe5ed52144a

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
import Definitions.hex_dd.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIsotropicLeCardStatement
import Definitions.hex_ed.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfHasSigStatement
import Definitions.hex_bc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticModelRationalCoordinatesStatement
import Definitions.hex_40.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionIsPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixedLagrX
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution (e : E) : cA σ (inclR (F := F) (AF F) e) = inclR (F := F) (AF F) (σ e) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
