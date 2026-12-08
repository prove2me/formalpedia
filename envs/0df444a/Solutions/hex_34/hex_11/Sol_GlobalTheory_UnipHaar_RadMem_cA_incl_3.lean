-- Prove2me | solution 3 for GlobalTheory.UnipHaar.RadMem.cA_incl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:41:10.102357+00:00
-- url     : https://prove2.me/submissions/3540c5d6-536f-4e04-b4e3-74e1a4b385bc

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_7c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMemIffWeightRaising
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipHaar GlobalTheory.Mem.UnipCocompact
noncomputable section
open GlobalTheory GlobalTheory.UnipHaar GlobalTheory.UnipHaar.RadMem
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (σ : E →ₐ[F] E) (e : E) : cA σ (inclR (F := F) (AF F) e) = inclR (F := F) (AF F) (σ e) := by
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
