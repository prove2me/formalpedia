-- Prove2me | solution 1 for GlobalTheory.UnipLine.cA_inclR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T23:24:58.62452+00:00
-- url     : https://prove2.me/submissions/d79b0e2f-542f-4678-90b2-a8e6f9ccc614

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingVectorPreserves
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
open GlobalTheory GlobalTheory.UnipLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem solution (e : E) : cA σ (inclR (F := F) (AF F) e) = inclR (AF F) (σ e) := by
  simp [cA, inclR]
