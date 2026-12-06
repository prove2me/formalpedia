-- Prove2me | solution 1 for GlobalTheory.UnipLine.isUnit_natCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T23:25:06.214256+00:00
-- url     : https://prove2.me/submissions/cf0ec2ea-0337-46c5-9d55-34d9184d57d6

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

theorem solution {k : ℕ} (hk : k ≠ 0) : IsUnit (k : AE F E) := by
  have hk' : (k : E) ≠ 0 := Nat.cast_ne_zero.mpr hk
  simpa using (IsUnit.mk0 (k : E) hk').map (inclR (F := F) (AF F))
