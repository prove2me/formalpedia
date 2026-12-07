-- Prove2me | solution 1 for GlobalTheory.FinPartLat.smul_incV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:51:44.871376+00:00
-- url     : https://prove2.me/submissions/3d07a5ea-53b5-4f04-88c4-bab517e12370

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_eb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionStableBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.FinPartLat
open scoped TensorProduct Matrix
open IsDedekindDomain
namespace GlobalTheory.FinPartLat
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (a : AF F) (x : Fin n → E) (i : Fin n) : (a • GlobalTheory.ThK.incV F x) i = a ⊗ₜ[F] x i := by
  show a • (Algebra.TensorProduct.includeRight (x i) : AF F ⊗[F] E) = _
  rw [Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
end GlobalTheory.FinPartLat
