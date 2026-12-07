-- Prove2me | solution 1 for GlobalTheory.TateUnr.one_tmul_mul_mem_locId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:22:26.220946+00:00
-- url     : https://prove2.me/submissions/b9c550cc-6597-4c3e-ac33-671698bb74af

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_3e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedCompW
import Definitions.hex_e3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealCountLeOrder
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_54.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdealMemIffOrder
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open GlobalTheory.TateUnr
noncomputable section
open GlobalTheory GlobalTheory.TateUnr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TateUnr
theorem _root_.solution {v : Pl F} {𝔞 : FractionalIdeal (𝓞 E)⁰ E} {i : E} (hi : i ∈ 𝔞)
    {z : Fv F v ⊗[F] E} (hz : z ∈ intLoc F E v) : (1 : Fv F v) ⊗ₜ[F] i * z ∈ locId v 𝔞 := by
  refine intLoc_induction (p := fun z => (1 : Fv F v) ⊗ₜ[F] i * z ∈ locId v 𝔞) (fun a ha x => ?_)
    (by rw [mul_zero]; exact zero_mem _) (fun y z hy hz => by rw [mul_add]; exact add_mem hy hz)
    (fun y hy => by rw [mul_neg]; exact neg_mem hy) hz
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  refine tmul_mem_locId ha ?_
  have := (𝔞 : Submodule (𝓞 E) E).smul_mem x hi
  rwa [Algebra.smul_def, mul_comm] at this
end GlobalTheory.TateUnr
