-- Prove2me | Definitions.hex_85.hex_54.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_FinOneSmulAdr
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_FinOneSmulAdr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:39:52.356483+00:00
-- url     : https://prove2.me/theorems/855406db-4677-531f-8550-6b02400dcddb
-- title:
--   Fin One Smul Adr
-- statement:
--   Definitions and structural lemmas for Fin One Smul Adr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicDilations/FinOneSmulAdr.lean

import Definitions.hex_18.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicDilations_FinOneAdr
import Theorems.hex_96.hex_fb.Thm_PositivityTheory_SiegelWeilFormula_AStep_adr_mul
import Theorems.hex_a0.hex_d9.Thm_PositivityTheory_SiegelWeilFormula_AStep_adr_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
namespace PositivityTheory.SiegelWeilFormula.AStep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def adrU [IsTotallyReal F] (w : InfinitePlace F) (τ : ℝ) : (AF F)ˣ :=
  ⟨adr w (Real.exp τ), adr w (Real.exp (-τ)),
    by rw [adr_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, adr_one],
    by rw [adr_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, adr_one]⟩
end PositivityTheory.SiegelWeilFormula.AStep
end


