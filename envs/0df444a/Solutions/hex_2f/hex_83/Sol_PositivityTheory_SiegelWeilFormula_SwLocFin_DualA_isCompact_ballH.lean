-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.isCompact_ballH
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:58:02.83884+00:00
-- url     : https://prove2.me/submissions/8f99c069-1dee-454f-beb1-f9a1d1df7a17

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
import Theorems.hex_de.hex_72.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_coe_ballH
import Theorems.hex_62.hex_25.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_continuous_sigR
import Theorems.hex_39.hex_7f.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_isCompact_ballM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)}
variable (v)
theorem solution (σ : E →ₐ[F] E) (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    IsCompact (ballH v σ n R hR : Set (HermR (Fv F v) σ n)) := by
  have closedHerm : IsClosed (HermR (Fv F v) σ n : Set (Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) := by
    have : (HermR (Fv F v) σ n : Set (Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) =
        ⋂ a, ⋂ b, {S | sigR (Fv F v) σ (S b a) = S a b} := by
      ext S; simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]; exact Iff.rfl
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq ((continuous_sigR σ).comp ((continuous_apply a).comp (continuous_apply b)))
        ((continuous_apply b).comp (continuous_apply a))
  rw [coe_ballH]
  exact closedHerm.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_ballM R)
