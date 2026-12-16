-- Prove2me | solution 1 for GlobalTheory.ExpandDenomUniform.uniform_denominator_integral_vectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:41:18.941263+00:00
-- url     : https://prove2.me/submissions/a655a372-a08d-40ba-b330-746c6b346957

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticPairRankOneTraceStatement
import Definitions.hex_94.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterKernelIntegralTraceStatement
import Definitions.hex_09.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDualLatticeDenominatorStatement
import Definitions.hex_e6.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelRankOneBoundedDenominatorStatement
import Definitions.hex_4c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatCongruenceLevelStatement
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedFiniteMapsRestriction
import Definitions.hex_3e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedHermitianModelsEigenExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_25.hex_f6.Thm_GlobalTheory_T_model_rank_one_bounded_denominator
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ExpandDenomUniform
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ExpandDenomUniform
theorem _root_.solution {σ : E →ₐ[F] E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (ψ : AddChar (AF F) ℂ)
    (hM : M.IsGood ψ) (x : Fin d → E) : ∃ D : ℕ, 1 ≤ D ∧ ∀ β : Fin n → 𝓞 E, ∃ y z : Fin n × Fin d → 𝓞 F,
      M.co.e (incM F (Matrix.vecMulVec (fun i => (β i : E)) x)) =
        (fun k => algebraMap F (AF F) ((y k : F) / D), fun k => algebraMap F (AF F) ((z k : F) / D)) :=
  GlobalTheory.T.model_rank_one_bounded_denominator M ψ hM x
end GlobalTheory.ExpandDenomUniform
