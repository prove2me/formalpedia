-- Prove2me | solution 1 for GlobalTheory.T.exists_cmAdele_split_complex_finiteAdeles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:25:46.282044+00:00
-- url     : https://prove2.me/submissions/30f9ff7c-965c-4461-8a66-23f0b9b6a487

import Mathlib
import Definitions.hex_60.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCmAdeleSplitComplexFiniteAdeles
import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_b2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsArchAdeleTensorEquivComplexCmType
import Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
import Definitions.hex_e4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousSymmFinite
import Definitions.hex_21.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCmAdeleSplitComplexFiniteAdelesStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_90.hex_63.Thm_GlobalTheory_Eis_Conv_AdeleCMSplit_exists_adele_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.Doubling GlobalTheory.Eis.Conv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∃ e : (AF F ⊗[F] E) ≃+* (InfinitePlace E → ℂ) × FiniteAdeleRing (𝓞 E) E, Continuous e.symm ∧ (∀ x : E, e (inclR (F := F) (AF F) x) = (fun w : InfinitePlace E => w.embedding x, algebraMap E (FiniteAdeleRing (𝓞 E) E) x)) ∧ e (halfE F E).1 = (fun _ => 2⁻¹, 1) := by
  first | exact @GlobalTheory.Eis.Conv.AdeleCMSplit.exists_adele_split | exact GlobalTheory.Eis.Conv.AdeleCMSplit.exists_adele_split | (intros; apply GlobalTheory.Eis.Conv.AdeleCMSplit.exists_adele_split <;> assumption)
end _root_.GlobalTheory.T
