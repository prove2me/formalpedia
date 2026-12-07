-- Prove2me | solution 1 for GlobalTheory.ThK.EvAt0.PolEv.isGauss_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:37:10.509334+00:00
-- url     : https://prove2.me/submissions/12bed9a6-0453-4025-83bb-cd9fef79dfac

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeIncInf
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHasTemperateGrowth
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_9e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatibleStatement
import Definitions.hex_39.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralLatticeLAdicCongruence
import Definitions.hex_83.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussianDerivative
import Definitions.hex_10.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductSchwartzGlue
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanPairNegativeSymplecticPairing
import Definitions.hex_3b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianEvaluationTranslation
import Definitions.hex_b6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianEvaluationGauss
import Definitions.hex_59.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsDIffDOp
import Theorems.hex_be.hex_53.Thm_GlobalTheory_ThK_EvAt0_PolEv_actsD_iff_dOp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThK.EvAt0
open GlobalTheory.ThK.EvAt0.PolD
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvAt0 GlobalTheory.ThK.EvAt0.PolEv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.ThK.EvAt0.PolEv
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (M : Model σ X W) (τ : ∀ w : InfinitePlace F, EmbOver E w)
    (g : SInf F (Fin n × Fin d)) : M.IsGauss ψ τ g ↔ GaussD M τ g := by
  refine exists_congr fun ε => forall₂_congr fun u u' => forall₃_congr fun hu hu' _ => ⟨fun H => ?_, fun H f f' hf hf' => ?_⟩
  · exact H _ _ ((actsD_iff_dOp hψ M u hu _ _).2 rfl) ((actsD_iff_dOp hψ M u' hu' _ _).2 rfl)
  · rw [(actsD_iff_dOp hψ M u hu _ _).1 hf, (actsD_iff_dOp hψ M u' hu' _ _).1 hf']
    exact H
end GlobalTheory.ThK.EvAt0.PolEv
