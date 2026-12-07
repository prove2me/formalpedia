-- Prove2me | solution 1 for GlobalTheory.T.hyperbolic_decomp_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:58:38.638521+00:00
-- url     : https://prove2.me/submissions/56d6db46-5ff0-43e1-ae73-e9f9cb48f316

import Mathlib
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicDecompContinuous
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_dc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicDecompContinuousStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_12.hex_2f.Thm_GlobalTheory_LeviCont_levi_continuous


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n n₁ : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (J₁ : Matrix (Fin n₁) (Fin n₁) E) (x y : Fin n → E) (ι : Matrix (Fin n) (Fin n₁) E),
    (∀ z : Fin n → AE F E, ∃ (a b : AE F E) (w : Fin n₁ → AE F E), z = a • incV F x + incM F ι *ᵥ w + b • incV F y) →
    ∀ f : (AE F E)ˣ × UA σ J₁ → Matrix (Fin n) (Fin n) (AE F E),
      (∀ p, f p *ᵥ incV F x = (p.1 : AE F E) • incV F x ∧ f p *ᵥ incV F y = cA σ ((p.1⁻¹ : (AE F E)ˣ) : AE F E) • incV F y ∧
        f p * incM F ι = incM F ι * mat p.2) → Continuous f := by
  first | exact @GlobalTheory.LeviCont.levi_continuous | exact GlobalTheory.LeviCont.levi_continuous | (intros; apply GlobalTheory.LeviCont.levi_continuous <;> assumption)
end _root_.GlobalTheory.T
