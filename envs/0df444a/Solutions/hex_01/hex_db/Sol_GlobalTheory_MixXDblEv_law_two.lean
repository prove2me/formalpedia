-- Prove2me | solution 1 for GlobalTheory.MixXDblEv.law_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:34:26.378561+00:00
-- url     : https://prove2.me/submissions/d02726f4-22be-4b89-899a-844673ef034c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_f5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionFirst
import Definitions.hex_de.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairEigenUnique
import Definitions.hex_40.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionIsPair
import Definitions.hex_ec.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestriction
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_35.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLeftRestrictionUnipotentStatement
import Definitions.hex_1e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLeftRestrictionLevi
import Theorems.hex_91.hex_a2.Thm_GlobalTheory_MixXDblEv_law_one
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_5c.hex_f2.Thm_GlobalTheory_DblEval_conjLin_apply
import Theorems.hex_06.hex_07.Thm_GlobalTheory_DblEval_conj_schr
import Theorems.hex_2c.hex_3e.Thm_GlobalTheory_DblEval_conj_schr_inv
import Theorems.hex_52.hex_af.Thm_GlobalTheory_SchAConj_star_mem_schA
import Theorems.hex_a7.hex_69.Thm_GlobalTheory_StdCharFromIsStd_norm_psi
import Theorems.hex_96.hex_8f.Thm_GlobalTheory_StdCharWeilDatum_norm_psi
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar GlobalTheory.DblEval
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixXDblEv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d n₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁}
variable {B : Base F E} {M : Model σ X W} {M₁ : Model σ X₁ W} {χX χW : Chr F E} {om : Rep σ X W}
    {r s r' s' j₀ j₁ : ℕ} {H : Plane E n n₁} {e : Fn F n d →ₗ[ℂ] Fn F n₁ d}
    (hP : IsPair B M χX χW om r s r' s') (hH : H.IsAdapted σ B X X₁ j₀ j₁)
    (he : IsEv B M M₁ H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e)
include hP hH he
namespace GlobalTheory.MixXDblEv
theorem _root_.solution (z : Matrix (Fin n₁) (Fin d) (AE F E)) (y : Fin d → AE F E) :
    ∀ φ ∈ schA F (Fin n × Fin d),
      conjLin e (M.co.rho B.ψ⁻¹ (incM F H.ι * z + Matrix.vecMulVec (incV F H.x) y) φ) =
        M₁.co.rho B.ψ⁻¹ z (conjLin e φ) := by
  intro φ hφ
  have hψ : ∀ t, ‖B.ψ t‖ = 1 := GlobalTheory.StdCharWeilDatum.norm_psi hP.base.std
  funext x'
  rw [conjLin_apply]
  have h1 : (fun x => starRingEnd ℂ (M.co.rho B.ψ⁻¹ (incM F H.ι * z + Matrix.vecMulVec (incV F H.x) y) φ x)) =
      M.co.rho B.ψ (incM F H.ι * z + Matrix.vecMulVec (incV F H.x) y) (fun x => starRingEnd ℂ (φ x)) :=
    funext fun x => conj_schr_inv B.ψ hψ _ _ _
  have hs : (fun x => starRingEnd ℂ (φ x)) ∈ schA F (Fin n × Fin d) := GlobalTheory.SchAConj.star_mem_schA F _ φ hφ
  rw [h1, law_one hP hH he z y _ hs]
  exact conj_schr B.ψ hψ _ _ _
end GlobalTheory.MixXDblEv
