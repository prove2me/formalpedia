-- Prove2me | solution 1 for GlobalTheory.T.symplectic_block_basis_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:59:24.978314+00:00
-- url     : https://prove2.me/submissions/fb31b216-831c-413e-837c-60af7fbeb96e

import Mathlib
import Definitions.hex_d6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticBlockBasisOrthogonal
import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_3c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticBlockBasisOrthogonalStatement
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b8.hex_40.Thm_GlobalTheory_ThKTorus_exists_frameCo_of_basis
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n d q : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (K : Matrix (Fin d) (Fin d) E) (x y : Fin q → Fin n → E)
    (b : Module.Basis ((Fin n × Fin d) ⊕ (Fin n × Fin d)) F (Matrix (Fin n) (Fin d) E))
    (blk : Fin q → Finset (Fin n × Fin d)),
    (∀ i j, i ≠ j → Disjoint (blk i) (blk j)) →
    (∀ k l, symp σ (-1) J K (b (.inl k)) (b (.inl l)) = 0) →
    (∀ k l, symp σ (-1) J K (b (.inr k)) (b (.inr l)) = 0) →
    (∀ k l, symp σ (-1) J K (b (.inl k)) (b (.inr l)) = if k = l then 1 else 0) →
    (∀ k l, symp σ (-1) J K (b (.inr k)) (b (.inl l)) = if k = l then -1 else 0) →
    (∀ i, ∀ k ∈ blk i, ∃ w : Fin d → E, b (.inl k) = Matrix.vecMulVec (y i) w) →
    (∀ i, ∀ k ∈ blk i, ∃ w : Fin d → E, b (.inr k) = Matrix.vecMulVec (x i) w) →
    (∀ k, (∀ i, k ∉ blk i) → ∀ (l : Fin d) (i : Fin q),
        form σ J (fun r => b (.inl k) r l) (x i) = 0 ∧ form σ J (fun r => b (.inl k) r l) (y i) = 0 ∧
        form σ J (fun r => b (.inr k) r l) (x i) = 0 ∧ form σ J (fun r => b (.inr k) r l) (y i) = 0) →
    ∃ co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F J) (incM F K)) (Fin n × Fin d),
      (∀ m : Matrix (Fin n) (Fin d) E, ∃ u v : Fin n × Fin d → F,
        co.e (incM F m) = (fun i => algebraMap F (AF F) (u i), fun i => algebraMap F (AF F) (v i))) ∧
      IsFrameCo σ J K x y co blk := by
  first | exact @GlobalTheory.ThKTorus.exists_frameCo_of_basis | exact GlobalTheory.ThKTorus.exists_frameCo_of_basis | (intros; apply GlobalTheory.ThKTorus.exists_frameCo_of_basis <;> assumption)
end _root_.GlobalTheory.T
