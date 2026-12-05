-- Prove2me | solution 1 for PositivityTheory.ThKF.W.exists_infLin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:49:09.872061+00:00
-- url     : https://prove2.me/submissions/e2aab001-5499-4889-913b-9f35abff0bfb

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_bb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableOfRapidDecay
import Definitions.hex_cc.hex_ec.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanUnitIdempotentSmulMixedSpaceVecPairAs
import Theorems.hex_f2.hex_0d.Thm_PositivityTheory_ThKF_W_archimedeanPartAdeleTuplePair_mixedSpaceVecPairAsAdeles
import Theorems.hex_c8.hex_f1.Thm_PositivityTheory_ThKF_W_archimedeanUnitIdempotent_smul_mixedSpaceVecPairAsAdeles
import Theorems.hex_c1.hex_60.Thm_PositivityTheory_ThKF_W_mixedSpaceVecPair_archimedeanPart_idempotent_smul
import Theorems.hex_1c.hex_c1.Thm_PositivityTheory_ThKF_W_mixedSpaceVecPairAsAdeles_add
import Theorems.hex_df.hex_bc.Thm_PositivityTheory_ThKF_W_mixedSpaceVecPairAsAdeles_real_smul
import Theorems.hex_fe.hex_24.Thm_PositivityTheory_ThKF_W_infPart2_add
import Theorems.hex_23.hex_03.Thm_PositivityTheory_ThKF_W_infPart2_smul
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.W
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKF.W
theorem _root_.solution (B : ((κ → AdeleRing (𝓞 F) F) × (κ → AdeleRing (𝓞 F) F)) ≃ₗ[AdeleRing (𝓞 F) F]
      ((κ → AdeleRing (𝓞 F) F) × (κ → AdeleRing (𝓞 F) F))) :
    ∃ L : ((κ → mixedEmbedding.mixedSpace F) × (κ → mixedEmbedding.mixedSpace F)) ≃ₗ[ℝ]
        ((κ → mixedEmbedding.mixedSpace F) × (κ → mixedEmbedding.mixedSpace F)),
      ∀ v, B (mixedSpaceVecPairAsAdeles F v) = mixedSpaceVecPairAsAdeles F (L v) := by
  have key : ∀ (C : ((κ → AdeleRing (𝓞 F) F) × (κ → AdeleRing (𝓞 F) F)) ≃ₗ[AdeleRing (𝓞 F) F]
      ((κ → AdeleRing (𝓞 F) F) × (κ → AdeleRing (𝓞 F) F)))
      (v : (κ → mixedEmbedding.mixedSpace F) × (κ → mixedEmbedding.mixedSpace F)),
      mixedSpaceVecPairAsAdeles F (infPart2 (C (mixedSpaceVecPairAsAdeles F v))) = C (mixedSpaceVecPairAsAdeles F v) := by
    intro C v
    have h := mixedSpaceVecPair_archimedeanPart_idempotent_smul (C (mixedSpaceVecPairAsAdeles F v))
    rw [← map_smul C eInf (mixedSpaceVecPairAsAdeles F v), archimedeanUnitIdempotent_smul_mixedSpaceVecPairAsAdeles] at h
    exact h
  refine ⟨{ toFun := fun v => infPart2 (B (mixedSpaceVecPairAsAdeles F v))
            invFun := fun v => infPart2 (B.symm (mixedSpaceVecPairAsAdeles F v))
            map_add' := fun v v' => by
              rw [mixedSpaceVecPairAsAdeles_add, map_add, infPart2_add]
            map_smul' := fun t v => by
              rw [mixedSpaceVecPairAsAdeles_real_smul, map_smul, infPart2_smul, RingHom.id_apply]
            left_inv := fun v => by
              show infPart2 (B.symm (mixedSpaceVecPairAsAdeles F (infPart2 (B (mixedSpaceVecPairAsAdeles F v))))) = v
              rw [key B v, LinearEquiv.symm_apply_apply, archimedeanPartAdeleTuplePair_mixedSpaceVecPairAsAdeles]
            right_inv := fun v => by
              show infPart2 (B (mixedSpaceVecPairAsAdeles F (infPart2 (B.symm (mixedSpaceVecPairAsAdeles F v))))) = v
              rw [key B.symm v, LinearEquiv.apply_symm_apply, archimedeanPartAdeleTuplePair_mixedSpaceVecPairAsAdeles] }, fun v => ?_⟩
  exact (key B v).symm
end PositivityTheory.ThKF.W
