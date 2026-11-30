-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.levelClauses_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:09:11.89513+00:00
-- url     : https://prove2.me/submissions/41f67df9-74ef-4c8b-b9de-b083c8179e52

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_1e.hex_85.Thm_GlobalTheory_NormLevelCompare_cj_surjective
import Theorems.hex_61.hex_09.Thm_GlobalTheory_NormLevelCompare_units_iff
import Theorems.hex_c7.hex_4f.Thm_GlobalTheory_NormLevelCompare_multiplier_iff
import Theorems.hex_0c.hex_5b.Thm_GlobalTheory_NormLevelCompare_unitary_iff
import Theorems.hex_8a.hex_42.Thm_GlobalTheory_NormLevelCompare_stab_iff
import Theorems.hex_6c.hex_9a.Thm_GlobalTheory_NormLevelCompare_simLevel_iff
import Theorems.hex_cc.hex_09.Thm_GlobalTheory_NormLevelCompare_induces_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable (e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af)
  (he : ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat)
variable {E : Type} [Field E] [NumberField E]
  {W : Type} [AddCommGroup W] [Module ℚ W] [Module E W] [IsScalarTower ℚ E W]
include he
variable [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (h : W →ₗ[ℚ] W →ₗ[ℚ] E) (ξ : E) (Λ : Submodule (𝓞 E) W) (M : ℕ)
    (I : Ideal (𝓞 E)) :
    IndefiniteRowSideFullHecke.IdeleNormTraceForm.LevelClauses E ξ h Λ M I ↔
      ((∀ ν : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Afˣ, (∃ g ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.simLevel h ξ Λ I,
        IndefiniteRowSideFullHecke.AdelicScalarMultiplier.HasMultiplier (IndefiniteRowSideFullHecke.AdelicScalarMultiplier.traceForm h ξ) g ν) ↔ ν ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHatUnits) ∧
      IndefiniteRowSideFullHecke.AdelicScalarMultiplier.simLevel h ξ Λ I ⊓ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.unitaryGroup h =
        IndefiniteRowSideFullHecke.AdelicScalarMultiplier.unitaryPrincipal h ξ Λ M ∧
      IndefiniteRowSideFullHecke.AdelicScalarMultiplier.simPrincipal h ξ Λ M ≤ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.simLevel h ξ Λ I ∧
      ∀ φ, ∃ g ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.unitaryStab h Λ, IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Induces Λ I g φ) := by
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (forall_congr' fun φ => ?_)))
  · rw [Set.ext_iff, (ue e).surjective.forall]
    refine forall_congr' fun ν => iff_congr ?_ (units_iff e he ν).symm
    rw [(cj_surjective e).exists]
    exact exists_congr fun g =>
      (and_congr (simLevel_iff e he h ξ Λ I g) (multiplier_iff e _ g ν)).symm
  · rw [SetLike.ext_iff, SetLike.ext_iff, (cj_surjective e).forall]
    exact forall_congr' fun g => (iff_congr
      (and_congr (simLevel_iff e he h ξ Λ I g) (unitary_iff e h g))
      (and_congr (simLevel_iff e he h ξ Λ _ g) (unitary_iff e h g))).symm
  · rw [SetLike.le_def, SetLike.le_def, (cj_surjective e).forall]
    exact forall_congr' fun g =>
      (imp_congr (simLevel_iff e he h ξ Λ _ g) (simLevel_iff e he h ξ Λ I g)).symm
  · rw [(cj_surjective e).exists]
    exact exists_congr fun g => (and_congr
      (and_congr (unitary_iff e h g) (stab_iff e he _ g)) (induces_iff e he Λ I g φ)).symm
end GlobalTheory.NormLevelCompare
