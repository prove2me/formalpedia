-- Prove2me | solution 1 for MassDataMassesW.SplitW.splitIso_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:47:23.454077+00:00
-- url     : https://prove2.me/submissions/69a0c149-6fe9-4932-a582-e651d0becaac

import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
import Definitions.hex_9a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG
import Theorems.hex_2e.hex_4e.Thm_MassDataMassesW_SplitW_HA_ext
import Theorems.hex_c3.hex_70.Thm_MassDataMassesW_SplitW_continuous_haMap
import Theorems.hex_66.hex_8b.Thm_MassDataMassesW_SplitW_mix_split
import Theorems.hex_3f.hex_83.Thm_MassDataMassesW_SplitW_continuous_mix
import Theorems.hex_00.hex_57.Thm_MassDataMassesW_SplitW_continuous_matHA
import Theorems.hex_c7.hex_47.Thm_MassDataMassesW_SplitW_continuous_matHA_inv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_13.hex_a8.Thm_MassDataMassesW_SplitW_continuous_first_factor_proj
import Theorems.hex_91.hex_70.Thm_MassDataMassesW_SplitW_continuous_second_factor_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.SplitW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable (R1 R2 : Type) [CommRing R1] [Algebra F R1] [CommRing R2] [Algebra F R2]
namespace MassDataMassesW.SplitW
theorem _root_.solution [TopologicalSpace R1] [TopologicalSpace R2] :
    ∃ e : HA (R1 × R2) σ J ≃ₜ* HA R1 σ J × HA R2 σ J,
      ⇑e = fun g => (haMap σ J (AlgHom.fst F R1 R2) g, haMap σ J (AlgHom.snd F R1 R2) g) := by
  let f : HA (R1 × R2) σ J →* HA R1 σ J × HA R2 σ J :=
    MonoidHom.prod (haMap σ J (AlgHom.fst F R1 R2)) (haMap σ J (AlgHom.snd F R1 R2))
  have hl : ∀ g, unsplit σ J R1 R2 (f g) = g := by
    intro g
    apply HA_ext σ J
    exact mix_split R1 R2 _
  have hr : ∀ p, f (unsplit σ J R1 R2 p) = p := by
    intro p
    refine Prod.ext ?_ ?_
    · apply HA_ext σ J
      exact mixMatrix_map_first R1 R2 _ _
    · apply HA_ext σ J
      exact mixMatrix_map_second R1 R2 _ _
  let e0 : HA (R1 × R2) σ J ≃* HA R1 σ J × HA R2 σ J :=
    MulEquiv.mk ⟨⇑f, unsplit σ J R1 R2, hl, hr⟩ f.map_mul
  have c1 : Continuous e0 :=
    (continuous_haMap σ J _ (continuous_first_factor_proj R1 R2)).prodMk (continuous_haMap σ J _ (continuous_second_factor_proj R1 R2))
  have c2 : Continuous e0.symm := by
    refine continuous_induced_rng.2 ?_
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact continuous_mix R1 R2 ((continuous_matHA σ J R1).comp continuous_fst)
        ((continuous_matHA σ J R2).comp continuous_snd)
    · exact continuous_mix R1 R2 ((continuous_matHA_inv σ J R1).comp continuous_fst)
        ((continuous_matHA_inv σ J R2).comp continuous_snd)
  exact ⟨⟨e0, c1, c2⟩, rfl⟩
end MassDataMassesW.SplitW
