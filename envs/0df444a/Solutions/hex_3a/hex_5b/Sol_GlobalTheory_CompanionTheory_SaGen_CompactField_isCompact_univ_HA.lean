-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.CompactField.isCompact_univ_HA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:27:59.892684+00:00
-- url     : https://prove2.me/submissions/64f56b19-51fc-451b-8333-007955b8ce82

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_97.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicUnitaryGroupCompact
import Theorems.hex_92.hex_25.Thm_GlobalTheory_CompanionTheory_SaGen_CompactField_continuous_of_fix
import Theorems.hex_48.hex_87.Thm_GlobalTheory_CompanionTheory_SaGen_CompactField_exists_compact_entries
import Theorems.hex_0d.hex_da.Thm_GlobalTheory_CompanionTheory_SaGen_CompactField_sigma_sigma
import Theorems.hex_58.hex_0e.Thm_GlobalTheory_CompanionTheory_SaGen_CompactField_sigR_algebraMap_left
import Theorems.hex_64.hex_9b.Thm_GlobalTheory_CompanionTheory_SaGen_CompactField_hform_ne_zero
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.CompactField
namespace GlobalTheory.CompanionTheory.SaGen.CompactField
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ {M : ℕ} (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
    ∀ {K : Type} [NontriviallyNormedField K] [ProperSpace K] [Algebra F K], IsField (K ⊗[F] E) → ¬ IsoAt K σ J →
      IsCompact (Set.univ : Set (HA K σ J)) := by
  intro F E _ _ _ _ _ σ hσ M J hJ K _ _ _ hfield hiso
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI : IsModuleTopology K (K ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalRing (K ⊗[F] E) := IsModuleTopology.isTopologicalRing K _
  let e : (K ⊗[F] E) ≃ₗ[K] (Fin (Module.finrank K (K ⊗[F] E)) → K) := (Module.finBasis K (K ⊗[F] E)).equivFun
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  haveI : T2Space (K ⊗[F] E) := T2Space.of_injective_continuous e.injective he
  have hc := sigR_algebraMap_left (F := F) (E := E) K σ
  obtain ⟨C, hC, hCg⟩ := exists_compact_entries (K := K) (sigR K σ) hc (JR (F := F) K J)
    (hform_ne_zero K σ (GlobalTheory.CompanionTheory.SaGen.CompactField.sigma_sigma hσ) J hJ.2 hfield hiso)
  have hcs : Continuous (sigR (F := F) (E := E) K σ) := continuous_of_fix (K := K) _ hc
  have hcl : IsClosed (HR K σ J : Set (GL (Fin M) (K ⊗[F] E))) := by
    have hv : Continuous fun g : GL (Fin M) (K ⊗[F] E) => (g : Matrix (Fin M) (Fin M) (K ⊗[F] E)) :=
      Units.continuous_val
    exact isClosed_eq (((hv.matrix_map hcs).matrix_transpose.matrix_mul continuous_const).matrix_mul hv)
      continuous_const
  have hemb : Topology.IsClosedEmbedding fun g : HR K σ J => Units.embedProduct _ g.1 :=
    Units.isClosedEmbedding_embedProduct.comp hcl.isClosedEmbedding_subtypeVal
  let S : Set (Matrix (Fin M) (Fin M) (K ⊗[F] E)) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => C
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hC
  have hK := hemb.isCompact_preimage (hS.prod (hS.image MulOpposite.continuous_op))
  have huniv : (fun g : HR K σ J => Units.embedProduct _ g.1) ⁻¹'
      (S ×ˢ (MulOpposite.op '' S)) = Set.univ := by
    refine Set.eq_univ_of_forall fun g => ?_
    exact ⟨fun i _ j _ => hCg _ g.2 i j, (g⁻¹).1.1, fun i _ j _ => hCg _ (g⁻¹).2 i j, rfl⟩
  rw [huniv] at hK
  exact hK
end GlobalTheory.CompanionTheory.SaGen.CompactField
