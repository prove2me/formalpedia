-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigLat.exists_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:35:01.444324+00:00
-- url     : https://prove2.me/submissions/c5cb9908-1549-44a8-b2aa-fbc7eb795452

import Mathlib
import Definitions.hex_51.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_EigenLatDifferent
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_fa.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_GeneralBFactThird
import Definitions.hex_be.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHolds
import Theorems.hex_59.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_EigLat_exists_smul_mem
import Theorems.hex_9b.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_EigLat_isUnit_end
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_exists_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigLat
open NumberField GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] [NumberField K] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.EigLat
theorem _root_.solution (I : Submodule (𝓞 E) (Fin N → E)) (f : I →ₗ[𝓞 E] 𝓞 E) :
    ∃ φ : Fin N → E, ∀ y : I, ∑ n, (y : Fin N → E) n * φ n = ((f y : 𝓞 E) : E) := by
  let W : Submodule E (Fin N → E) := Submodule.span E (I : Set (Fin N → E))
  let incl : I →ₗ[𝓞 E] W :=
    { toFun := fun y => ⟨y, Submodule.subset_span y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  haveI : IsLocalizedModule (𝓞 E)⁰ incl :=
    { map_units := fun a => isUnit_end a
      surj := fun v => by
        obtain ⟨d, hd, hv⟩ := exists_smul_mem I v.2
        exact ⟨(⟨d • (v : Fin N → E), hv⟩, ⟨d, mem_nonZeroDivisors_of_ne_zero hd⟩), rfl⟩
      exists_of_eq := fun {x y} h =>
        ⟨1, by rw [one_smul, one_smul]; exact Subtype.ext (congrArg (fun z : W => (z : Fin N → E)) h)⟩ }
  let g : I →ₗ[𝓞 E] E := (Algebra.linearMap (𝓞 E) E) ∘ₗ f
  let G : W →ₗ[𝓞 E] E := IsLocalizedModule.lift (𝓞 E)⁰ incl g (fun a => isUnit_end a)
  have hG : ∀ y : I, G (incl y) = g y := fun y =>
    LinearMap.congr_fun (IsLocalizedModule.lift_comp (𝓞 E)⁰ incl g (fun a => isUnit_end a)) y
  let GE : W →ₗ[E] E := LinearMap.extendScalarsOfIsLocalization (𝓞 E)⁰ E G
  obtain ⟨F, hF⟩ := LinearMap.exists_extend GE
  refine ⟨fun n => F (fun j => if n = j then 1 else 0), fun y => ?_⟩
  have h1 : F (y : Fin N → E) = ((f y : 𝓞 E) : E) := by
    have := LinearMap.congr_fun hF (incl y)
    exact this.trans (hG y)
  rw [← h1, LinearMap.pi_apply_eq_sum_univ F (y : Fin N → E)]
  rfl
end GlobalTheory.CompanionTheory.Ar.EigLat
