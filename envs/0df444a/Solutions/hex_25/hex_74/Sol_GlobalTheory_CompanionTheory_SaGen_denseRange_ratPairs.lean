-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.denseRange_ratPairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:27:12.437621+00:00
-- url     : https://prove2.me/submissions/1b1a22e1-1666-4120-b6db-eb7e0a873472

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_c1.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseVectorPairTwoPlaces
import Theorems.hex_f8.hex_78.Thm_GlobalTheory_CompanionTheory_SaGen_denseRange_inclR_pair
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen
namespace GlobalTheory.CompanionTheory.SaGen
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ {K₁ K₂ : Type} [NontriviallyNormedField K₁] [Algebra F K₁] [NontriviallyNormedField K₂] [Algebra F K₂], DenseRange (fun f : F => (algebraMap F K₁ f, algebraMap F K₂ f)) → ∀ M : ℕ, DenseRange (fun p : (Fin M → E) × (Fin M → E) => (((incV K₁ p.1, incV K₁ p.2), (incV K₂ p.1, incV K₂ p.2)) : ((Fin M → K₁ ⊗[F] E) × (Fin M → K₁ ⊗[F] E)) × ((Fin M → K₂ ⊗[F] E) × (Fin M → K₂ ⊗[F] E)))) := by
  intro F E _ _ _ _ _ σ _ K₁ K₂ _ _ _ _ h M
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have hP : DenseRange (Pi.map fun (_ : Fin M) (x : E) =>
      ((inclR K₁ x, inclR K₂ x) : (K₁ ⊗[F] E) × (K₂ ⊗[F] E))) :=
    DenseRange.piMap fun _ => denseRange_inclR_pair h
  let g : ((Fin M → (K₁ ⊗[F] E) × (K₂ ⊗[F] E)) × (Fin M → (K₁ ⊗[F] E) × (K₂ ⊗[F] E))) →
      ((Fin M → K₁ ⊗[F] E) × (Fin M → K₁ ⊗[F] E)) × ((Fin M → K₂ ⊗[F] E) × (Fin M → K₂ ⊗[F] E)) :=
    fun q => ((fun i => (q.1 i).1, fun i => (q.2 i).1), (fun i => (q.1 i).2, fun i => (q.2 i).2))
  have hgc : Continuous g := by fun_prop
  have hgs : Function.Surjective g := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    exact ⟨(fun i => (a i, c i), fun i => (b i, d i)), rfl⟩
  exact hgs.denseRange.comp (hP.prodMap hP) hgc
end GlobalTheory.CompanionTheory.SaGen
