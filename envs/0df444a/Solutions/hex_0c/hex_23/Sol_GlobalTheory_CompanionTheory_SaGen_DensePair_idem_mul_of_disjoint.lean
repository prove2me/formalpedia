-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.DensePair.idem_mul_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:58:42.461876+00:00
-- url     : https://prove2.me/submissions/62f3dc6b-c272-4b23-a256-27c30defa2fd

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_f8.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseDiagonalTwoPlaces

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.DensePair
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SaGen.DensePair
theorem _root_.solution {A₁ B₁ : Finset (InfinitePlace F)} {A₂ B₂ : Finset (HeightOneSpectrum (𝓞 F))}
    {a b : AF F} (ha : IsPlacesIdem A₁ A₂ a) (hb : IsPlacesIdem B₁ B₂ b) (h₁ : Disjoint A₁ B₁)
    (h₂ : Disjoint A₂ B₂) : a * b = 0 := by
  refine adele_ext ?_ (finAdele_ext fun v => ?_)
  · rw [map_mul, map_zero]
    funext w
    change fstA F a w * fstA F b w = 0
    by_cases hw : w ∈ A₁
    · rw [hb.2.1 w (Finset.disjoint_left.1 h₁ hw), mul_zero]
    · rw [ha.2.1 w hw, zero_mul]
  · rw [map_mul, map_mul, map_zero, map_zero]
    by_cases hv : v ∈ A₂
    · rw [hb.2.2.2 v (Finset.disjoint_left.1 h₂ hv), mul_zero]
    · rw [ha.2.2.2 v hv, zero_mul]
end GlobalTheory.CompanionTheory.SaGen.DensePair
