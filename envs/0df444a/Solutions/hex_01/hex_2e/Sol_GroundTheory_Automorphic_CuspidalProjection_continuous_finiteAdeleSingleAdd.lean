-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalProjection.continuous_finiteAdeleSingleAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:57:21.765077+00:00
-- url     : https://prove2.me/submissions/f4cc1281-624f-4b5c-a27c-817db37e4ea5

import Mathlib
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_8c.hex_93.Def_GroundTheory_AutomorphicForms_CuspidalProjection_ContinuousFiniteAdeleSingleAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalProjection
open Reduction AutomorphicForm CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Automorphic.CuspidalProjection
theorem _root_.solution :
    Continuous (GroundTheory.Global.finiteAdeleSingleAdd (K := K) v) := by
  classical
  have hle : (Filter.cofinite : Filter (HeightOneSpectrum (𝓞 K))) ≤ 𝓟 {v}ᶜ := by
    rw [Filter.le_principal_iff, Filter.mem_cofinite, compl_compl]
    exact Set.finite_singleton v
  let g : v.adicCompletion K → RestrictedProduct (fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K)
      (fun w => (w.adicCompletionIntegers K : Set (w.adicCompletion K))) (𝓟 {v}ᶜ) := fun x =>
    ⟨Pi.single (M := fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K) v x,
      Filter.eventually_principal.2 fun w hw => by
        rw [Pi.single_eq_of_ne (Set.mem_compl_singleton_iff.1 hw)]
        exact zero_mem _⟩
  have hs : Continuous fun x : v.adicCompletion K =>
      Pi.single (M := fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K) v x :=
    continuous_single v
  have hg : Continuous g := RestrictedProduct.continuous_rng_of_principal.2 hs
  have heq : (GroundTheory.Global.finiteAdeleSingleAdd (K := K) v : v.adicCompletion K → _) =
      RestrictedProduct.inclusion _ _ hle ∘ g := by
    funext x
    rfl
  rw [heq]
  exact (RestrictedProduct.continuous_inclusion hle).comp hg
end GroundTheory.Automorphic.CuspidalProjection
