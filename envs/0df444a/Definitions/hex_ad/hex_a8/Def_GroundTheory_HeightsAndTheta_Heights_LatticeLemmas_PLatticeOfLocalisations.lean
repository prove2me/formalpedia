-- Prove2me | Definitions.hex_ad.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLatticeOfLocalisations
-- name    : GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLatticeOfLocalisations
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T15:25:37.369399+00:00
-- url     : https://prove2.me/theorems/ada86c8b-0f26-5fb6-82c8-02b26f4373a9
-- title:
--   PLattice Of Localisations
-- statement:
--   Definitions and structural lemmas for PLattice Of Localisations, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/LatticeLemmas/PLatticeOfLocalisations.lean

import Mathlib
import Definitions.hex_8c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_Statements
import Definitions.hex_a0.hex_c8.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_AlgebraMapFMemLocIntegers
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LatticeLemmas
open NumberField TensorProduct IsDedekindDomain Submodule
open GroundTheory.Heights₂.Heights
noncomputable section
namespace LatticeOfLocalisations
variable {K : Type*} [Field K] [NumberField K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
set_option linter.unusedSectionVars false
section Place
variable (v : HeightOneSpectrum (𝓞 K))
def intCoords {ι : Type*} (e : Module.Basis ι K V) :
    Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V) where
  carrier := {w | ∀ i, (Algebra.TensorProduct.basis (v.adicCompletion K) e).repr w i ∈
    v.adicCompletionIntegers K}
  add_mem' hw hz i := by rw [map_add, Finsupp.add_apply]; exact add_mem (hw i) (hz i)
  zero_mem' i := by rw [map_zero, Finsupp.zero_apply]; exact zero_mem _
  smul_mem' o w hw i := by
    rw [← algebraMap_smul (v.adicCompletion K) o w, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_mem o.2 (hw i)
end Place
end LatticeOfLocalisations
end
end GroundTheory.Heights₂.Heights.LatticeLemmas


