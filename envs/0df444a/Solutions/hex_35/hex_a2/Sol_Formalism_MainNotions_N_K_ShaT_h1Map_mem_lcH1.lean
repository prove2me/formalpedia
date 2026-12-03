-- Prove2me | solution 1 for Formalism.MainNotions.N.K.ShaT.h1Map_mem_lcH1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:50:13.774516+00:00
-- url     : https://prove2.me/submissions/d01b45ac-5812-4e25-bec4-5e08dc4866ac

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_a3.hex_60.Def_Formalism_AdmissibleDesigns_SmulEval
import Definitions.hex_8e.hex_ff.Def_Formalism_AdmissibleDesigns_H1MapMemLcH1
import Theorems.hex_01.hex_05.Thm_Formalism_MainNotions_N_K_ShaT_h1Map_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.ShaT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.MainNotions.N.K.QS Formalism.RepresentationBoundsCohomology.FIN
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {R G M M' : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  (ρ : Representation R G M) (ρ' : Representation R G M') (φ : M →ₗ[R] M')
  (hφ : ∀ g m, φ (ρ g m) = ρ' g (φ m))
namespace Formalism.MainNotions.N.K.ShaT
theorem _root_.solution [TopologicalSpace G] {x : H1z ρ} (hx : x ∈ lcH1 ρ) : h1Map ρ ρ' φ hφ x ∈ lcH1 ρ' := by
  unfold lcH1 at hx ⊢
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨continuousCocycleMap ρ ρ' φ hφ c, ?_, ?_⟩
  · show IsLocallyConstant (φ ∘ (c : G → M))
    exact hc.comp φ
  · first
      | exact (h1Map_mk ρ ρ' φ hφ c).symm
      | rfl
end Formalism.MainNotions.N.K.ShaT
