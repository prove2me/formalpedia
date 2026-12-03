-- Prove2me | solution 1 for Formalism.MainNotions.N.K.CoefT.h1Map_mem_locally_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:43:13.941837+00:00
-- url     : https://prove2.me/submissions/9c36ae84-b11c-4557-99c1-e0ede69e72fd

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_3e.hex_99.Def_Formalism_AdmissibleDesigns_H1MapMemLocallyConstant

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
open Finset IsLocalRing Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.GaloisCohomology
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.CoefT
open Formalism.MainNotions.N.K.ShaT
variable {R S G M M' : Type} [CommRing R] [CommRing S] [Algebra S R] [Group G]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M] [AddCommGroup M'] [Module S M']
  (ρ : Representation R G M) (ρ' : Representation S G M') (φ : M →ₗ[S] M')
  (hφ : ∀ g m, φ (ρ g m) = ρ' g (φ m))
namespace Formalism.MainNotions.N.K.CoefT
theorem _root_.solution [TopologicalSpace G] {x : H1z ρ} (hx : x ∈ lcH1 ρ) : h1MapAlt ρ ρ' φ hφ x ∈ lcH1 ρ' := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨cocycleMap ρ ρ' φ hφ c, IsLocallyConstant.comp hc φ, rfl⟩
end Formalism.MainNotions.N.K.CoefT
