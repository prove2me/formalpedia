-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SF.primOver3_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:37:03.44945+00:00
-- url     : https://prove2.me/submissions/1ae04fcf-b2d8-4548-9b54-a0bcf61268aa

import Definitions.hex_50.hex_09.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisThirdWithGenerator
import Definitions.hex_27.hex_b5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithGenerator
import Definitions.hex_3c.hex_a8.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TheoremNFiveRealAllLiftThird
import Definitions.hex_93.hex_22.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisThirdWithGenerator
import Theorems.hex_67.hex_38.Thm_Formalism_RepresentationBoundsCohomology_SF_realDisplay3_of
import Theorems.hex_2d.hex_83.Thm_Formalism_RepresentationBoundsCohomology_SF_realDisplayWA3_of
import Theorems.hex_2e.hex_2f.Thm_Formalism_RepresentationBoundsCohomology_SF_realDisplayAll3_of
import Theorems.hex_55.hex_fe.Thm_Formalism_RepresentationBoundsCohomology_SF_realDisplayAllWA3_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.T2 Formalism.RepresentationBoundsCohomology.FIN
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG IsCycOn)
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (O O' : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (e : ℕ) {X d : Type}
    [Fintype d] [DecidableEq d] (Ek Ω : Type) [Field Ek] [NumberField Ek] [Field Ω] [Algebra Ek Ω]
    [IsAlgClosure Ek Ω] (T : Subalgebra O (X → O)) (r : (Ω ≃ₐ[Ek] Ω) →* (X → Matrix d d O))
    (π : X) (t : ℕ) (ht : 1 ≤ t) (bl : d → Fin (t + 1)) (χ₁ ε : (Ω ≃ₐ[Ek] Ω) →* Oˣ) (g₀ : (Ω ≃ₐ[Ek] Ω))
    (eB e₁ s : X → Matrix d d O) (h : PrimOver ℓ O O' e Ek Ω T r π t ht bl χ₁ ε g₀ eB e₁ s) :
    PrimOver3 ℓ O O' e Ek Ω T r π t ht bl χ₁ ε g₀ eB e₁ s := by
  obtain ⟨D, hD, h1, h2, h3, h4, i1, i2, i3, i4, i5, hall⟩ := h
  refine ⟨D, hD, h1, h2, h3, h4, i1, i2, i3, i4, i5, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ Z
  obtain ⟨a1, a2, a3, a4⟩ := hall Z
  exact ⟨realDisplay3_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a1,
    realDisplayWA3_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a2,
    realDisplayAll3_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a3,
    realDisplayAllWA3_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a4⟩
end Formalism.RepresentationBoundsCohomology.SF
