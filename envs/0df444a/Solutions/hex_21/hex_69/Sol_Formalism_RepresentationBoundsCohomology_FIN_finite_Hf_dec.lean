-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.FIN.finite_Hf_dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:52.587233+00:00
-- url     : https://prove2.me/submissions/c1c234d2-a010-4bb7-aa93-7bb2f3085dac

import Definitions.hex_03.hex_6f.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapLiftEveryThirdPlace
import Definitions.hex_4e.hex_b7.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TopAll
import Definitions.hex_3c.hex_a8.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TheoremNFiveRealAllLiftThird
import Theorems.hex_3d.hex_b1.Thm_P2M_Formalism_RepresentationBoundsCohomology_FIN_finite_H1V__dec_b921460922e3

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
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.FIN
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.T2
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG IsCycOn)
namespace Formalism.RepresentationBoundsCohomology.FIN
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
    [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
    {VT VT' : Type}
    [AddCommGroup VT] [Module O VT] [TopologicalSpace VT] [IsTopologicalAddGroup VT]
    [ContinuousSMul O VT] [Module (FractionRing O) VT] [IsScalarTower O (FractionRing O) VT]
    [AddCommGroup VT'] [Module O VT'] [TopologicalSpace VT'] [IsTopologicalAddGroup VT']
    [ContinuousSMul O VT'] [Module (FractionRing O) VT'] [IsScalarTower O (FractionRing O) VT']
    {Ek Ω : Type} [Field Ek] [NumberField Ek] [Field Ω] [Algebra Ek Ω] [IsAlgClosure Ek Ω]
    (Aw : ValuationSubring Ω) (hp : Aw.valuation (ℓ : Ω) < 1)
    (D : LatData O (Aw.decompositionSubgroup Ek) VT VT') (ε : (Ω ≃ₐ[Ek] Ω) →* Oˣ)
    [Module (FractionRing O) (H1 D.ρT')] [IsScalarTower O (FractionRing O) (H1 D.ρT')]
    (hO : PadicCoeff ℓ O) (hF : FracTop O) (hcyc : IsCycG ℓ ε) (hε : ∀ g, D.ε g = ε g) (hD : RealLat D)
    (Hf : Submodule (FractionRing O) (H1 D.ρT')) : Module.Finite (FractionRing O) Hf := by
  haveI := finite_H1V'_dec ℓ Aw hp D ε hO hF hcyc hε hD
  infer_instance
end Formalism.RepresentationBoundsCohomology.FIN
