-- Prove2me | solution 1 for P2M_Formalism_RepresentationBoundsCohomology_FIN_finite_H1V__dec_b921460922e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:25:47.467157+00:00
-- url     : https://prove2.me/submissions/08d2b7c0-2f09-4578-9149-b3ce0aaf940b

import Definitions.hex_03.hex_6f.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapLiftEveryThirdPlace
import Definitions.hex_4e.hex_b7.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TopAll
import Definitions.hex_3c.hex_a8.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TheoremNFiveRealAllLiftThird
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_38.hex_d8.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_t2
import Theorems.hex_e2.hex_35.Thm_P2M_ReciprocityTheory_ChartRestriction_T2_j__span_iso_41301ae96fc7
import Theorems.hex_47.hex_7d.Thm_ReciprocityTheory_ChartRestriction_T2_exists_dec_equiv
import Theorems.hex_e0.hex_61.Thm_ReciprocityTheory_ChartRestriction_T2_finite_H1_of_iso
import Theorems.hex_e0.hex_6c.Thm_ReciprocityTheory_ChartRestriction_T2_inv_smul_smul_frac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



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
    (hO : PadicCoeff ℓ O) (hF : FracTop O) (hcyc : IsCycG ℓ ε) (hε : ∀ g, D.ε g = ε g) (hD : RealLat D) :
    Module.Finite (FractionRing O) (H1 D.ρT') := by
  obtain ⟨K, hK, i, h1, -, -⟩ := ReciprocityTheory.ChartRestriction.T2.exists_dec_equiv (F := Ek) Aw hp
  have hεD : D.ε = ε.comp (Aw.decompositionSubgroup Ek).subtype := by
    ext g; simp [hε g]
  have hcw : IsCycOn ℓ (Aw.decompositionSubgroup Ek) (ε.comp (Aw.decompositionSubgroup Ek).subtype) :=
    fun g n ζ h => hcyc g.1 n ζ h
  have hcD : ReciprocityTheory.ChartRestriction.T2.IsCyc ℓ K (ReciprocityTheory.ChartRestriction.T2.carry i D.ε) := h1 O D.ε (hεD ▸ hcw)
  have hD' : ReciprocityTheory.ChartRestriction.T2.RealLatG i D :=
    ⟨hcD, hD.lat, hD.perf, hD.contT, hD.openT, hD.t2, hD.t2', hD.cs, hD.cs'⟩
  have hfin : Module.Finite O (H1 D.ρTl') := ReciprocityTheory.ChartRestriction.T2.finite_H1_of_iso hK hO i hD'
  have hspan : ∀ y : H1 D.ρT', ∃ c : O, c ≠ 0 ∧ c • y ∈ LinearMap.range D.j' :=
    ReciprocityTheory.ChartRestriction.T2.j'_span_iso hO hF i hD'
  obtain ⟨s, hs⟩ : (LinearMap.range D.j').FG := by
    rw [LinearMap.range_eq_map]; exact Submodule.FG.map _ Module.Finite.fg_top
  refine ⟨⟨s, eq_top_iff.2 fun y _ => ?_⟩⟩
  obtain ⟨c, hc, hy⟩ := hspan y
  rw [← hs] at hy
  have hy' : c • y ∈ Submodule.span (FractionRing O) (s : Set (H1 D.ρT')) :=
    Submodule.span_le_restrictScalars O (FractionRing O) _ hy
  rw [← ReciprocityTheory.ChartRestriction.T2.inv_smul_smul_frac hc y]
  exact Submodule.smul_mem _ _ hy'
end Formalism.RepresentationBoundsCohomology.FIN
