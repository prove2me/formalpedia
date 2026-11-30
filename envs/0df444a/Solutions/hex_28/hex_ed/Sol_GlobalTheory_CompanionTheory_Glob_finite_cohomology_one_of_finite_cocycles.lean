-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Glob.finite_cohomology_one_of_finite_cocycles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:55:12.185133+00:00
-- url     : https://prove2.me/submissions/b9ccb8fb-3656-4b33-b683-28256adbdda0

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_4c.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1OfFiniteCrossedHoms
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_CompanionTheory_Glob_oneCochainFun_injective
import Theorems.hex_60.hex_63.Thm_GlobalTheory_CompanionTheory_Glob_oneCochainFun_isLocallyConstant
import Theorems.hex_11.hex_a6.Thm_GlobalTheory_CompanionTheory_Glob_oneCochainFun_cocycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Glob
open NumberField IsDedekindDomain CategoryTheory GroundTheory.ProfCoh ReciprocityTheory.Gal Formalism.ConjugateSelfDual
namespace GlobalTheory.CompanionTheory.Glob
theorem _root_.solution :
    ∀ (k G : Type) [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (A : Rep.{0} k G) [IsDiscreteRep A],
      {f : G → A.V | IsLocallyConstant f ∧ ∀ g h : G, f (g * h) = f g + A.ρ g (f h)}.Finite →
        Finite (cohomology A 1) := by
  intro k G _ _ _ _ A _ hfin
  have hd : ∀ z : (cochainsComplex A).cycles 1,
      (dLocallyConstant A 1).hom (((cochainsComplex A).iCycles 1).hom z) = 0 := by
    intro z
    have h1 : (cochainsComplex A).iCycles 1 ≫ (cochainsComplex A).d 1 (1 + 1) = 0 :=
      (cochainsComplex A).iCycles_d 1 (1 + 1)
    rw [cochainsComplex_d] at h1
    exact congrArg (fun φ => φ.hom z) h1
  have hinj : Function.Injective ((cochainsComplex A).iCycles 1).hom :=
    (ModuleCat.mono_iff_injective ((cochainsComplex A).iCycles 1)).1 inferInstance
  have hS : ∀ z : (cochainsComplex A).cycles 1,
      oneCochainFun A (((cochainsComplex A).iCycles 1).hom z) ∈
        {f : G → A.V | IsLocallyConstant f ∧ ∀ g h : G, f (g * h) = f g + A.ρ g (f h)} :=
    fun z => ⟨oneCochainFun_isLocallyConstant A _, oneCochainFun_cocycle A _ (hd z)⟩
  have hFin : Finite ((cochainsComplex A).cycles 1) := by
    haveI := hfin.to_subtype
    exact Finite.of_injective (fun z => (⟨_, hS z⟩ :
        {f : G → A.V | IsLocallyConstant f ∧ ∀ g h : G, f (g * h) = f g + A.ρ g (f h)}))
      (fun z₁ z₂ hz => hinj (oneCochainFun_injective A (congrArg Subtype.val hz)))
  have hepi : Epi ((cochainsComplex A).homologyπ 1) := inferInstance
  have hsurj : Function.Surjective ((cochainsComplex A).homologyπ 1).hom :=
    (ModuleCat.epi_iff_surjective ((cochainsComplex A).homologyπ 1)).1 hepi
  exact Finite.of_surjective _ hsurj
end GlobalTheory.CompanionTheory.Glob
