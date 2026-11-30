-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTw.dual_epi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:24:47.880874+00:00
-- url     : https://prove2.me/submissions/6a558918-307f-432e-b9e2-ca0f0c2249bb

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_0a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMap
import Definitions.hex_72.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptCompare
import Theorems.hex_62.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_dual_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieTw
variable {K L : Type} [Field K] [Field L]
namespace GlobalTheory.CompanionTheory.Ar.LieTw
theorem _root_.solution (f : K →+* L) : Epi (spMap (dualMap f)) := by
  refine ⟨fun {W} u v h => ?_⟩
  haveI : Subsingleton (Sp (DualNumber K)) := (dual_sub : Subsingleton (PrimeSpectrum (DualNumber K)))
  obtain ⟨y⟩ : Nonempty (PrimeSpectrum (DualNumber L)) := inferInstance
  let y' : Sp (DualNumber L) := y
  let pt : Sp (DualNumber K) := spMap (dualMap f) y'
  have huv : u pt = v pt := by
    have := congrArg (fun w => w y') h
    simpa using this
  obtain ⟨U, hU, hmem, -⟩ := exists_isAffineOpen_mem_and_subset (x := u pt) (U := ⊤) trivial
  have hu : Set.range u ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z pt]
    simpa using hmem
  have hv : Set.range v ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z pt, ← huv]
    simpa using hmem
  haveI : IsAffine U.toScheme := hU
  have hu' := IsOpenImmersion.lift_fac U.ι u hu
  have hv' := IsOpenImmersion.lift_fac U.ι v hv
  rw [← hu', ← hv']
  congr 1
  apply ext_of_isAffine
  have e : spMap (dualMap f) ≫ IsOpenImmersion.lift U.ι u hu = spMap (dualMap f) ≫ IsOpenImmersion.lift U.ι v hv := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, hu', hv', h]
  have e' := congrArg Scheme.Hom.appTop e
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at e'
  have hinj : Mono (spMap (dualMap f)).appTop := by
    have hn := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (dualMap f))
    have hm : Mono (CommRingCat.ofHom (dualMap f)) := by
      apply ConcreteCategory.mono_of_injective
      intro a b hab
      have h1 := congrArg TrivSqZeroExt.fst hab
      have h2 := congrArg TrivSqZeroExt.snd hab
      ext
      · exact f.injective (by simpa [dualMap] using h1)
      · exact f.injective (by simpa [dualMap] using h2)
    have hm2 : Mono ((spMap (dualMap f)).appTop ≫ (Scheme.ΓSpecIso _).hom) := by
      rw [show (spMap (dualMap f)).appTop ≫ (Scheme.ΓSpecIso _).hom = _ from hn]
      exact mono_comp _ _
    exact mono_of_mono _ (Scheme.ΓSpecIso _).hom
  exact (cancel_mono _).1 e'
end GlobalTheory.CompanionTheory.Ar.LieTw
