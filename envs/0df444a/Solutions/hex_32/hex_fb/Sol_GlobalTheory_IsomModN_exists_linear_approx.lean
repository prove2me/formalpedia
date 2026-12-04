-- Prove2me | solution 1 for GlobalTheory.IsomModN.exists_linear_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:38:37.443056+00:00
-- url     : https://prove2.me/submissions/a7582b6d-846f-48d5-a7d1-044681ef03c1

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_ad.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsIsometryModPrimePow
import Theorems.hex_52.hex_d1.Thm_GlobalTheory_IsomModN_vec_mem
import Theorems.hex_53.hex_5b.Thm_GlobalTheory_IsomModN_exists_approx
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory
open IsDedekindDomain GlobalTheory.SelfDualGenus
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.IsomModN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.IsomModN
theorem _root_.solution {L L' : Submodule (𝓞 E) (Fin r → E)} (hL : L.FG) (hL' : L'.FG) {n : ℕ}
    (hn : 0 < n) (γ : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), Matrix (Fin r) (Fin r) (LocAlg v))
    (hγ : ∀ v, ∀ x ∈ locLattice v L, γ v *ᵥ x ∈ locLattice v L') :
    ∃ f : L →ₗ[𝓞 E] L', ∀ a : L, ∀ v, ∃ u ∈ locLattice v L',
      γ v *ᵥ vec v (a : Fin r → E) = vec v (f a : Fin r → E) + n • u := by
  haveI : Module.Finite (𝓞 E) L := Module.Finite.iff_fg.2 hL
  haveI : Module.FinitePresentation (𝓞 E) L := Module.finitePresentation_of_finite _ _
  haveI : Module.Projective (𝓞 E) L := Module.Flat.projective_of_finitePresentation
  have hsurj : Function.Surjective ((LinearMap.fst (𝓞 E) L L').comp (rel L L' γ n).subtype) := by
    intro a
    obtain ⟨b, hb, h⟩ := exists_approx hL' hn (fun v => γ v *ᵥ vec v (a : Fin r → E))
      fun v => hγ v _ (vec_mem v a.2)
    exact ⟨⟨(a, ⟨b, hb⟩), h⟩, rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property _ LinearMap.id hsurj
  refine ⟨(LinearMap.snd (𝓞 E) L L').comp ((rel L L' γ n).subtype.comp s), fun a v => ?_⟩
  obtain ⟨w, hw, e⟩ := (s a).2 v
  have ha : (s a).1.1 = a := LinearMap.congr_fun hs a
  rw [ha] at e
  exact ⟨w, hw, e⟩
end GlobalTheory.IsomModN
