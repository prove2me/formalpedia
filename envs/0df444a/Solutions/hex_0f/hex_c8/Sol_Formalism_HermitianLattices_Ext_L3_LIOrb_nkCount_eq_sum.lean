-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.LIOrb.nkCount_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:15:51.898497+00:00
-- url     : https://prove2.me/submissions/a62c3bca-869e-461a-bf51-fcd703ec0206

import Definitions.hex_11.hex_71.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExtHomInjective
import Definitions.hex_f1.hex_8b.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsGlobalOfFibLocNeZero
import Definitions.hex_69.hex_72.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomMapOfEq
import Definitions.hex_f2.hex_1a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AutSubApplyMem
import Definitions.hex_4e.hex_33.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_NkCountEqSum
import Theorems.hex_f6.hex_2e.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_OrbF_exists_on_orbit
import Theorems.hex_52.hex_9a.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_OrbF_extOf_one
import Theorems.hex_dd.hex_89.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_OrbF_image_tube
import Theorems.hex_07.hex_66.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_OrbF_same_orbit
import Theorems.hex_b3.hex_9f.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_OrbF_tube_add
import Theorems.hex_bf.hex_44.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_cnt_biUnion
import Theorems.hex_77.hex_19.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_cnt_eq_nkCount
import Theorems.hex_3f.hex_9c.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_cnt_gmap
import Theorems.hex_47.hex_d1.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_finite_quot
import Theorems.hex_01.hex_40.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_pow_smul_anti
import Theorems.hex_5c.hex_05.Thm_Formalism_HermitianLattices_Ext_L3_NormResidues_finite_quot
import Theorems.hex_a2.hex_7f.Thm_Formalism_HermitianLattices_Ext_L3_exists_exact_near
import Theorems.hex_f3.hex_17.Thm_Formalism_HermitianLattices_Ext_L3_exists_isom_map_of_eq
import Theorems.hex_c8.hex_2c.Thm_Formalism_HermitianLattices_Ext_L3_idealPowerSpanBounds_finite_quot
import Theorems.hex_83.hex_c9.Thm_Formalism_HermitianLattices_Ext_L3_localizedQuotients_nkCount_locF
import Theorems.hex_f8.hex_aa.Thm_Formalism_HermitianLattices_Ext_L3_nkCount_locF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Filter
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.LIOrb
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
variable {V' : Type} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] [Module (𝓞 K) V']
  [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.LIOrb
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F) (hs : h.IsSymm) (hd : IsTotPosDef h)
    (S : VecSplit h h') {L : Submodule (𝓞 K) V}
    (hL : Submodule.IsLattice K L) (hLi : Formalism.HermitianLatticesTheory.IsIntegralLat h L) {𝔭 : Ideal (𝓞 F)}
    (h𝔭 : 𝔭.IsMaximal) {n : 𝓞 F} (hn : n ≠ 0) (hx : h S.x₀ S.x₀ = algebraMap F K (n : F))
    {s : Finset (Submodule (𝓞 K) V')} {R : Finset (Submodule (𝓞 K) V)} (hR : IsMReps S L 𝔭 s R) :
    ∀ᶠ J in atTop, ∀ᶠ k in atTop,
      nkCount h L 𝔭 k n = ∑ M ∈ R, cnt h M 𝔭 k n (tube (autSub h M) M 𝔭 J S.x₀) := by
  classical
  have hch : ∀ M : Submodule (𝓞 K) V, ∃ g : V ≃ₗ[K] V,
      M ∈ R → g ∈ Formalism.HermitianLatticesTheory.isom h ∧ Formalism.HermitianLatticesTheory.gmap g (locF 𝔭 L) = M := by
    intro M
    by_cases hM : M ∈ R
    · obtain ⟨⟨⟨g, hg, e⟩, -⟩, -⟩ := hR.1 M hM
      exact ⟨g, fun _ => ⟨hg, e⟩⟩
    · exact ⟨1, fun hM' => absurd hM' hM⟩
  choose γ hγ using hch
  obtain ⟨c₀, hc₀⟩ := exists_exact_near hK hF hs hd hL hLi h𝔭 hn ⟨S.x₀, hx⟩
  filter_upwards [eventually_ge_atTop (4 * vF 𝔭 n + eA h (locF 𝔭 L) 𝔭 + 1)] with J hJ
  filter_upwards [eventually_ge_atTop (c₀ + J)] with k hk
  have hterm : ∀ M ∈ R, cnt h M 𝔭 k n (tube (autSub h M) M 𝔭 J S.x₀) =
      cnt h (locF 𝔭 L) 𝔭 k n
        (tube (autSub h (locF 𝔭 L)) (locF 𝔭 L) 𝔭 J ((γ M).symm S.x₀)) := by
    intro M hM
    obtain ⟨hg, e⟩ := hγ M hM
    have h1 := cnt_gmap hg (locF 𝔭 L) 𝔭 k n
      (tube (autSub h (locF 𝔭 L)) (locF 𝔭 L) 𝔭 J ((γ M).symm S.x₀))
    rw [OrbF.image_tube hg, e] at h1
    exact h1
  have hst : ∀ M ∈ R, ∀ y ∈ tube (autSub h (locF 𝔭 L)) (locF 𝔭 L) 𝔭 J ((γ M).symm S.x₀),
      ∀ z ∈ ((extP K 𝔭) ^ k • locF 𝔭 L : Submodule (𝓞 K) V),
      y + z ∈ tube (autSub h (locF 𝔭 L)) (locF 𝔭 L) 𝔭 J ((γ M).symm S.x₀) :=
    fun M _ y hy z hz => OrbF.tube_add _ _ 𝔭 (by omega) _ hy hz
  have hdis : ∀ M ∈ R, ∀ M' ∈ R, M ≠ M' →
      Disjoint (tube (autSub h (locF 𝔭 L)) (locF 𝔭 L) 𝔭 J ((γ M).symm S.x₀))
        (tube (autSub h (locF 𝔭 L)) (locF 𝔭 L) 𝔭 J ((γ M').symm S.x₀)) := by
    intro M hM M' hM' hne
    rw [Set.disjoint_left]
    intro y h1 h2
    obtain ⟨hg, e⟩ := hγ M hM
    obtain ⟨hg', e'⟩ := hγ M' hM'
    have hxM := (hR.1 M hM).1.2
    have hxM' := (hR.1 M' hM').1.2
    obtain ⟨g', hg'', e''⟩ := OrbF.same_orbit hK hF hs hd S hL hLi h𝔭 hn hx hg hg'
      (by rw [e]; exact hxM) (by rw [e']; exact hxM') hJ h1 h2
    rw [e, e'] at e''
    exact hne ((hR.2 M' (hR.1 M' hM').1).unique ⟨hM, g', hg'', e''⟩
      ⟨hM', 1, one_mem _, by rw [OrbF.extOf_one, autSub_gmap_one]⟩)
  rw [Finset.sum_congr rfl hterm, ← cnt_biUnion h (locF 𝔭 L) 𝔭 k n (finite_quot hL h𝔭 k) R _ hst hdis,
    ← nkCount_locF hF h L 𝔭 h𝔭 k n]
  symm
  apply cnt_eq_nkCount
  intro y hy hyn
  obtain ⟨y', hy', hn', hclose⟩ := hc₀ k (by omega) y hy hyn
  have hy0 : y' ≠ 0 := by
    rintro rfl
    rw [map_zero] at hn'
    exact S.hx₀ (hx.trans hn'.symm)
  obtain ⟨g, hg, hgy⟩ := exists_isom_map_of_eq hK hs hd hy0 (hn'.trans hx.symm)
  have hMS : Formalism.HermitianLatticesTheory.gmap g (locF 𝔭 L) ∈ MSet S L 𝔭 := ⟨⟨g, hg, rfl⟩, ⟨y', hy', hgy⟩⟩
  obtain ⟨M₀, ⟨hM₀, g', hg', e⟩, -⟩ := hR.2 _ hMS
  obtain ⟨hγ₀, e₀⟩ := hγ M₀ hM₀
  rw [← e₀] at e
  obtain ⟨u, hu, hu'⟩ := OrbF.exists_on_orbit hs S hg hγ₀ hg' e hgy
  refine Set.mem_biUnion hM₀ ⟨u, hu, ?_⟩
  rw [hu', ← neg_sub]
  exact neg_mem (pow_smul_anti 𝔭 _ (by omega) hclose)
end Formalism.HermitianLattices.Ext.L3.LIOrb
