-- Prove2me | Definitions.hex_55.hex_d8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_PolyAll
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_PolyAll
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:10:57.741618+00:00
-- url     : https://prove2.me/theorems/55d8e2e1-dd6a-4b2c-9dc4-87771bf28f36
-- title:
--   Poly All
-- statement:
--   Definitions and structural lemmas for Poly All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/PolynomialSiteTraces/PolyAll.lean

import Mathlib
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_81.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeUniversalStatement
import Definitions.hex_72.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeExpansionStatement
import Definitions.hex_1b.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeFiltrationStatement
import Definitions.hex_af.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatCompEnvelopeAlgebraMapStatement
import Theorems.hex_aa.hex_51.Thm_CrystallineSemistableComparison_Pb_Site_inU_hom
import Theorems.hex_cb.hex_0b.Thm_GlobalTheory_T_divided_power_envelope_expansion
import Theorems.hex_9d.hex_e8.Thm_GlobalTheory_T_divided_power_envelope_universal
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_T_flat_comp_envelope_algebraMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.PDA
namespace CrystallineSemistableComparison.Pb.Site
theorem polyT_mem {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} (hp : p ≠ 0)
    {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
    (Q₀ : ObjectProperty (Thick (nlFun γ p X q κ))) (h : Q₀ = ⊤ ∨ Q₀ = FlatT) (𝒱 : Set X.Opens)
    (T : (St Q₀ 𝒱).FullSubcategory) : St Q₀ 𝒱 (polyT T.obj hp) := by
  refine ⟨?_, ?_⟩
  · rcases h with rfl | rfl
    · trivial
    · exact GlobalTheory.T.flat_comp_envelope_algebraMap T.obj.i T.property.1
  · obtain ⟨V, hV, hT⟩ := T.property.2
    exact ⟨V, hV, inU_hom (polyJ T.obj hp) hT⟩
def polyDesc {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} (T : Thick (nlFun γ p X q κ)) (hp : p ≠ 0)
    {T' : Thick (nlFun γ p X q κ)} (φ : T ⟶ T') (F : (pq T.B).P →+* T'.B)
    (hF : F.comp (algebraMap T.B (pq T.B).P) = φ.φ) (hFd : IsDPMorphism (eta T.δ) T'.δ F)
    (hle : (pq T.B).ext T.J ≤ T'.J.comap F) : polyT T hp ⟶ T' :=
  descOf φ F hF hFd hle
def polyAll {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} (hp : p ≠ 0)
    {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
    (Q₀ : ObjectProperty (Thick (nlFun γ p X q κ))) (h : Q₀ = ⊤ ∨ Q₀ = FlatT) (𝒱 : Set X.Opens) :
    Poly (sP (St Q₀ 𝒱)) where
  P T := ⟨polyT T.obj hp, polyT_mem hp Q₀ h 𝒱 T⟩
  j T := ObjectProperty.homMk (polyJ T.obj hp)
  X T := (pq T.obj.B).e 1
  X_mem T := Ideal.mem_sup_right (Ideal.subset_span ⟨0, rfl⟩)
  univ {T T'} φ x hx := by
    obtain ⟨F, ⟨hF, hF1, hFd⟩, hFu⟩ := GlobalTheory.T.divided_power_envelope_universal T.obj.δ T'.obj.δ φ.hom.φ φ.hom.dp x hx
    have hle : (pq T.obj.B).ext T.obj.J ≤ T'.obj.J.comap F := Ideal.map_le_iff_le_comap.1 hFd.1
    refine ⟨ObjectProperty.homMk (polyDesc T.obj hp φ.hom F hF hFd hle), ?_, ?_⟩
    · refine And.intro ?_ ?_
      · ext1
        exact CrystallineSemistableComparison.Pb.hom_ext hF
      · exact hF1
    · rintro ψ ⟨h1, h2⟩
      ext1
      refine CrystallineSemistableComparison.Pb.hom_ext ?_
      refine hFu ψ.hom.φ ⟨?_, h2, ψ.hom.dp⟩
      exact congrArg (fun f => f.hom.φ) h1
  span T z := GlobalTheory.T.divided_power_envelope_expansion T.obj.δ z
end CrystallineSemistableComparison.Pb.Site


