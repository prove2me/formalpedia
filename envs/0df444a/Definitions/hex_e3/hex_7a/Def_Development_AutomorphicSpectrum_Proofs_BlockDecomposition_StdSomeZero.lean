-- Prove2me | Definitions.hex_e3.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdSomeZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdSomeZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T20:27:39.833961+00:00
-- url     : https://prove2.me/theorems/e37a624d-a367-529c-a877-1eee7b6a2ea5
-- title:
--   Std Some Zero
-- statement:
--   Definitions and structural lemmas for Std Some Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StdSomeZero.lean

import Mathlib
import Definitions.hex_c7.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_OB
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_c1.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToH0BijectiveOfInitial
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_39.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartBcOfNe
import Definitions.hex_f3.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmorFrFrame
import Definitions.hex_79.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfEtalePoly
import Definitions.hex_9d.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeUniversal
import Definitions.hex_db.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeExpansion
import Definitions.hex_30.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeFiltrationQuotient
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_aa.hex_51.Thm_CrystallineSemistableComparison_Pb_Site_inU_hom
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_80.hex_c1.Thm_GlobalTheory_CompanionTheory_PDSpanning_exists_sum_dpow
import Theorems.hex_a3.hex_10.Thm_GlobalTheory_CompanionTheory_PDUniv_pdPoly_universal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
namespace GlobalTheory.CompanionTheory.ChartLocBc
section Alg
end Alg
section Sub
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
def sqEquiv (a b : IdF A) (T : C) (ha : a.S T = ⊤) (hb : b.S T = ⊥) : A.obj T ≃ₗ[R] sqM a b T :=
  LinearEquiv.ofBijective
    { toFun := fun x => sqMk a b x (by rw [ha]; trivial)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨fun x y h => by
      have h' : Ideal.Quotient.mk (b.S T) x = Ideal.Quotient.mk (b.S T) y := congrArg Subtype.val h
      have := Ideal.Quotient.eq.1 h'
      rw [hb, Ideal.mem_bot] at this
      exact sub_eq_zero.1 this,
     fun ⟨z, hz⟩ => by
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨w, rfl⟩⟩
end Sub
section Poly
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ}
  {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
open CrystallineSemistableComparison.Pb.Site
theorem e_mem (B : Type) [CommRing B] (J : Ideal B) : (pq B).e 1 ∈ (pq B).ext J :=
  Ideal.mem_sup_right (Ideal.subset_span ⟨0, rfl⟩)
theorem univ_poly (T : Thick (nlFun γ p X q κ)) (hp : p ≠ 0) {T' : Thick (nlFun γ p X q κ)} (φ : T ⟶ T')
    (x : T'.B) (hx : x ∈ T'.J) :
    ∃! ψ : polyT T hp ⟶ T', polyJ T hp ≫ ψ = φ ∧ ψ.φ ((pq T.B).e 1) = x := by
  obtain ⟨F, ⟨hF1, hF2, hF3⟩, hFu⟩ := GlobalTheory.CompanionTheory.PDUniv.pdPoly_universal T.δ T'.δ φ.φ φ.dp x hx
  have hle : (pq T.B).ext T.J ≤ T'.J.comap F := Ideal.map_le_iff_le_comap.1 hF3.1
  refine ⟨descOf φ F hF1 hF3 hle, ⟨hom_ext hF1, hF2⟩, ?_⟩
  rintro ψ ⟨h1, h2⟩
  refine hom_ext ?_
  change ψ.φ = F
  exact hFu ψ.φ ⟨congrArg Thick.Hom.φ h1, h2, ψ.dp⟩
def polyS (hp : p ≠ 0) (𝒱 : Set X.Opens) : Poly (sP (St (γ := γ) (p := p) (q := q) (κ := κ) ⊤ 𝒱)) where
  P T := ⟨polyT T.obj hp, trivial, by
    obtain ⟨V, hV, h⟩ := T.property.2
    exact ⟨V, hV, inU_hom (polyJ T.obj hp) h⟩⟩
  j T := ObjectProperty.homMk (polyJ T.obj hp)
  X T := (pq T.obj.B).e 1
  X_mem T := e_mem _ _
  univ {T T'} φ x hx := by
    obtain ⟨ψ, ⟨h1, h2⟩, hu⟩ := univ_poly T.obj hp φ.hom x hx
    refine ⟨ObjectProperty.homMk ψ, ⟨ObjectProperty.hom_ext _ h1, h2⟩, ?_⟩
    rintro ψ' ⟨h3, h4⟩
    exact ObjectProperty.hom_ext _ (hu ψ'.hom ⟨congrArg (fun f => f.hom) h3, h4⟩)
  span T z := GlobalTheory.CompanionTheory.PDSpanning.exists_sum_dpow T.obj.δ z
end Poly
section Std
variable {b : Base} {L : b.Fun}
end Std
section Crit
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ}
  {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
end Crit
end GlobalTheory.CompanionTheory.ChartLocBc
noncomputable section
namespace GlobalTheory.CompanionTheory.ChartLocBc
section Main
variable {O R R' : Type} [CommRing O] [CommRing R] [CommRing R'] {I : Ideal R} {I' : Ideal R'}
  {γ : DividedPowers I} {γ' : DividedPowers I'} {p : ℕ} {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
  {κ : O →+* R ⧸ I} {κ' : O →+* R' ⧸ I'} {σ : R →+* R'}
end Main
end GlobalTheory.CompanionTheory.ChartLocBc


