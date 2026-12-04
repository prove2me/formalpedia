-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NlZar.locMod_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:47:43.036177+00:00
-- url     : https://prove2.me/submissions/1cc1ab78-62a9-44c9-af65-9bc5baafc2e7

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
import Theorems.hex_b4.hex_83.Thm_GlobalTheory_CompanionTheory_NlZar_sq_surj
import Theorems.hex_0b.hex_40.Thm_GlobalTheory_CompanionTheory_NlZar_sq_ker
import Theorems.hex_6e.hex_86.Thm_GlobalTheory_CompanionTheory_NlZar_map_surj
import Theorems.hex_b2.hex_c5.Thm_GlobalTheory_CompanionTheory_NlZar_map_ker
import Theorems.hex_9d.hex_de.Thm_GlobalTheory_CompanionTheory_NlZar_unit_locO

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
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NlZar
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
variable {Q : ObjectProperty (Thick (nlFun γ p X q κ))} {hl : ∀ (T : Thick (nlFun γ p X q κ)) (a : T.B), Q T → Q (locN T a)}
namespace GlobalTheory.CompanionTheory.NlZar
theorem _root_.solution {a b : IdF (sP Q).A} (ha : LocI hl a) (hb : LocI hl b) (T' : Q.FullSubcategory) {m : ℕ}
    (f : Fin m → T'.obj.B) (hf : Ideal.span (Set.range f) = ⊤) :
    Nonempty (CrystallineSemistableComparison.B.LocMod (sq a b) T' (fun S => locO hl T' (∏ k ∈ S, f k)) (fun S => locOHom hl T' (∏ k ∈ S, f k))) :=
  ⟨(sqAct a b).locMod T' f hf _ _ (fun S k hk => unit_locO T' f S k hk)
    (fun S y => sq_surj a b (locOHom hl T' (∏ k ∈ S, f k)) (∏ k ∈ S, f k)
      (fun y hy => map_surj (∏ k ∈ S, f k) (a.S T') y (by
        have e := ha T' (∏ k ∈ S, f k)
        exact e.le hy)) y)
    (fun S x hx => sq_ker a b (locOHom hl T' (∏ k ∈ S, f k)) (∏ k ∈ S, f k)
      (fun x hx => map_ker (∏ k ∈ S, f k) (b.S T') x (by
        have e := hb T' (∏ k ∈ S, f k)
        exact e.le hx)) x hx)⟩
end GlobalTheory.CompanionTheory.NlZar
