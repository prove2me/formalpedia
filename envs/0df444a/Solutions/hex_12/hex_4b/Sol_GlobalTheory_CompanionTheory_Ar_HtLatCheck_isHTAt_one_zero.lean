-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtLatCheck.isHTAt_one_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:23:27.899817+00:00
-- url     : https://prove2.me/submissions/b7b32109-7ff6-4e77-8449-fd7bc37e5fbc

import Mathlib
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_17.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HtWSpanSingleton
import Theorems.hex_91.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_HtLatCheck_secVal_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtLatCheck
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
variable (M : LieModel G ξ E) (L : LB G.left) (n : ℕ) {O : Type} [CommRing O] (ρ : O →+* Module.End Ω E)
  (σ : O →+* Ω)
namespace GlobalTheory.CompanionTheory.Ar.HtLatCheck
theorem _root_.solution (q : Cpt ξ)
    (h1 : ∀ (k : Type) [Field k] [IsAlgClosed k] (i : Ω →+* k) (g : Over.mk (spMap i ≫ ξ) ⟶ G) (c : kˣ),
      Out.WeilIs G L n 1 g (unitOn c) → c = 1) : M.IsHTAt L n 1 q 0 := by
  refine ⟨Submodule.zero_mem _, ⊤, 1, trivial, fun k _ _ i xk g c h hx _ hc => ?_, fun e v _ h => ⟨0, (regAt ξ q).zero_mem, ?_⟩⟩
  · have hx1 : xk = 1 := by
      have h := MonObj.comp_one (M := G) (Over.homMk (spMap i) rfl : Over.mk (spMap i ≫ ξ) ⟶ Over.mk ξ)
      ext1
      rw [hx, ← h]; rfl
    subst hx1
    rw [secVal_one, h1 k i g c hc]; rfl
  · rw [secVal_one]; simp only [TrivSqZeroExt.snd_one, LinearMap.zero_apply, mul_zero, add_zero]
    exact (RingHom.map_zero (genMap ξ q)).symm
end GlobalTheory.CompanionTheory.Ar.HtLatCheck
