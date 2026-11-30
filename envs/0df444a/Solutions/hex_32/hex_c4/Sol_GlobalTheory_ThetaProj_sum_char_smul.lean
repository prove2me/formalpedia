-- Prove2me | solution 1 for GlobalTheory.ThetaProj.sum_char_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:23:41.892486+00:00
-- url     : https://prove2.me/submissions/04b03199-5784-480d-a9fd-74d6d1522595

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSysFFMemFinitePerpProj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ThetaProj
namespace GlobalTheory.ThetaProj
theorem _root_.solution {o M U : Type} [CommRing o] [IsDomain o] [AddCommGroup M] [Module o M]
    [AddCommGroup U] [Fintype U] {N : ℕ} [NeZero N] [Fintype (U →+ ZMod N)]
    (χ : AddChar (ZMod N) o) (hχ : ∀ a, χ a = 1 → a = 0) (ρ : U → M)
    (hρ : ∀ u, (∀ ψ : U →+ ZMod N, ψ u = 0) → ρ u = ρ 0) :
    ∑ ψ : U →+ ZMod N, ∑ u, χ (-ψ u) • ρ u = (Fintype.card U : o) • ρ 0 := by
  have h1 : ∀ u, (∑ ψ : U →+ ZMod N, χ (-ψ u)) • ρ u
      = (∑ ψ : U →+ ZMod N, χ (-ψ u)) • ρ 0 := fun u => by
    by_cases hu : ∀ ψ : U →+ ZMod N, ψ u = 0
    · rw [hρ u hu]
    · obtain ⟨ψ, hψ⟩ := not_forall.mp hu
      have : χ.compAddMonoidHom (-(AddMonoidHom.eval u : (U →+ ZMod N) →+ ZMod N)) ≠ 1 := by
        intro h
        have := DFunLike.congr_fun h ψ
        exact hψ (neg_eq_zero.mp (hχ _ this))
      have h0 : ∑ ψ : U →+ ZMod N, χ (-ψ u) = 0 := AddChar.sum_eq_zero_of_ne_one this
      rw [h0, zero_smul, zero_smul]
  have h2 : ∀ ψ : U →+ ZMod N, ψ ≠ 0 → ∑ u, χ (-ψ u) = 0 := fun ψ hψ => by
    have : χ.compAddMonoidHom (-ψ) ≠ 1 := by
      intro h
      apply hψ
      ext u
      have := DFunLike.congr_fun h u
      exact neg_eq_zero.mp (hχ _ this)
    exact AddChar.sum_eq_zero_of_ne_one this
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h1]
  rw [← Finset.sum_smul, Finset.sum_comm,
    Finset.sum_eq_single (0 : U →+ ZMod N) (fun ψ _ => h2 ψ) (by simp)]
  simp
end GlobalTheory.ThetaProj
