-- Prove2me | solution 1 for UpperTheory.HF.LocStab.exists_aut_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:37:51.959821+00:00
-- url     : https://prove2.me/submissions/a5c75402-ee61-4d95-9df1-90d97f6a74c8

import Mathlib
import Definitions.hex_36.hex_50.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LocStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open UpperTheory UpperTheory.HF UpperTheory.HF.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.HF.LocStab
theorem _root_.solution (c : E →+* PadicAlgCl l) [IsGalois ℚ E] (α : E)
    {r : PadicAlgCl l} (hr : aeval r (minpoly ℚ_[l] (c α)) = 0) :
    ∃ s : E ≃ₐ[ℚ] E, c (s α) = r := by
  have hmin : minpoly ℚ (c α) = minpoly ℚ α :=
    minpoly.algHom_eq c.toRatAlgHom c.injective α
  have hdvd := minpoly.dvd_map_of_isScalarTower ℚ ℚ_[l] (c α)
  have hr' : aeval r (minpoly ℚ α) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    have : aeval r (map (algebraMap ℚ ℚ_[l]) (minpoly ℚ (c α))) = 0 := by
      rw [hq, map_mul, hr, zero_mul]
    rwa [aeval_map_algebraMap, hmin] at this
  have hsplit : (map (algebraMap ℚ E) (minpoly ℚ α)).Splits := Normal.splits inferInstance α
  have hne : minpoly ℚ α ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)
  have hmem : r ∈ (minpoly ℚ α).rootSet (PadicAlgCl l) := mem_rootSet.2 ⟨hne, hr'⟩
  rw [← hsplit.image_rootSet c.toRatAlgHom] at hmem
  obtain ⟨e, he, rfl⟩ := hmem
  obtain ⟨s, hs⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ) (L := E)
    (Algebra.IsAlgebraic.isAlgebraic α) (mem_rootSet.1 he).2
  exact ⟨s, by rw [hs]; rfl⟩
end UpperTheory.HF.LocStab
