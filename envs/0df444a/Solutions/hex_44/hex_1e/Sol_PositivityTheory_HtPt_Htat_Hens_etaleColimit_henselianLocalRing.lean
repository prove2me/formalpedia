-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.etaleColimit.henselianLocalRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:02:24.372218+00:00
-- url     : https://prove2.me/submissions/cfe9f8d7-617e-4ac2-9467-6a1b86dcaa8b

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Theorems.hex_13.hex_ca.Thm_PositivityTheory_HtPt_Htat_Hens_PointedEtale_exists_hom_root
import Theorems.hex_1a.hex_0d.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_maximalIdeal_eq
import Theorems.hex_ec.hex_79.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_exists_monic_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
open PointedEtale
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
variable {R K}
namespace PositivityTheory.HtPt.Htat.Hens.etaleColimit
theorem _root_.solution (hK : Function.Surjective (toK : etaleColimit R K →+* K)) :
    HenselianLocalRing (etaleColimit R K) := by
  refine ((HenselianLocalRing.TFAE (etaleColimit R K)).out 0 2).2 ?_
  intro K' _ φ hφ F hF a₀ h₁ h₂

  have hker : RingHom.ker φ = RingHom.ker toK := by
    rw [← maximalIdeal_eq, ← IsLocalRing.ker_eq_maximalIdeal φ hφ]
  let e : K' ≃+* K := (RingHom.quotientKerEquivOfSurjective hφ).symm.trans
    ((Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hK))
  have he : ∀ y, e (φ y) = toK y := by
    intro y
    simp [e]
  obtain ⟨X, q, hq, rfl⟩ := exists_monic_lift F hF
  have hc : (toK.comp (of X)) = X.pt.toRingHom := by ext x; simp
  have hφ' : (e : K' →+* K).comp φ = toK := RingHom.ext he
  have key : ∀ p : X[X], p.eval₂ X.pt.toRingHom (e a₀) = e ((p.map (of X)).eval₂ φ a₀) := by
    intro p
    rw [← RingEquiv.coe_toRingHom, hom_eval₂, eval₂_map, hφ', hc]
  obtain ⟨Y, f, b, hb, hbY⟩ := X.exists_hom_root q hq (e a₀)
    (by rw [key, h₁, map_zero])
    (by rw [key, ← derivative_map]; exact (map_ne_zero e).2 h₂)
  have hXY : of X = (of Y).comp f.alg.toRingHom := by
    ext x
    exact (of_map f x).symm
  refine ⟨of Y b, ?_, ?_⟩
  · rw [IsRoot, Polynomial.eval_map, hXY, ← hom_eval₂, hb, map_zero]
  · apply e.injective
    rw [he, toK_of, hbY]
end PositivityTheory.HtPt.Htat.Hens.etaleColimit
