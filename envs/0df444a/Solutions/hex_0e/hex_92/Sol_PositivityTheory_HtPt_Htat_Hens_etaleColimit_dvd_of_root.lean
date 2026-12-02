-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.etaleColimit.dvd_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:02:23.575271+00:00
-- url     : https://prove2.me/submissions/a6e1e17a-e616-432c-b88f-38b12542efb1

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
import Theorems.hex_0d.hex_c7.Thm_PositivityTheory_HtPt_Htat_Hens_stage_inj
import Theorems.hex_44.hex_94.Thm_PositivityTheory_HtPt_Htat_Hens_stage_int
import Theorems.hex_09.hex_e1.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_exists_hom_eq_of_of_eq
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
open CategoryTheory Polynomial IsLocalRing TensorProduct
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
open PointedEtale
variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K]
variable [IsDomain R]
variable [IsIntegrallyClosed R]
namespace PositivityTheory.HtPt.Htat.Hens.etaleColimit
theorem _root_.solution {r : R} (hr : r ≠ 0) {h : etaleColimit R K} {p : (etaleColimit R K)[X]} (hp : p.Monic)
    (hz : (p.scaleRoots (algebraMap R _ r)).eval h = 0) : ∃ y, h = algebraMap R _ r * y := by
  obtain ⟨X₁, q₁, hq₁, rfl⟩ := exists_monic_lift p hp
  obtain ⟨X₂, x₂, rfl⟩ := exists_of h
  let X := tensor X₁ X₂
  let q : X.carrier[X] := q₁.map (inl X₁ X₂).alg.toRingHom
  have hq : q.Monic := hq₁.map _
  let x : X := (inr X₁ X₂).alg x₂
  have e1 : q.map (of X) = q₁.map (of X₁) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext fun a => of_map (inl X₁ X₂) a
  have e2 : of X x = of X₂ x₂ := of_map _ _
  have sc : ∀ {A B : Type} [CommRing A] [CommRing B] [Nontrivial B] (φ : A →+* B) (q : A[X]) (_ : q.Monic) (s a : A),
      φ ((q.scaleRoots s).eval a) = ((q.map φ).scaleRoots (φ s)).eval (φ a) := fun φ q hq s a => by
    rw [← map_scaleRoots _ _ _ (by rw [hq.leadingCoeff, map_one]; exact one_ne_zero), Polynomial.eval_map, eval₂_at_apply]
  have h0 : of X ((q.scaleRoots (algebraMap R X r)).eval x) = of X 0 := by
    rw [sc _ _ hq, e1, e2, of_algebraMap, hz, map_zero]
  obtain ⟨Y, g, hg⟩ := exists_hom_eq_of_of_eq h0
  have : Nontrivial Y := (of Y).domain_nontrivial
  have : Nontrivial (Y ⊗[R] FractionRing R) := (stage_inj (R := R) (S := Y)).nontrivial
  rw [map_zero] at hg
  let ι := algebraMap Y (Y ⊗[R] FractionRing R)
  let t : Y ⊗[R] FractionRing R := 1 ⊗ₜ (algebraMap R (FractionRing R) r)⁻¹
  have hrt : ι (algebraMap R Y r) * t = 1 := by
    have hr' : algebraMap R (FractionRing R) r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R _)).2 hr
    simp only [ι, t, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [Algebra.algebraMap_eq_smul_one, smul_tmul, Algebra.smul_def, mul_inv_cancel₀ hr']
    rfl
  let q' : Y.carrier[X] := q.map g.alg.toRingHom
  have hq' : q'.Monic := hq.map _
  have h1 : (q'.scaleRoots (algebraMap R Y r)).eval (g.alg x) = 0 := by
    have := sc g.alg.toRingHom q hq (algebraMap R X r) x
    rw [show g.alg.toRingHom (algebraMap R X r) = algebraMap R Y r from g.alg.commutes r] at this
    exact this.symm.trans hg
  have hi : IsIntegral Y (ι (g.alg x) * t) := by
    refine ⟨q', hq', ?_⟩
    have h2 := scaleRoots_eval₂_mul (p := q') ι (ι (g.alg x) * t) (algebraMap R Y r)
    rw [show ι (algebraMap R Y r) * (ι (g.alg x) * t) = ι (g.alg x) by linear_combination ι (g.alg x) * hrt,
      eval₂_at_apply, h1, map_zero] at h2
    exact ((IsUnit.of_mul_eq_one _ hrt).pow _).mul_right_eq_zero.1 h2.symm
  obtain ⟨y, hy⟩ := stage_int hi
  have h3 : g.alg x = algebraMap R Y r * y := stage_inj (R := R) (by
    rw [map_mul, hy]
    show ι _ = ι _ * _
    linear_combination (-ι (g.alg x)) * hrt)
  exact ⟨of Y y, by rw [← e2, ← of_map g, h3, map_mul, of_algebraMap]⟩
end PositivityTheory.HtPt.Htat.Hens.etaleColimit
