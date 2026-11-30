-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.ramIdx_dvd_insepDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:31:53.48686+00:00
-- url     : https://prove2.me/submissions/92d4f150-ce51-4bb3-98c0-b295df528d1c

import Mathlib
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Theorems.hex_c2.hex_0a.Thm_GroundTheory_Arith_Abelian_Isogeny_exists_ordPoint_eq_ite
import Theorems.hex_85.hex_56.Thm_GroundTheory_Arith_Abelian_Isogeny_exists_comap_eq_pow
import Theorems.hex_9d.hex_15.Thm_GroundTheory_Arith_Abelian_Isogeny_mem_fixedKer_of_forall
import Theorems.hex_75.hex_02.Thm_GroundTheory_Arith_Abelian_Isogeny_ordPoint_comap
import Theorems.hex_84.hex_77.Thm_GroundTheory_Arith_Abelian_divisorOf_prod
import Theorems.hex_29.hex_7e.Thm_GroundTheory_Arith_Abelian_ordPoint_translate
import Theorems.hex_a7.hex_dc.Thm_GroundTheory_Arith_Abelian_translate_ne_zero
import Theorems.hex_f5.hex_3b.Thm_GroundTheory_Arith_Abelian_translate_translate
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (φ : Isogeny E E') : φ.ramIdx ∣ φ.insepDeg := by
  classical
  haveI := Fintype.ofFinite φ.pointHom.ker
  set S : Finset E.toAffine.Point := Finset.univ.image (fun T : φ.pointHom.ker => (T : E.toAffine.Point))
  obtain ⟨t, ht, hord⟩ := exists_ordPoint_eq_ite (E := E) S
  set u := ∏ T : φ.pointHom.ker, translate E T t
  have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun T _ => translate_ne_zero E _ ht
  have hfix : u ∈ φ.fixedKer := by
    apply mem_fixedKer_of_forall
    intro R hR
    rw [map_prod]
    simp only [translate_translate]
    exact Fintype.prod_equiv (Equiv.addLeft (⟨R, hR⟩ : φ.pointHom.ker)) _ _ (fun T => rfl)
  have hu : ordPoint E 0 u = 1 := by
    rw [← divisorOf_apply, divisorOf_prod E _ _ (fun T _ => translate_ne_zero E _ ht),
      Finsupp.finset_sum_apply]
    have : ∀ T : φ.pointHom.ker, divisorOf E (translate E T t) 0 =
        if (T : E.toAffine.Point) = 0 then 1 else 0 := by
      intro T
      rw [divisorOf_apply, ordPoint_translate E 0 _ ht, zero_add,
        hord _ (Finset.mem_image_of_mem _ (Finset.mem_univ T))]
    simp only [this]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.univ.filter fun T : φ.pointHom.ker => (T : E.toAffine.Point) = 0) = {0} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
    rw [this, Finset.card_singleton, Nat.cast_one]
  obtain ⟨g, hg⟩ := φ.exists_comap_eq_pow hfix
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm] at hg
    exact pow_ne_zero _ hu0 hg
  have h1 := φ.ordPoint_comap 0 hg0
  rw [hg, ← divisorOf_apply, divisorOf_pow E hu0, Finsupp.smul_apply, divisorOf_apply, hu,
    nsmul_eq_mul, mul_one, show φ.pointMap 0 = 0 from φ.pointHom.map_zero] at h1
  exact Int.natCast_dvd_natCast.mp ⟨_, h1⟩
end GroundTheory.Arith.Abelian.Isogeny
