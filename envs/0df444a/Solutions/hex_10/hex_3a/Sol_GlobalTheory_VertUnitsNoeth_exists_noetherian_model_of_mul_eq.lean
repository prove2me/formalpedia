-- Prove2me | solution 1 for GlobalTheory.VertUnitsNoeth.exists_noetherian_model_of_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:52:16.394352+00:00
-- url     : https://prove2.me/submissions/dbd42b39-93a6-4192-b48e-7af397e28c22

import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
import Definitions.hex_80.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianModelOfDivisorOfConstants
import Theorems.hex_1b.hex_41.Thm_GlobalTheory_VertUnitsNoeth_essFiniteType_loc
import Theorems.hex_8a.hex_16.Thm_GlobalTheory_VertUnitsNoeth_exists_model
import Theorems.hex_61.hex_ab.Thm_P2M_GlobalTheory_VertUnitsNoeth_comap_originIdeal__bd3f6e740d26
import Theorems.hex_15.hex_64.Thm_P2M_GlobalTheory_VertUnitsNoeth_isIntegrallyClosed_of_absIntClosed__8e3fd2fba47f
import Theorems.hex_ad.hex_a1.Thm_GlobalTheory_NormalApprox_isUnit_of_isUnit_coe
import Theorems.hex_74.hex_4b.Thm_GlobalTheory_NormalApprox_loc_isLocalRing
import Theorems.hex_fe.hex_f0.Thm_GlobalTheory_NormalApprox_loc_isLocalization
import Theorems.hex_75.hex_95.Thm_GlobalTheory_NormalApprox_norm_isIntegrallyClosed
import Theorems.hex_4f.hex_b3.Thm_GlobalTheory_NormalApprox_norm_isNoetherianRing
import Theorems.hex_fa.hex_be.Thm_GlobalTheory_NormalApprox_unitsIn_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.VertUnitsNoeth
open GlobalTheory.NormalApprox
namespace GlobalTheory.VertUnitsNoeth
theorem _root_.solution : ∀ (T O : Type) [CommRing T] [IsDomain T] [IsLocalRing T] [CommRing O] [IsLocalRing O] [Algebra T O]
    [Algebra (Polynomial T) O] [IsScalarTower T (Polynomial T) O], GlobalTheory.LocAcyc.AbsIntClosed T →
    ∀ (E : Type) [CommRing E] [Algebra (Polynomial T) E] [Algebra T E]
      [IsScalarTower T (Polynomial T) E] [Algebra.Etale (Polynomial T) E]
      (Q : Ideal E) [Q.IsPrime],
      Q.comap (algebraMap (Polynomial T) E) = GlobalTheory.KeyOriginCut.originIdeal T →
    ∀ (j : Localization.AtPrime Q →+* O),
      j.comp (algebraMap (Polynomial T) (Localization.AtPrime Q)) = algebraMap (Polynomial T) O →
    ∀ (b₁ c₁ : Localization.AtPrime Q) (s : T), s ≠ 0 →
      b₁ * c₁ = algebraMap T (Localization.AtPrime Q) s →
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsLocalRing A) (_ : IsNoetherianRing A)
      (_ : IsIntegrallyClosed A) (_ : Algebra.EssFiniteType ℤ A) (i : A →+* T),
      Function.Injective i ∧ IsLocalHom i ∧
      ∃ (EA : Type) (_ : CommRing EA) (_ : Algebra (Polynomial A) EA) (_ : Algebra A EA)
        (_ : IsScalarTower A (Polynomial A) EA) (_ : Algebra.Etale (Polynomial A) EA)
        (QA : Ideal EA) (_ : QA.IsPrime),
        QA.comap (algebraMap (Polynomial A) EA) = GlobalTheory.KeyOriginCut.originIdeal A ∧
      ∃ (jA : Localization.AtPrime QA →+* O),
        jA.comp (algebraMap (Polynomial A) (Localization.AtPrime QA)) =
          (algebraMap (Polynomial T) O).comp (Polynomial.mapRingHom i) ∧
      ∃ (bA cA : Localization.AtPrime QA) (sA : A), sA ≠ 0 ∧ i sA = s ∧
        bA * cA = algebraMap A (Localization.AtPrime QA) sA ∧ jA bA = j b₁ := by
  classical
  intro T O _ _ _ _ _ _ _ _ hT E _ _ _ _ _ Q _ hQ j hj b₁ c₁ s hs0 hbc
  haveI : IsIntegrallyClosed T := isIntegrallyClosed_of_absIntClosed' T hT
  obtain ⟨⟨x, u⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl b₁
  obtain ⟨⟨x', u'⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl c₁
  rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul,
    IsScalarTower.algebraMap_apply T E (Localization.AtPrime Q), ← map_mul,
    IsLocalization.eq_iff_exists Q.primeCompl] at hbc
  obtain ⟨v, hv⟩ := hbc
  obtain ⟨S, hsS, EA, _, _, _, e, hecomp, heinj, hrange⟩ :=
    exists_model E {x, x', (u : E), (u' : E), (v : E)} s
  letI : Algebra (loc S) EA :=
    ((algebraMap (Polynomial (loc S)) EA).comp (algebraMap (loc S) (Polynomial (loc S)))).toAlgebra
  haveI : IsScalarTower (loc S) (Polynomial (loc S)) EA := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI hloc : IsLocalHom (loc S).subtype := ⟨fun a ha => isUnit_of_isUnit_coe S a ha⟩
  haveI := loc_isLocalRing S
  have hN : IsNoetherianRing (loc S) := by
    haveI := loc_isLocalization S
    exact IsLocalization.isNoetherianRing (unitsIn S) _ (norm_isNoetherianRing S)
  have hIC : IsIntegrallyClosed (loc S) := by
    haveI := loc_isLocalization S
    haveI := norm_isIntegrallyClosed S
    exact isIntegrallyClosed_of_isLocalization (loc S) (unitsIn S) (unitsIn_le S)
  have heA : ∀ a : loc S, e (algebraMap (loc S) EA a) = algebraMap T E a := by
    intro a
    change e (algebraMap (Polynomial (loc S)) EA (Polynomial.C a)) = _
    rw [← RingHom.comp_apply, hecomp, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
      IsScalarTower.algebraMap_apply T (Polynomial T) E, Polynomial.algebraMap_apply]
    simp
  obtain ⟨xA, rfl⟩ := hrange x (by simp)
  obtain ⟨x'A, rfl⟩ := hrange x' (by simp)
  obtain ⟨uA, huA⟩ := hrange (u : E) (by simp)
  obtain ⟨u'A, hu'A⟩ := hrange (u' : E) (by simp)
  obtain ⟨vA, hvA⟩ := hrange (v : E) (by simp)
  let QA : Ideal EA := Q.comap e
  have hmemA : ∀ {w : EA} {w' : Q.primeCompl}, e w = (w' : E) → w ∈ QA.primeCompl := by
    intro w w' h
    change e w ∉ Q
    rw [h]; exact w'.2
  let sA : loc S := ⟨s, hsS⟩
  have hrel : vA * (xA * x'A) = vA * (algebraMap (loc S) EA sA * (uA * u'A)) := by
    apply heinj
    simp only [map_mul, heA, hvA, huA, hu'A]
    exact hv
  have horig : QA.comap (algebraMap (Polynomial (loc S)) EA) = GlobalTheory.KeyOriginCut.originIdeal (loc S) := by
    change (Q.comap e).comap _ = _
    rw [Ideal.comap_comap, hecomp, ← Ideal.comap_comap, hQ]
    exact comap_originIdeal' (loc S) T (loc S).subtype
  let jA : Localization.AtPrime QA →+* O := j.comp (Localization.localRingHom QA Q e rfl)
  have hjA : jA.comp (algebraMap (Polynomial (loc S)) (Localization.AtPrime QA)) =
      (algebraMap (Polynomial T) O).comp (Polynomial.mapRingHom (loc S).subtype) := by
    refine RingHom.ext fun y => ?_
    change j (Localization.localRingHom QA Q e rfl
      (algebraMap (Polynomial (loc S)) (Localization.AtPrime QA) y)) = _
    rw [IsScalarTower.algebraMap_apply (Polynomial (loc S)) EA (Localization.AtPrime QA),
      Localization.localRingHom_to_map, ← RingHom.comp_apply e, hecomp, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply, ← RingHom.comp_apply j, hj]
    rfl
  refine ⟨loc S, inferInstance, inferInstance, inferInstance, hN, hIC, essFiniteType_loc S, (loc S).subtype,
    Subtype.val_injective, hloc, EA, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    QA, inferInstance, horig, jA, hjA,
    IsLocalization.mk' (Localization.AtPrime QA) xA ⟨uA, hmemA huA⟩,
    IsLocalization.mk' (Localization.AtPrime QA) x'A ⟨u'A, hmemA hu'A⟩, sA, ?_, rfl, ?_, ?_⟩
  · intro h
    exact hs0 (congrArg Subtype.val h)
  · rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul,
      IsScalarTower.algebraMap_apply (loc S) EA (Localization.AtPrime QA), ← map_mul,
      IsLocalization.eq_iff_exists QA.primeCompl]
    exact ⟨⟨vA, hmemA hvA⟩, hrel⟩
  · change j (Localization.localRingHom QA Q e rfl _) = _
    rw [Localization.localRingHom_mk']
    congr 2
    exact Subtype.ext huA
end GlobalTheory.VertUnitsNoeth
