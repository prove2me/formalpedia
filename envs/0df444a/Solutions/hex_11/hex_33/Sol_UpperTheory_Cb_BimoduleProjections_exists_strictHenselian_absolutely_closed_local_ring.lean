-- Prove2me | solution 1 for UpperTheory.Cb.BimoduleProjections.exists_strictHenselian_absolutely_closed_local_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:02:54.175983+00:00
-- url     : https://prove2.me/submissions/5f6d0c68-15b3-43f9-a56f-f829491284cc

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
import Theorems.hex_c4.hex_1a.Thm_UpperTheory_Cb_BimoduleProjections_Same_symm
import Theorems.hex_ac.hex_9f.Thm_UpperTheory_Cb_BimoduleProjections_bm_fst
import Theorems.hex_2e.hex_ba.Thm_UpperTheory_Cb_BimoduleProjections_bm_snd
import Theorems.hex_a1.hex_fe.Thm_UpperTheory_Cb_BimoduleProjections_fib_fst
import Theorems.hex_c0.hex_dc.Thm_UpperTheory_Cb_BimoduleProjections_fib_snd
import Theorems.hex_a8.hex_93.Thm_UpperTheory_Cb_BimoduleProjections_residue_algClosed
import Theorems.hex_89.hex_06.Thm_LateralTheory_KummerTheory_ValAIC_of
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.bm_fst
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.bm_snd
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.fib_fst
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.fib_snd

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.Cb UpperTheory.Cb.BimoduleProjections
namespace UpperTheory.Cb.BimoduleProjections
theorem _root_.solution {B : Scheme.{0}} [IsIntegral B] (v : B) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : IsLocalRing T) (τ : Sp T ⟶ B),
      AIC T ∧ SH T ∧ IsAlgClosed (FractionRing T) ∧ IsAlgClosed (IsLocalRing.ResidueField T) ∧
      τ (IsLocalRing.closedPoint T) = v ∧
      ∀ u : Sp (FractionRing T), (Spec.map (CommRingCat.ofHom (algebraMap T (FractionRing T))) ≫ τ) u = genericPoint B := by
  let K := B.functionField
  let Ka := AlgebraicClosure K
  let sp0 := B.presheaf.stalkSpecializes (genericPoint_specializes v)
  let f : B.presheaf.stalk v →+* Ka := (algebraMap K Ka).comp sp0.hom
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  let f' : B.presheaf.stalk v →+* A := f.codRestrict A.toSubring hA
  obtain ⟨hAIC, hH⟩ := LateralTheory.KummerTheory.ValAIC_of Ka A
  let e : FractionRing A ≃ₐ[A] Ka := FractionRing.algEquiv A Ka
  have hF : IsAlgClosed (FractionRing A) := IsAlgClosed.of_ringEquiv Ka _ e.symm.toRingEquiv
  have hR : IsAlgClosed (IsLocalRing.ResidueField A) := residue_algClosed hAIC
  refine ⟨A, inferInstance, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom f') ≫ B.fromSpecStalk v, hAIC, ⟨hH, inferInstance⟩, hF, hR, ?_, ?_⟩
  · have : Spec.map (CommRingCat.ofHom f') (IsLocalRing.closedPoint A) = IsLocalRing.closedPoint (B.presheaf.stalk v) :=
      IsLocalRing.comap_closedPoint f'
    change B.fromSpecStalk v (Spec.map (CommRingCat.ofHom f') (IsLocalRing.closedPoint A)) = v
    rw [this, Scheme.fromSpecStalk_closedPoint]
  · intro u
    let ψ : K →+* FractionRing A := (e.symm : Ka →+* FractionRing A).comp (algebraMap K Ka)
    have hψ : (CommRingCat.ofHom f' ≫ CommRingCat.ofHom (algebraMap A (FractionRing A))) =
        sp0 ≫ CommRingCat.ofHom ψ := by
      ext a
      change algebraMap A (FractionRing A) (f' a) = e.symm (algebraMap K Ka (sp0.hom a))
      rw [AlgEquiv.eq_symm_apply]
      exact e.commutes (f' a)
    have hc : Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) ≫ Spec.map (CommRingCat.ofHom f') ≫
        B.fromSpecStalk v = Spec.map (CommRingCat.ofHom ψ) ≫ B.fromSpecStalk (genericPoint B) := by
      rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes v), ← Category.assoc, ← Category.assoc,
        ← Spec.map_comp, ← Spec.map_comp, hψ]
      rfl
    rw [hc]
    change B.fromSpecStalk (genericPoint B) (Spec.map (CommRingCat.ofHom ψ) u) = _
    have : Spec.map (CommRingCat.ofHom ψ) u = IsLocalRing.closedPoint (B.presheaf.stalk (genericPoint B)) :=
      Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [this, Scheme.fromSpecStalk_closedPoint]
end UpperTheory.Cb.BimoduleProjections
