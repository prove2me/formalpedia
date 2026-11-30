-- Prove2me | solution 1 for UpperTheory.exists_torus_twist_eq_localPoint_of_weightedPres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:20:39.481693+00:00
-- url     : https://prove2.me/submissions/329442c0-9d32-4852-ba53-c7731877aa12

import Definitions.hex_74.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase
import Definitions.hex_33.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PointsFinite
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Definitions.hex_b9.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsTorusTwistEqLocalPointOfWeightedPres
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_61.hex_15.Thm_P2M_UpperTheory_V_abelian__dvr_finite_d78b2db94687
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_2a.hex_e9.Thm_UpperTheory_V_Alg_act_of_mem
import Theorems.hex_eb.hex_8a.Thm_UpperTheory_V_Alg_points_finite
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_c6.hex_15.Thm_UpperTheory_V_U3_Mop_mem_max_of_zero
import Theorems.hex_ae.hex_6b.Thm_UpperTheory_V_U3_Mop_origin_presentation_var_eq_zero
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.U3.Mop
open Polynomial in
private theorem pts_int {l : ℕ} [Fact l.Prime] (x : PadicAlgCl l) : IsIntegral ℤ_[l] x ↔ ‖x‖ ≤ 1 := by
  have halg : IsIntegral ℚ_[l] x := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[l]) x).isIntegral
  have hmon : (minpoly ℚ_[l] x).Monic := minpoly.monic halg
  have hn : ‖x‖ = spectralValue (minpoly ℚ_[l] x) := rfl
  rw [hn, spectralValue_le_one_iff hmon]
  constructor
  · intro hx n
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[l] hx, Polynomial.coeff_map]
    exact PadicInt.norm_le_one ((minpoly ℤ_[l] x).coeff n)
  · intro h
    have hl : minpoly ℚ_[l] x ∈ Polynomial.lifts (algebraMap ℤ_[l] ℚ_[l]) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨_, h n⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hmon
    refine ⟨q, hqm, ?_⟩
    rw [IsScalarTower.algebraMap_eq ℤ_[l] ℚ_[l] (PadicAlgCl l), ← Polynomial.eval₂_map, hq,
      ← Polynomial.aeval_def]
    exact minpoly.aeval ℚ_[l] x
private theorem pts_unit {B K : Type} [CommRing B] [Field K] [Algebra B K] (hi : Function.Injective (algebraMap B K))
    (b : B) (h0 : algebraMap B K b ≠ 0) (h : IsIntegral B (algebraMap B K b)⁻¹) : IsUnit b := by
  classical
  obtain ⟨p, hpm, hp⟩ := h
  set y := (algebraMap B K b)⁻¹ with hy
  have hy0 : y ≠ 0 := inv_ne_zero h0
  letI : Invertible y := invertibleOfNonzero hy0
  have hrev := Polynomial.eval₂_reverse_mul_pow (algebraMap B K) y p
  rw [hp, invOf_eq_inv, hy, inv_inv] at hrev
  have hq : Polynomial.eval₂ (algebraMap B K) (algebraMap B K b) p.reverse = 0 :=
    (mul_eq_zero.mp hrev).resolve_right (pow_ne_zero _ (inv_ne_zero h0))
  rw [Polynomial.eval₂_at_apply] at hq
  have hq' : Polynomial.eval b p.reverse = 0 := hi (by rw [hq, map_zero])
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_sub_C (p := p.reverse)
  have he := congrArg (Polynomial.eval b) hr
  rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.coeff_zero_reverse, hpm.leadingCoeff, hq',
    Polynomial.eval_mul, Polynomial.eval_X] at he
  have h1 : b * -Polynomial.eval b r = 1 := by
    rw [mul_neg, ← he]
    ring
  exact ⟨⟨b, _, h1, (mul_comm _ _).trans h1⟩, rfl⟩
private theorem automorphic_points_exist {O R : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [CommRing R] [Algebra O R] [IsCO O R] (W : WPres O ℤ R) (h : W.HasOrigin)
    (s : W.σ) : W.z s ∈ maximalIdeal R := mem_max_of_zero (W.origin h) (origin_presentation_var_eq_zero W h s)
private theorem pts_sur {O R K : Type} [CommRing O] [CommRing R] [Algebra O R] [IsLocalRing R] [Field K] [Algebra O K]
    (f : R →ₐ[O] K) (x : R) (h0 : f x ≠ 0) (h3 : IsIntegral O (f x)⁻¹) : IsUnit x := by
  classical
  have hu : IsUnit (⟨f x, AlgHom.mem_range_self f x⟩ : f.range) :=
    pts_unit (B := f.range) (K := K) (fun a b hab => Subtype.ext hab) _ h0 h3.tower_top
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨r, hr⟩ := (AlgHom.mem_range f).1 v.2
  have hfr : f x * f r = 1 := by
    rw [hr]
    exact congrArg Subtype.val hv
  by_contra hxu
  have hm : x * r ∈ maximalIdeal R := Ideal.mul_mem_right r _ hxu
  have hunit := (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (x * r) hm).map f
  rw [map_sub, map_one, map_mul, hfr, sub_self] at hunit
  exact not_isUnit_zero hunit
private theorem pts_loc {l : ℕ} [Fact l.Prime] {c : Coef l} {R : Type} [CommRing R] [Algebra c.O R] [IsLocalRing R]
    (f : R →ₐ[c.O] PadicAlgCl l) : IsLocPt f := by
  intro x hx
  by_contra hge
  push_neg at hge
  have h0 : f x ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hge
    linarith
  have hint : IsIntegral ℤ_[l] (f x)⁻¹ :=
    (pts_int _).mpr (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hge)
  exact hx (pts_sur f x h0 hint.tower_top)
private theorem fg_lemma {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {K : Type} [Field K]
    [Algebra O K] (P : Submodule O A) (I : Ideal A) (ξ : A →ₐ[O] K) (hξ : ∀ a ∈ I, ξ a = 0)
    (h : (Submodule.map (Ideal.Quotient.mkₐ O I).toLinearMap P).FG) :
    (Submodule.map ξ.toLinearMap P).FG := by
  have he : ξ.toLinearMap = (Ideal.Quotient.liftₐ I ξ hξ).toLinearMap ∘ₗ
      (Ideal.Quotient.mkₐ O I).toLinearMap := by
    ext a
    rfl
  rw [he, Submodule.map_comp]
  exact h.map _
end

set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.U3.Mop
set_option maxHeartbeats 1000000
namespace UpperTheory
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {c : Coef l} {R S : Type} [CommRing R] [Algebra c.O R] [IsCO c.O R] [CommRing S] [Algebra c.O S] [IsCO c.O S]
          (W : WPres c.O ℤ R) (h : W.HasOrigin) (qh : R →ₐ[c.O] S), Function.Surjective qh → ∀ {κ : Type} (g : κ → W.A) (w : κ → ℤ), (∀ i, g i ∈ W.gr (w i)) →
          RingHom.ker qh = Ideal.span (Set.range fun i => (g i : R)) → M2 W.gr (Ideal.span (Set.range g)) →
          ∀ ξ : W.A →ₐ[c.O] PadicAlgCl l, OnS (Ideal.span (Set.range g)) ξ →
            ∃ (t : (PadicAlgCl l)ˣ) (f : S →ₐ[c.O] PadicAlgCl l), IsLocPt f ∧ act W.gr (tz t) ξ = f.comp (qh.comp W.A.val) := by
  intro l _ c R S _ _ _ _ _ _ W h qh hqh κ g w hg hk hM ξ hOn
  have hfg : (Submodule.map ξ.toLinearMap (W.gr 0)).FG := fg_lemma (W.gr 0) _ ξ hOn hM
  haveI : IsLocalRing c.O := IsDiscreteValuationRing.toIsLocalRing
  haveI : Module.Finite ℤ_[l] c.O := c.fin
  obtain ⟨hcomp, -, -, hinj, -, -⟩ := UpperTheory.V.abelian₂.dvr_finite l c.O
  haveI := hcomp
  haveI : Algebra.IsAlgebraic c.O (PadicAlgCl l) := Algebra.IsAlgebraic.mk fun x =>
    ((IsFractionRing.isAlgebraic_iff ℤ_[l] ℚ_[l] (PadicAlgCl l)).mpr
      (Algebra.IsAlgebraic.isAlgebraic x)).extendScalars hinj
  obtain ⟨t, Ξ, hΞ, -⟩ := points_finite c.O ℤ R W (automorphic_points_exist W h) (PadicAlgCl l) ξ hfg
  have hker : ∀ a ∈ RingHom.ker qh, Ξ a = 0 := by
    intro a ha
    rw [hk] at ha
    have hle : Ideal.span (Set.range fun i => (g i : R)) ≤ RingHom.ker Ξ := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      have h1 := congrArg (fun φ : W.A →ₐ[c.O] PadicAlgCl l => φ (g i)) hΞ
      simp only [AlgHom.comp_apply, Subalgebra.coe_val] at h1
      rw [h1, act_of_mem W.gr t ξ (hg i), hOn (g i) (Ideal.subset_span ⟨i, rfl⟩), mul_zero]
    exact RingHom.mem_ker.mp (hle ha)
  let f : S →ₐ[c.O] PadicAlgCl l := (Ideal.Quotient.liftₐ (RingHom.ker qh) Ξ hker).comp
    (Ideal.quotientKerAlgEquivOfSurjective hqh).symm.toAlgHom
  have hf : ∀ r, f (qh r) = Ξ r := by
    intro r
    have hmk : (Ideal.quotientKerAlgEquivOfSurjective hqh).symm (qh r) =
        Ideal.Quotient.mk (RingHom.ker qh) r := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    show Ideal.Quotient.liftₐ (RingHom.ker qh) Ξ hker
      ((Ideal.quotientKerAlgEquivOfSurjective hqh).symm (qh r)) = Ξ r
    rw [hmk]
    rfl
  refine ⟨(zpowersHom (PadicAlgCl l)ˣ).symm t, f, pts_loc f, ?_⟩
  rw [show tz ((zpowersHom (PadicAlgCl l)ˣ).symm t) = t from Equiv.apply_symm_apply _ _, ← hΞ]
  refine AlgHom.ext fun a => ?_
  simp only [AlgHom.comp_apply, hf]
end UpperTheory
