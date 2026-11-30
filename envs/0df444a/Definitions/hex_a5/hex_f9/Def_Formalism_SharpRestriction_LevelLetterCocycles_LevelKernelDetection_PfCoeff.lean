-- Prove2me | Definitions.hex_a5.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfCoeff
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfCoeff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:39:35.612679+00:00
-- url     : https://prove2.me/theorems/a5f90710-79fd-49c3-bbc4-69100c2cd5cd
-- title:
--   Pf Coeff
-- statement:
--   Definitions and structural lemmas for Pf Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfCoeff.lean

import Definitions.hex_37.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordStepsOf
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_e8.hex_b4.Thm_Formalism_ExponentWindows_E_Prim_GU_mul
import Theorems.hex_34.hex_ec.Thm_Formalism_ExponentWindows_E_Prim_GU_pow
import Theorems.hex_8d.hex_03.Thm_Formalism_ExponentWindows_E_Prim_QQ_mul
import Theorems.hex_0d.hex_a1.Thm_Formalism_ExponentWindows_E_Prim_QQ_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_70.hex_b2.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_mul
import Theorems.hex_84.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_pow
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_8d.hex_9b.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_BaseId__A___9a18b4306c32
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03
theorem pfCoeff_cancel {R : Type} [CommRing R] {J : Ideal R} {u z : R} (hu : IsUnit u)
    (h : u * z ∈ J) : z ∈ J := by
  obtain ⟨w, rfl⟩ := hu
  have := J.mul_mem_left (↑w⁻¹ : R) h
  rwa [← mul_assoc, Units.inv_mul, one_mul] at this
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
variable (W) in

abbrev pfCoeff_J (k : ℕ) : Ideal W.EE := Ideal.span {((PD.p : ℕ) : W.EE) ^ k}
theorem pfCoeff_smod (x y : W.EE) (k : ℕ) :
    x ≡ y [SMOD ((Ideal.span {((PD.p : ℕ) : W.EE)}) ^ k • ⊤ : Submodule W.EE W.EE)] ↔
      x - y ∈ pfCoeff_J W k := by
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
theorem pfCoeff_J_anti {k k' : ℕ} (h : k ≤ k') : pfCoeff_J W k' ≤ pfCoeff_J W k :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h)
theorem pfCoeff_haus (x : W.EE) (h : ∀ k, x ∈ pfCoeff_J W k) : x = 0 := by
  have := W.EE_complete
  exact IsHausdorff.haus' (I := Ideal.span {((PD.p : ℕ) : W.EE)}) x
    fun k => (pfCoeff_smod x 0 k).2 (by rw [sub_zero]; exact h k)
theorem pfCoeff_sat (f : LetA O n →+* LetA O n) {a : LetA O n} {k : ℕ}
    (h : algebraMap (LetA O n) W.EE a ∈ pfCoeff_J W k) :
    algebraMap (LetA O n) W.EE (f a) ∈ pfCoeff_J W k := by
  obtain ⟨b, rfl⟩ := W.EE_sat a k h
  simp only [map_mul, map_pow, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
section Ext
variable (f : LetA O n →+* LetA O n) (hf : IsUnit (algebraMap (LetA O n) W.EE (f letπ)))
variable (W) in

def pfCoeff_Good (x y : W.EE) : Prop :=
  ∀ k, ∃ (a : LetA O n) (m : ℕ),
    x * algebraMap (LetA O n) W.EE (letπ ^ m) - algebraMap (LetA O n) W.EE a ∈ pfCoeff_J W k ∧
    y * algebraMap (LetA O n) W.EE (f (letπ ^ m)) - algebraMap (LetA O n) W.EE (f a) ∈ pfCoeff_J W k
include hf in
theorem pfCoeff_unitf (m : ℕ) : IsUnit (algebraMap (LetA O n) W.EE (f (letπ ^ m))) := by
  rw [map_pow, map_pow]; exact hf.pow m
include hf in
theorem pfCoeff_strong {x y : W.EE} (h : pfCoeff_Good W f x y) {k : ℕ} {a : LetA O n} {m : ℕ}
    (hx : x * algebraMap (LetA O n) W.EE (letπ ^ m) - algebraMap (LetA O n) W.EE a ∈ pfCoeff_J W k) :
    y * algebraMap (LetA O n) W.EE (f (letπ ^ m)) - algebraMap (LetA O n) W.EE (f a) ∈
      pfCoeff_J W k := by
  obtain ⟨a', m', hx', hy'⟩ := h k
  have h1 : algebraMap (LetA O n) W.EE (letπ ^ m * a' - letπ ^ m' * a) ∈ pfCoeff_J W k := by
    have e : algebraMap (LetA O n) W.EE (letπ ^ m * a' - letπ ^ m' * a) =
        algebraMap (LetA O n) W.EE (letπ ^ m') *
            (x * algebraMap (LetA O n) W.EE (letπ ^ m) - algebraMap (LetA O n) W.EE a) -
          algebraMap (LetA O n) W.EE (letπ ^ m) *
            (x * algebraMap (LetA O n) W.EE (letπ ^ m') - algebraMap (LetA O n) W.EE a') := by
      rw [map_sub, map_mul, map_mul]; ring
    rw [e]
    exact (pfCoeff_J W k).sub_mem ((pfCoeff_J W k).mul_mem_left _ hx) ((pfCoeff_J W k).mul_mem_left _ hx')
  have h2 := pfCoeff_sat f h1
  apply pfCoeff_cancel (pfCoeff_unitf f hf m')
  have e2 : algebraMap (LetA O n) W.EE (f (letπ ^ m')) *
      (y * algebraMap (LetA O n) W.EE (f (letπ ^ m)) - algebraMap (LetA O n) W.EE (f a)) =
      algebraMap (LetA O n) W.EE (f (letπ ^ m)) *
          (y * algebraMap (LetA O n) W.EE (f (letπ ^ m')) - algebraMap (LetA O n) W.EE (f a')) +
        algebraMap (LetA O n) W.EE (f (letπ ^ m * a' - letπ ^ m' * a)) := by
    rw [map_sub f, map_mul f, map_mul f, map_sub, map_mul, map_mul]; ring
  rw [e2]
  exact (pfCoeff_J W k).add_mem ((pfCoeff_J W k).mul_mem_left _ hy') h2
include hf in
theorem pfCoeff_good_uniq {x y y' : W.EE} (h : pfCoeff_Good W f x y) (h' : pfCoeff_Good W f x y') :
    y = y' := by
  rw [← sub_eq_zero]
  apply pfCoeff_haus
  intro k
  obtain ⟨a, m, hx, hy⟩ := h k
  have hy' := pfCoeff_strong f hf h' hx
  apply pfCoeff_cancel (pfCoeff_unitf f hf m)
  have e : algebraMap (LetA O n) W.EE (f (letπ ^ m)) * (y - y') =
      (y * algebraMap (LetA O n) W.EE (f (letπ ^ m)) - algebraMap (LetA O n) W.EE (f a)) -
        (y' * algebraMap (LetA O n) W.EE (f (letπ ^ m)) - algebraMap (LetA O n) W.EE (f a)) := by
    ring
  rw [e]; exact (pfCoeff_J W k).sub_mem hy hy'
include hf in
theorem pfCoeff_good_exists (x : W.EE) : ∃ y, pfCoeff_Good W f x y := by
  choose a m hm using fun k => W.EE_dense x k
  choose w hw using fun k => (pfCoeff_unitf f hf (m k))
  set y : ℕ → W.EE := fun k => (↑(w k)⁻¹ : W.EE) * algebraMap (LetA O n) W.EE (f (a k)) with hy
  have hv : ∀ k, (↑(w k)⁻¹ : W.EE) * algebraMap (LetA O n) W.EE (f (letπ ^ m k)) = 1 := fun k => by
    rw [← hw k, Units.inv_mul]
  have hc : ∀ {k k' : ℕ}, k ≤ k' → y k - y k' ∈ pfCoeff_J W k := by
    intro k k' hkk
    have h1 : algebraMap (LetA O n) W.EE (letπ ^ m k' * a k - letπ ^ m k * a k') ∈ pfCoeff_J W k := by
      have e : algebraMap (LetA O n) W.EE (letπ ^ m k' * a k - letπ ^ m k * a k') =
          algebraMap (LetA O n) W.EE (letπ ^ m k) *
              (x * algebraMap (LetA O n) W.EE (letπ ^ m k') - algebraMap (LetA O n) W.EE (a k')) -
            algebraMap (LetA O n) W.EE (letπ ^ m k') *
              (x * algebraMap (LetA O n) W.EE (letπ ^ m k) - algebraMap (LetA O n) W.EE (a k)) := by
        rw [map_sub, map_mul, map_mul]; ring
      rw [e]
      exact (pfCoeff_J W k).sub_mem
        ((pfCoeff_J W k).mul_mem_left _ (pfCoeff_J_anti hkk (hm k')))
        ((pfCoeff_J W k).mul_mem_left _ (hm k))
    have h2 := pfCoeff_sat f h1
    apply pfCoeff_cancel ((pfCoeff_unitf f hf (m k)).mul (pfCoeff_unitf f hf (m k')))
    have e : algebraMap (LetA O n) W.EE (f (letπ ^ m k)) * algebraMap (LetA O n) W.EE (f (letπ ^ m k')) *
        (y k - y k') = algebraMap (LetA O n) W.EE (f (letπ ^ m k' * a k - letπ ^ m k * a k')) := by
      rw [map_sub f, map_mul f, map_mul f, map_sub, map_mul, map_mul, hy]
      linear_combination
        (algebraMap (LetA O n) W.EE (f (letπ ^ m k')) * algebraMap (LetA O n) W.EE (f (a k))) * hv k -
          (algebraMap (LetA O n) W.EE (f (letπ ^ m k)) * algebraMap (LetA O n) W.EE (f (a k'))) * hv k'
    rw [e]; exact h2
  have := W.EE_complete
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {((PD.p : ℕ) : W.EE)}) y
    (fun {k k'} hkk => (pfCoeff_smod _ _ k).2 (hc hkk))
  refine ⟨L, fun k => ⟨a k, m k, hm k, ?_⟩⟩
  have hk := (pfCoeff_smod _ _ k).1 (hL k)
  have e : L * algebraMap (LetA O n) W.EE (f (letπ ^ m k)) - algebraMap (LetA O n) W.EE (f (a k)) =
      -(algebraMap (LetA O n) W.EE (f (letπ ^ m k)) * (y k - L)) := by
    rw [hy]
    linear_combination (algebraMap (LetA O n) W.EE (f (a k))) * hv k
  rw [e]
  exact (pfCoeff_J W k).neg_mem ((pfCoeff_J W k).mul_mem_left _ hk)
theorem pfCoeff_good_alg (a : LetA O n) :
    pfCoeff_Good W f (algebraMap (LetA O n) W.EE a) (algebraMap (LetA O n) W.EE (f a)) := by
  intro k
  refine ⟨a, 0, ?_, ?_⟩ <;> simp
theorem pfCoeff_good_add {x x' y y' : W.EE} (h : pfCoeff_Good W f x y) (h' : pfCoeff_Good W f x' y') :
    pfCoeff_Good W f (x + x') (y + y') := by
  intro k
  obtain ⟨a₁, m₁, hx₁, hy₁⟩ := h k
  obtain ⟨a₂, m₂, hx₂, hy₂⟩ := h' k
  refine ⟨a₁ * letπ ^ m₂ + a₂ * letπ ^ m₁, m₁ + m₂, ?_, ?_⟩
  · have e : (x + x') * algebraMap (LetA O n) W.EE (letπ ^ (m₁ + m₂)) -
        algebraMap (LetA O n) W.EE (a₁ * letπ ^ m₂ + a₂ * letπ ^ m₁) =
        algebraMap (LetA O n) W.EE (letπ ^ m₂) *
            (x * algebraMap (LetA O n) W.EE (letπ ^ m₁) - algebraMap (LetA O n) W.EE a₁) +
          algebraMap (LetA O n) W.EE (letπ ^ m₁) *
            (x' * algebraMap (LetA O n) W.EE (letπ ^ m₂) - algebraMap (LetA O n) W.EE a₂) := by
      rw [pow_add, map_add, map_mul, map_mul, map_mul]; ring
    rw [e]
    exact (pfCoeff_J W k).add_mem ((pfCoeff_J W k).mul_mem_left _ hx₁) ((pfCoeff_J W k).mul_mem_left _ hx₂)
  · have e : (y + y') * algebraMap (LetA O n) W.EE (f (letπ ^ (m₁ + m₂))) -
        algebraMap (LetA O n) W.EE (f (a₁ * letπ ^ m₂ + a₂ * letπ ^ m₁)) =
        algebraMap (LetA O n) W.EE (f (letπ ^ m₂)) *
            (y * algebraMap (LetA O n) W.EE (f (letπ ^ m₁)) - algebraMap (LetA O n) W.EE (f a₁)) +
          algebraMap (LetA O n) W.EE (f (letπ ^ m₁)) *
            (y' * algebraMap (LetA O n) W.EE (f (letπ ^ m₂)) - algebraMap (LetA O n) W.EE (f a₂)) := by
      rw [pow_add, map_add f, map_mul f, map_mul f, map_mul f, map_add, map_mul, map_mul, map_mul]; ring
    rw [e]
    exact (pfCoeff_J W k).add_mem ((pfCoeff_J W k).mul_mem_left _ hy₁) ((pfCoeff_J W k).mul_mem_left _ hy₂)
theorem pfCoeff_good_mul {x x' y y' : W.EE} (h : pfCoeff_Good W f x y) (h' : pfCoeff_Good W f x' y') :
    pfCoeff_Good W f (x * x') (y * y') := by
  intro k
  obtain ⟨a₁, m₁, hx₁, hy₁⟩ := h k
  obtain ⟨a₂, m₂, hx₂, hy₂⟩ := h' k
  refine ⟨a₁ * a₂, m₁ + m₂, ?_, ?_⟩
  · have e : x * x' * algebraMap (LetA O n) W.EE (letπ ^ (m₁ + m₂)) -
        algebraMap (LetA O n) W.EE (a₁ * a₂) =
        (x * algebraMap (LetA O n) W.EE (letπ ^ m₁) - algebraMap (LetA O n) W.EE a₁) *
            (x' * algebraMap (LetA O n) W.EE (letπ ^ m₂)) +
          algebraMap (LetA O n) W.EE a₁ *
            (x' * algebraMap (LetA O n) W.EE (letπ ^ m₂) - algebraMap (LetA O n) W.EE a₂) := by
      rw [pow_add, map_mul, map_mul]; ring
    rw [e]
    exact (pfCoeff_J W k).add_mem ((pfCoeff_J W k).mul_mem_right _ hx₁) ((pfCoeff_J W k).mul_mem_left _ hx₂)
  · have e : y * y' * algebraMap (LetA O n) W.EE (f (letπ ^ (m₁ + m₂))) -
        algebraMap (LetA O n) W.EE (f (a₁ * a₂)) =
        (y * algebraMap (LetA O n) W.EE (f (letπ ^ m₁)) - algebraMap (LetA O n) W.EE (f a₁)) *
            (y' * algebraMap (LetA O n) W.EE (f (letπ ^ m₂))) +
          algebraMap (LetA O n) W.EE (f a₁) *
            (y' * algebraMap (LetA O n) W.EE (f (letπ ^ m₂)) - algebraMap (LetA O n) W.EE (f a₂)) := by
      rw [pow_add, map_mul f, map_mul f, map_mul, map_mul]; ring
    rw [e]
    exact (pfCoeff_J W k).add_mem ((pfCoeff_J W k).mul_mem_right _ hy₁) ((pfCoeff_J W k).mul_mem_left _ hy₂)
def pfCoeff_ext : W.EE →+* W.EE where
  toFun x := Classical.choose (pfCoeff_good_exists f hf x)
  map_one' := by
    have h := pfCoeff_good_alg (W := W) f 1
    simp only [map_one] at h
    exact pfCoeff_good_uniq f hf (Classical.choose_spec (pfCoeff_good_exists f hf 1)) h
  map_mul' x x' := pfCoeff_good_uniq f hf (Classical.choose_spec (pfCoeff_good_exists f hf _))
    (pfCoeff_good_mul f (Classical.choose_spec (pfCoeff_good_exists f hf x))
      (Classical.choose_spec (pfCoeff_good_exists f hf x')))
  map_zero' := by
    have h := pfCoeff_good_alg (W := W) f 0
    simp only [map_zero] at h
    exact pfCoeff_good_uniq f hf (Classical.choose_spec (pfCoeff_good_exists f hf 0)) h
  map_add' x x' := pfCoeff_good_uniq f hf (Classical.choose_spec (pfCoeff_good_exists f hf _))
    (pfCoeff_good_add f (Classical.choose_spec (pfCoeff_good_exists f hf x))
      (Classical.choose_spec (pfCoeff_good_exists f hf x')))
end Ext
def pfCoeff_sw (i : ZMod n) : LetA O n →+* LetA O n :=
  RingHom.pi fun j => Pi.evalRingHom (fun _ : ZMod n => PowerSeries O) (Equiv.swap 0 i j)
theorem pfCoeff_sw_π (i : ZMod n) : pfCoeff_sw i (letπ : LetA O n) = letπ := rfl
variable (W) in

def pfCoeff_σ (i : ZMod n) : W.EE →+* W.EE :=
  pfCoeff_ext (pfCoeff_sw i) (by rw [pfCoeff_sw_π]; exact W.EE_π)
theorem pfCoeff_mem_iff (j : ZMod n) (ε : W.EE) : ε ∈ EEl W j ↔
    (algebraMap (LetA O n) W.EE (letE j) * ε = ε ∧ ∀ δ ∈ W.DelF, W.γE δ ε = ε) := by
  rw [← Algebra.smul_def]; exact Iff.rfl
variable (W) in

abbrev pfCoeff_mod (hR : Ring9 W) : Module (PowerSeries O) W.EE :=
  Module.compHom W.EE ((algebraMap (LetA O n) W.EE).comp (baseIdOf hR).d.toRingHom)
theorem pfCoeff_d_mem (hR : Ring9 W) (a : PowerSeries O) {ε : W.EE} (h : ε ∈ EEl W 0) :
    algebraMap (LetA O n) W.EE ((baseIdOf hR).d a) * ε ∈ EEl W 0 := by
  rw [pfCoeff_mem_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [mul_left_comm, h1], fun δ hδ => ?_⟩
  rw [map_mul, h2 δ hδ, W.γE_ext]
  exact congrArg (· * ε) (congrArg _ ((baseIdOf hR).γA_Δ δ hδ a))
def pfCoeff_M (hR : Ring9 W) : @Submodule (PowerSeries O) W.EE _ _ (pfCoeff_mod W hR) :=
  letI := pfCoeff_mod W hR
  { carrier := (EEl W 0 : Set W.EE)
    add_mem' := fun ha hb => (EEl W 0).add_mem ha hb
    zero_mem' := (EEl W 0).zero_mem
    smul_mem' := fun a _ hx => pfCoeff_d_mem hR a hx }
variable [Fintype (K →ₐ[Qp] LL)]
end Formalism.MainNotions.N.Ln03.Pf


