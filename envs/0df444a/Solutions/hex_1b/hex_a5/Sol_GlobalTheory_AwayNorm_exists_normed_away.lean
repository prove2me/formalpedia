-- Prove2me | solution 1 for GlobalTheory.AwayNorm.exists_normed_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:38:28.686055+00:00
-- url     : https://prove2.me/submissions/6595032b-8b62-4837-8f1e-24c069231626

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_78.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormedAway
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open GlobalTheory GlobalTheory.AwayNorm
variable {R N : Type} [CommRing R] [CommRing N] [Algebra R N]
variable {R N : Type} [CommRing R] [CommRing N] [Algebra R N]
namespace GlobalTheory.AwayNorm
namespace _root_.GlobalTheory.AwayNorm
theorem _root_.solution : ∀ (p : ℕ) (R : Type) [CommRing R],
    2 ≤ p →
    _root_.GlobalTheory.Decompl.LAdic.Good p R →
    ∃ (N : Type) (_ : NormedCommRing N) (_ : CompleteSpace N) (_ : Algebra R N),
      IsLocalization.Away (p : R) N ∧
      (∀ (x : N) (r : ℕ), ‖x‖ ≤ ((p : ℝ)⁻¹) ^ r ↔ ∃ y : R, x = (p : N) ^ r * algebraMap R N y) ∧
      ∀ x : N, ‖(p : N) * x‖ = (p : ℝ)⁻¹ * ‖x‖ := by
  intro p R _ hp hR
  obtain ⟨htf, hsep, hcomp⟩ := hR
  let L := Localization.Away (p : R)
  have hunit : IsUnit (algebraMap R L (p : R)) := IsLocalization.Away.algebraMap_isUnit (p : R)
  set u : Lˣ := hunit.unit with hu
  have hu' : (u : L) = (p : L) := by rw [hu, IsUnit.unit_spec, map_natCast]
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    positivity
  have hp1 : (p : ℝ)⁻¹ < 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hpne : (p : ℝ)⁻¹ ≠ 0 := hp0.ne'
  have hpn : ∀ n : ℕ, ∀ x : R, (p : R) ^ n * x = 0 → x = 0 := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      apply ih
      apply htf
      rw [← mul_assoc, ← pow_succ']
      exact hx
  have hinj : Function.Injective (algebraMap R L) := by
    refine IsLocalization.injective L (M := Submonoid.powers (p : R)) ?_
    rintro _ ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun x hx => hpn n x hx, fun x hx => hpn n x (by rw [mul_comm]; exact hx)⟩
  obtain ⟨D, hD⟩ : ∃ D : L → ℤ → Prop,
      ∀ x r, D x r ↔ ∃ y : R, x = ((u ^ r : Lˣ) : L) * algebraMap R L y :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hDnat : ∀ (x : L) (n : ℕ), D x n ↔ ∃ y : R, x = (p : L) ^ n * algebraMap R L y := by
    intro x n
    rw [hD, zpow_natCast, Units.val_pow_eq_pow_val, hu']
  have hmono : ∀ x r s, s ≤ r → D x r → D x s := by
    intro x r s hsr hx
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = s + n := ⟨(r - s).toNat, by omega⟩
    rw [hD] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    refine ⟨(p : R) ^ n * y, ?_⟩
    rw [zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, hu', map_mul, map_pow,
      map_natCast]
    ring
  have hadd : ∀ x y r, D x r → D y r → D (x + y) r := by
    intro x y r hx hy
    rw [hD] at hx hy ⊢
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, by rw [map_add, mul_add]⟩
  have hneg : ∀ x r, D x r → D (-x) r := by
    intro x r hx
    rw [hD] at hx ⊢
    obtain ⟨a, rfl⟩ := hx
    exact ⟨-a, by rw [map_neg, mul_neg]⟩
  have hmul : ∀ x y r s, D x r → D y s → D (x * y) (r + s) := by
    intro x y r s hx hy
    rw [hD] at hx hy ⊢
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, by rw [zpow_add, Units.val_mul, map_mul]; ring⟩
  have hup : ∀ x r, D x r → D ((p : L) * x) (r + 1) := by
    intro x r hx
    rw [hD] at hx ⊢
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a, by rw [zpow_add_one, Units.val_mul, hu']; ring⟩
  have hdown : ∀ x r, D ((p : L) * x) r → D x (r - 1) := by
    intro x r hx
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by ring⟩
    rw [add_sub_cancel_right]
    rw [hD] at hx ⊢
    obtain ⟨a, ha⟩ := hx
    refine ⟨a, ?_⟩
    have hpu : IsUnit (p : L) := hu' ▸ u.isUnit
    apply hpu.mul_left_cancel
    rw [ha, zpow_add_one, Units.val_mul, hu']
    ring
  have hex : ∀ x : L, ∃ r, D x r := by
    intro x
    obtain ⟨z, hz⟩ := IsLocalization.surj (Submonoid.powers (p : R)) x
    obtain ⟨n, hn⟩ := z.2.2
    refine ⟨-(n : ℤ), ?_⟩
    rw [hD]
    refine ⟨z.1, ?_⟩
    rw [← hz, ← hn, map_pow, map_natCast, ← hu', zpow_neg, zpow_natCast,
      ← Units.val_pow_eq_pow_val, mul_comm x, Units.inv_mul_cancel_left]
  have hzero : ∀ r, D 0 r := fun r => (hD 0 r).2 ⟨0, by simp⟩
  have hsepL : ∀ x : L, (∀ n : ℕ, D x n) → x = 0 := by
    intro x hx
    obtain ⟨y0, hy0⟩ := (hDnat x 0).1 (hx 0)
    rw [pow_zero, one_mul] at hy0
    have hy : y0 = 0 := by
      apply hsep
      intro k
      obtain ⟨yk, hyk⟩ := (hDnat x k).1 (hx k)
      refine ⟨yk, hinj ?_⟩
      rw [← hy0, hyk, map_mul, map_pow, map_natCast]
    rw [hy0, hy, map_zero]

  let nrm : L → ℝ := fun x => ⨅ r : {r : ℤ // D x r}, (p : ℝ)⁻¹ ^ (r : ℤ)
  have hne : ∀ x, Nonempty {r : ℤ // D x r} := fun x =>
    let ⟨r, hr⟩ := hex x
    ⟨⟨r, hr⟩⟩
  have hbdd : ∀ x, BddBelow (Set.range fun r : {r : ℤ // D x r} => (p : ℝ)⁻¹ ^ (r : ℤ)) :=
    fun x => ⟨0, by rintro _ ⟨r, rfl⟩; positivity⟩
  have hle1 : ∀ x r, D x r → nrm x ≤ (p : ℝ)⁻¹ ^ r := fun x r h =>
    ciInf_le (hbdd x) ⟨r, h⟩
  have hge1 : ∀ x (c : ℝ), (∀ r, D x r → c ≤ (p : ℝ)⁻¹ ^ r) → c ≤ nrm x := by
    intro x c h
    haveI := hne x
    exact le_ciInf fun r => h r.1 r.2
  have hnn : ∀ x, 0 ≤ nrm x := fun x => hge1 x 0 fun r _ => by positivity
  have hlow : ∀ x r, ¬ D x r → (p : ℝ)⁻¹ ^ (r - 1) ≤ nrm x := by
    intro x r hr
    refine hge1 x _ fun s hs => ?_
    have hsr : s ≤ r - 1 := by
      by_contra h
      exact hr (hmono x s r (by omega) hs)
    exact zpow_le_zpow_right_of_le_one₀ hp0 hp1.le hsr
  have hchar : ∀ x r, nrm x ≤ (p : ℝ)⁻¹ ^ r ↔ D x r := by
    intro x r
    refine ⟨fun h => ?_, hle1 x r⟩
    by_contra hr
    have h1 := hlow x r hr
    have h2 : (p : ℝ)⁻¹ ^ r < (p : ℝ)⁻¹ ^ (r - 1) :=
      zpow_lt_zpow_right_of_lt_one₀ hp0 hp1 (by omega)
    linarith
  have hnz : nrm 0 = 0 := by
    refine le_antisymm ?_ (hnn 0)
    by_contra h
    push_neg at h
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h hp1
    have := hle1 0 n (hzero n)
    rw [zpow_natCast] at this
    linarith
  have hnorm_mono : ∀ x y, (∀ r, D x r → D y r) → nrm y ≤ nrm x := fun x y h =>
    hge1 x _ fun r hr => hle1 y r (h r hr)
  have hnneg : ∀ x, nrm (-x) = nrm x := fun x =>
    le_antisymm (hnorm_mono _ _ fun r hr => hneg x r hr)
      (hnorm_mono _ _ fun r hr => by have := hneg (-x) r hr; rwa [neg_neg] at this)
  have hnadd : ∀ x y, nrm (x + y) ≤ nrm x + nrm y := by
    intro x y
    have key : ∀ r s, D x r → D y s →
        nrm (x + y) ≤ (p : ℝ)⁻¹ ^ r + (p : ℝ)⁻¹ ^ s := by
      intro r s hr hs
      have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ r := by positivity
      have hs0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ s := by positivity
      rcases le_total r s with h | h
      · have := hle1 _ _ (hadd x y r hr (hmono y s r h hs))
        linarith
      · have := hle1 _ _ (hadd x y s (hmono x r s h hr) hs)
        linarith
    have h1 : ∀ s, D y s → nrm (x + y) - (p : ℝ)⁻¹ ^ s ≤ nrm x := fun s hs =>
      hge1 x _ fun r hr => by have := key r s hr hs; linarith
    have h2 : nrm (x + y) - nrm x ≤ nrm y :=
      hge1 y _ fun s hs => by have := h1 s hs; linarith
    linarith
  have hnmul : ∀ x y, nrm (x * y) ≤ nrm x * nrm y := by
    intro x y
    have key : ∀ r s, D x r → D y s → nrm (x * y) ≤ (p : ℝ)⁻¹ ^ r * (p : ℝ)⁻¹ ^ s := by
      intro r s hr hs
      rw [← zpow_add₀ hpne]
      exact hle1 _ _ (hmul x y r s hr hs)
    have h1 : ∀ s, D y s → nrm (x * y) ≤ nrm x * (p : ℝ)⁻¹ ^ s := by
      intro s hs
      have hq : (0 : ℝ) < (p : ℝ)⁻¹ ^ s := by positivity
      rw [← div_le_iff₀ hq]
      exact hge1 x _ fun r hr => by rw [div_le_iff₀ hq]; exact key r s hr hs
    rcases (hnn x).eq_or_lt with h0 | h0
    · obtain ⟨s, hs⟩ := hex y
      have := h1 s hs
      rw [← h0, zero_mul] at this
      rw [← h0, zero_mul]
      exact this
    · rw [← div_le_iff₀' h0]
      exact hge1 y _ fun s hs => by rw [div_le_iff₀' h0]; exact h1 s hs
  have hnpos : ∀ x, nrm x = 0 → x = 0 := fun x h =>
    hsepL x fun n => (hchar x n).1 (by rw [h]; positivity)
  let f : RingNorm L :=
    { toFun := nrm
      map_zero' := hnz
      add_le' := hnadd
      neg' := hnneg
      mul_le' := hnmul
      eq_zero_of_map_eq_zero' := hnpos }
  letI inst : NormedCommRing L := { f.toNormedRing with mul_comm := mul_comm }
  have hnorm : ∀ x : L, ‖x‖ = nrm x := fun _ => rfl
  have hcharN : ∀ (x : L) (r : ℕ), ‖x‖ ≤ ((p : ℝ)⁻¹) ^ r ↔
      ∃ y : R, x = (p : L) ^ r * algebraMap R L y := by
    intro x r
    rw [hnorm, ← zpow_natCast, hchar, hDnat]
  have hcomplete : CompleteSpace L := by
    refine Metric.complete_of_convergent_controlled_sequences (fun n => (p : ℝ)⁻¹ ^ n)
      (fun n => pow_pos hp0 n) fun v hv => ?_
    have hstep : ∀ k : ℕ, ∃ z : R, v (k + 1) - v k = (p : L) ^ (k + 1) * algebraMap R L z := by
      intro k
      rw [← hDnat]
      by_contra h
      have h1 := hlow _ _ h
      rw [Nat.cast_succ, add_sub_cancel_right, zpow_natCast] at h1
      have h2 := hv k (k + 1) k (Nat.le_succ k) le_rfl
      rw [dist_eq_norm, hnorm] at h2
      linarith
    choose z hz using hstep
    obtain ⟨s, hs⟩ := hcomp z
    choose r hr using hs
    have htel : ∀ n, v n = v 0 + (p : L) *
        algebraMap R L (∑ i ∈ Finset.range n, (p : R) ^ i * z i) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, map_add, mul_add, ← add_assoc, ← ih, map_mul, map_pow,
          map_natCast]
        linear_combination hz n
    refine ⟨v 0 + (p : L) * algebraMap R L s, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hp1
    refine ⟨M, fun n hn => ?_⟩
    have hdiff : v n - (v 0 + (p : L) * algebraMap R L s) =
        (p : L) ^ (n + 1) * algebraMap R L (-r n) := by
      rw [htel n, map_neg]
      have := congrArg (algebraMap R L) (hr n)
      rw [map_sub, map_mul, map_pow, map_natCast] at this
      linear_combination (-(p : L)) * this
    have hb : ‖v n - (v 0 + (p : L) * algebraMap R L s)‖ ≤ (p : ℝ)⁻¹ ^ (n + 1) :=
      (hcharN _ _).2 ⟨_, hdiff⟩
    have hc : (p : ℝ)⁻¹ ^ (n + 1) ≤ (p : ℝ)⁻¹ ^ M :=
      pow_le_pow_of_le_one hp0.le hp1.le (by omega)
    rw [dist_eq_norm]
    linarith
  refine ⟨L, inst, hcomplete, inferInstance, inferInstance, hcharN, fun x => ?_⟩
  rw [hnorm, hnorm]
  refine le_antisymm ?_ ?_
  · have h : nrm ((p : L) * x) / (p : ℝ)⁻¹ ≤ nrm x :=
      hge1 x _ fun r hr => by
        rw [div_le_iff₀ hp0, ← zpow_add_one₀ hpne]
        exact hle1 _ _ (hup x r hr)
    rw [div_le_iff₀ hp0] at h
    linarith
  · refine hge1 _ _ fun r hr => ?_
    have h := hle1 _ _ (hdown x r hr)
    have e : (p : ℝ)⁻¹ ^ r = (p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ (r - 1) := by
      rw [mul_comm, ← zpow_add_one₀ hpne, sub_add_cancel]
    rw [e]
    exact mul_le_mul_of_nonneg_left h hp0.le
end _root_.GlobalTheory.AwayNorm
end GlobalTheory.AwayNorm
