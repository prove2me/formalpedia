-- Prove2me | Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:37:39.63117+00:00
-- url     : https://prove2.me/theorems/8794a2f5-3b13-4356-9297-c01919ec2f41
-- title:
--   Weil Deligne Param Monodromy Eq Zero Iff
-- statement:
--   Definitions and structural lemmas for Weil Deligne Param Monodromy Eq Zero Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/WeilDeligneParamMonodromyEqZeroIff.lean

import Mathlib
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_42.Thm_GlobalTheory_InertiaMovesRoot_exists_mem_Ine_apply_ne
import Theorems.hex_c5.hex_e5.Thm_GlobalTheory_TameCharUnique_exists_eq_mul
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso
import Theorems.hex_14.hex_9e.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso_of_smul
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_44.hex_c8.Thm_GlobalTheory_WeilDeligne_compactSpace_Ine
import Theorems.hex_86.hex_26.Thm_GlobalTheory_WeilDeligne_continuous_ineConj
import Theorems.hex_14.hex_d9.Thm_GlobalTheory_WeilDeligne_continuous_kummerChar
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_8e.hex_9a.Thm_GlobalTheory_WeilDeligne_eq_of_exp_smul_eq
import Theorems.hex_6b.hex_f1.Thm_GlobalTheory_WeilDeligne_exists_isFrobSS
import Theorems.hex_bf.hex_dd.Thm_GlobalTheory_WeilDeligne_exp_add_smul
import Theorems.hex_7b.hex_b1.Thm_GlobalTheory_WeilDeligne_exp_smul_mul
import Theorems.hex_20.hex_f7.Thm_GlobalTheory_WeilDeligne_isFrobSS_self
import Theorems.hex_f3.hex_15.Thm_GlobalTheory_WeilDeligne_kummerChar_ineConj
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_89.hex_3a.Thm_GlobalTheory_WeilDeligne_semiconj_exp
import Theorems.hex_d6.hex_5c.Thm_GlobalTheory_WeilDeligne_surjective_kummerChar
import Theorems.hex_98.hex_54.Thm_GlobalTheory_WeilDeligne_unif_mem
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
namespace GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
def IsTameChar (t : Ine (F := E) A →* Multiplicative ℤ_[l]) : Prop :=
  Continuous t ∧ Function.Surjective t
def tval (t : Ine (F := E) A →* Multiplicative ℤ_[l]) (σ : Ine (F := E) A) : Qbar l :=
  algebraMap ℚ_[l] (Qbar l) ((t σ).toAdd : ℚ_[l])
section Tame
variable {t t' : Ine (F := E) A →* Multiplicative ℤ_[l]}
omit [IsAlgClosure E Ω] in

@[simp] theorem tval_mul (σ τ : Ine (F := E) A) : tval t (σ * τ) = tval t σ + tval t τ := by
  simp [tval]
omit [IsAlgClosure E Ω] in

@[simp] theorem tval_one : tval t 1 = 0 := by simp [tval]
omit [IsAlgClosure E Ω] in

@[simp] theorem tval_pow (σ : Ine (F := E) A) (k : ℕ) : tval t (σ ^ k) = k * tval t σ := by
  simp [tval]
theorem isTameChar_tameL (h : IsPlaceOver A w) (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) :
    IsTameChar (tameL h hl) := by
  obtain ⟨σ, hσ, hx⟩ := GlobalTheory.InertiaMovesRoot.exists_mem_Ine_apply_ne E Ω A w h l Fact.out (unif w) unif_mem unif_notMem
    (rootOf Ω l (unifUnit w : E) 1) (by
      have := rootOf_pow (Ω := Ω) l (unifUnit w : E) 1
      rwa [pow_one] at this)
  exact ⟨continuous_kummerChar h hl _, surjective_kummerChar h hl _ hσ hx⟩
theorem IsTameChar.exists_mul (h : IsPlaceOver A w) (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal)
    (ht : IsTameChar t) (ht' : IsTameChar t') :
    ∃ c : Qbar l, c ≠ 0 ∧ ∀ σ, tval t σ = c * tval t' σ := by
  obtain ⟨c, hc⟩ := GlobalTheory.TameCharUnique.exists_eq_mul E Ω A w h l hl t t' ht.1 ht'.1 ht'.2
  refine ⟨algebraMap ℚ_[l] (Qbar l) (c : ℚ_[l]), ?_, fun σ => by simp [tval, hc]⟩
  obtain ⟨σ, hσ⟩ := ht.2 (Multiplicative.ofAdd 1)
  have := hc σ
  rw [hσ] at this
  intro h0
  rw [map_eq_zero, PadicInt.coe_eq_zero] at h0
  simp [h0] at this
theorem IsTameChar.tval_ineConj (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ht : IsTameChar t)
    (g : Weil h) (σ : Ine (F := E) A) :
    tval t (ineConj g σ) = ((normV w : ℕ) : Qbar l) ^ deg g * tval t σ := by
  obtain ⟨c, -, hc⟩ := ht.exists_mul h hl (isTameChar_tameL h hl)
  rw [hc, hc, mul_left_comm, tval, tameL, kummerChar_ineConj, map_mul, map_zpow₀, map_natCast]
  rfl
theorem IsTameChar.exists_tval_ne_zero (ht : IsTameChar t) {U : Subgroup (Ine (F := E) A)}
    (hU : IsOpen (U : Set (Ine (F := E) A))) : ∃ σ ∈ U, tval t σ ≠ 0 := by
  have := compactSpace_Ine (E := E) A
  have : Finite (Ine (F := E) A ⧸ U) := Subgroup.quotient_finite_of_isOpen _ hU
  obtain ⟨σ, hσ⟩ := ht.2 (Multiplicative.ofAdd 1)
  obtain ⟨d, hd, -, hσd⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := U)) σ
  exact ⟨σ ^ d, hσd, by simpa [tval, hσ] using hd.ne'⟩
end Tame
def IsMonodromy (t : Ine (F := E) A →* Multiplicative ℤ_[l]) (r : G E Ω →* GL n (Qbar l))
    (N : Matrix n n (Qbar l)) : Prop :=
  IsNilpotent N ∧ ∃ U : Subgroup (Ine (F := E) A), IsOpen (U : Set (Ine (F := E) A)) ∧
    ∀ σ ∈ U, (r σ : Matrix n n (Qbar l)) = exp (tval t σ • N)
def inePart {φ : Weil h} (hφ : deg φ = 1) (g : Weil h) : Ine (F := E) A :=
  ⟨((φ ^ deg g)⁻¹ * g : Weil h), deg_eq_zero_iff.mp (by simp [hφ])⟩
@[simp] theorem ineIncl_inePart {φ : Weil h} (hφ : deg φ = 1) (g : Weil h) :
    ineIncl h (inePart hφ g) = (φ ^ deg g)⁻¹ * g := rfl
@[simp] theorem inePart_zpow_mul {φ : Weil h} (hφ : deg φ = 1) (k : ℤ) (σ : Ine (F := E) A) :
    inePart hφ (φ ^ k * ineIncl h σ) = σ :=
  Subgroup.inclusion_injective (Ine_le_Weil h) (by
    show ineIncl h _ = ineIncl h _
    simp [hφ])
@[simp] theorem inePart_ineIncl {φ : Weil h} (hφ : deg φ = 1) (σ : Ine (F := E) A) :
    inePart hφ (ineIncl h σ) = σ := by
  simpa using inePart_zpow_mul hφ 0 σ
theorem inePart_mul {φ : Weil h} (hφ : deg φ = 1) (g g' : Weil h) :
    inePart hφ (g * g') = ineConj (φ ^ deg g')⁻¹ (inePart hφ g) * inePart hφ g' :=
  Subgroup.inclusion_injective (Ine_le_Weil h) (by
    show ineIncl h _ = ineIncl h _
    simp [zpow_add, mul_assoc])
def wdMat (t : Ine (F := E) A →* Multiplicative ℤ_[l]) {φ : Weil h} (hφ : deg φ = 1)
    (r : G E Ω →* GL n (Qbar l)) (N : Matrix n n (Qbar l)) (g : Weil h) : Matrix n n (Qbar l) :=
  (r g : Matrix n n (Qbar l)) * exp ((-tval t (inePart hφ g)) • N)
def toEndC (ι : Qbar l ≃+* ℂ) : Matrix n n (Qbar l) →+* End ℂ (n → ℂ) :=
  ((Matrix.toLinAlgEquiv' : Matrix n n ℂ ≃ₐ[ℂ] End ℂ (n → ℂ)) :
    Matrix n n ℂ →+* End ℂ (n → ℂ)).comp ι.toRingHom.mapMatrix
theorem toEndC_apply (ι : Qbar l ≃+* ℂ) (M : Matrix n n (Qbar l)) :
    toEndC ι M = Matrix.toLin' (M.map ι) := rfl
theorem toEndC_smul (ι : Qbar l ≃+* ℂ) (c : Qbar l) (M : Matrix n n (Qbar l)) :
    toEndC ι (c • M) = ι c • toEndC ι M := by
  rw [toEndC_apply, toEndC_apply, ← map_smul]
  congr 1
  ext; simp
theorem toEndC_injective (ι : Qbar l ≃+* ℂ) : Function.Injective (toEndC (n := n) ι) :=
  Matrix.toLin'.injective.comp (Matrix.map_injective ι.injective)
section Monodromy
variable {t t' : Ine (F := E) A →* Multiplicative ℤ_[l]} {r : G E Ω →* GL n (Qbar l)}
  {N N' : Matrix n n (Qbar l)} {φ φ' : Weil h}
omit [IsAlgClosure E Ω] in

theorem IsMonodromy.of_nhds (hN : IsNilpotent N)
    (hr : ∀ᶠ σ : Ine (F := E) A in nhds 1, (r σ : Matrix n n (Qbar l)) = exp (tval t σ • N)) :
    IsMonodromy t r N := by
  let e : Ine (F := E) A →* Matrix n n (Qbar l) :=
    { toFun := fun σ => exp (tval t σ • N)
      map_one' := by simp
      map_mul' := fun σ τ => by rw [tval_mul, exp_add_smul hN] }
  refine ⟨hN, (r.comp (Ine (F := E) A).subtype).eqLocus e.toHomUnits,
    Subgroup.isOpen_of_mem_nhds _ (g := 1) (hr.mono fun σ hσ => Units.ext hσ),
    fun σ hσ => congrArg Units.val hσ⟩
omit [IsAlgClosure E Ω] in

theorem isMonodromy_zero_iff : IsMonodromy t r 0 ↔ IsSmooth (r.comp (Weil h).subtype) := by
  constructor
  · rintro ⟨-, U, hU, H⟩
    exact .of_open hU U.one_mem fun σ hσ => Units.ext (by simpa using H σ hσ)
  · intro H
    refine .of_nhds IsNilpotent.zero ?_
    filter_upwards [H.mem_nhds (show (1 : Ine (F := E) A) ∈ _ by simp)] with σ hσ
    simpa using congrArg Units.val hσ
theorem IsMonodromy.unique (ht : IsTameChar t) (hN : IsMonodromy t r N)
    (hN' : IsMonodromy t r N') : N = N' := by
  obtain ⟨h1, U, hU, H⟩ := hN
  obtain ⟨h1', U', hU', H'⟩ := hN'
  obtain ⟨σ, hσ, h0⟩ := ht.exists_tval_ne_zero (U := U ⊓ U') (hU.inter hU')
  refine eq_of_exp_smul_eq h1 h1' h0 fun k => ?_
  rw [← tval_pow, ← H _ (pow_mem hσ.1 k), ← H' _ (pow_mem hσ.2 k)]
omit [IsAlgClosure E Ω] in

theorem IsMonodromy.smul {c : Qbar l} (hc : ∀ σ, tval t σ = c * tval t' σ)
    (hN : IsMonodromy t r N) : IsMonodromy t' r (c • N) := by
  obtain ⟨h1, U, hU, H⟩ := hN
  exact ⟨h1.smul c, U, hU, fun σ hσ => by rw [H σ hσ, hc, smul_smul, mul_comm]⟩
theorem IsMonodromy.comm (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ht : IsTameChar t)
    (hN : IsMonodromy t r N) (g : Weil h) :
    (r g : Matrix n n (Qbar l)) * N = ((normV w : ℕ) : Qbar l) ^ deg g • (N * r g) := by
  have hq : ((normV w : ℕ) : Qbar l) ^ deg g ≠ 0 :=
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr (one_lt_normV w).ne_bot)
  set M : Matrix n n (Qbar l) := (r g).val * N * (r g)⁻¹.val with hM
  have hM' : (r g : Matrix n n (Qbar l)) * N = M * r g := by rw [hM, Units.inv_mul_cancel_right]
  have hMn : IsNilpotent M := by
    obtain ⟨k, hk⟩ := hN.1
    exact ⟨k, by rw [hM, Units.conj_pow, hk, mul_zero, zero_mul]⟩
  have h2 : IsMonodromy t r ((((normV w : ℕ) : Qbar l) ^ deg g)⁻¹ • M) := by
    obtain ⟨h1, U, hU, H⟩ := hN
    refine .of_nhds (hMn.smul _) ?_
    have h0 : ineConj g⁻¹ (1 : Ine (F := E) A) = 1 := Subtype.ext (by simp)
    filter_upwards [(hU.preimage (continuous_ineConj g⁻¹)).mem_nhds
      (show ineConj g⁻¹ 1 ∈ U by rw [h0]; exact U.one_mem)] with σ hσ
    have h3 := H _ hσ
    rw [ht.tval_ineConj hl, deg_inv, zpow_neg] at h3
    have h4 := semiconj_exp (x := (r g : Matrix n n (Qbar l)))
      (h1.smul ((((normV w : ℕ) : Qbar l) ^ deg g)⁻¹ * tval t σ))
      (hMn.smul ((((normV w : ℕ) : Qbar l) ^ deg g)⁻¹ * tval t σ))
      (by rw [mul_smul_comm, smul_mul_assoc, hM'])
    rw [← h3, ← Units.val_mul, ← map_mul] at h4
    rw [smul_smul, mul_comm (tval t σ), ← Units.mul_left_inj (r g), ← h4, ← Units.val_mul,
      ← map_mul]
    simp [← mul_assoc]
  rw [hM', ← smul_mul_assoc]
  congr 1
  rw [hN.unique ht h2, smul_inv_smul₀ hq]
theorem IsMonodromy.mul_exp (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ht : IsTameChar t)
    (hN : IsMonodromy t r N) (g : Weil h) (s : Qbar l) :
    (r g : Matrix n n (Qbar l)) * exp (s • N) =
      exp ((((normV w : ℕ) : Qbar l) ^ deg g * s) • N) * r g :=
  semiconj_exp (hN.1.smul _) (hN.1.smul _) (by
    rw [mul_smul_comm, hN.comm hl ht, smul_mul_assoc, smul_smul, mul_comm])
theorem IsTameChar.tval_inePart_mul (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ht : IsTameChar t)
    (hφ : deg φ = 1) (g g' : Weil h) :
    tval t (inePart hφ (g * g')) = (((normV w : ℕ) : Qbar l) ^ deg g')⁻¹ * tval t (inePart hφ g) +
      tval t (inePart hφ g') := by
  rw [inePart_mul, tval_mul, ht.tval_ineConj hl]
  simp [hφ]
theorem wdMat_ineIncl (hφ : deg φ = 1) (σ : Ine (F := E) A) :
    wdMat t hφ r N (ineIncl h σ) = (r σ : Matrix n n (Qbar l)) * exp ((-tval t σ) • N) := by
  rw [wdMat, inePart_ineIncl]; rfl
@[simp] theorem wdMat_zero (hφ : deg φ = 1) (g : Weil h) :
    wdMat t hφ r 0 g = (r g : Matrix n n (Qbar l)) := by simp [wdMat]
theorem wdMat_one (hφ : deg φ = 1) : wdMat t hφ r N 1 = 1 := by
  simpa using wdMat_ineIncl (t := t) (r := r) (N := N) hφ 1
theorem IsMonodromy.wdMat_mul (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ht : IsTameChar t)
    (hN : IsMonodromy t r N) (hφ : deg φ = 1) (g g' : Weil h) :
    wdMat t hφ r N (g * g') = wdMat t hφ r N g * wdMat t hφ r N g' := by
  have hq : ((normV w : ℕ) : Qbar l) ^ deg g' ≠ 0 :=
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr (one_lt_normV w).ne_bot)
  rw [wdMat, wdMat, wdMat, ht.tval_inePart_mul hl, neg_add, exp_add_smul hN.1, Subgroup.coe_mul,
    map_mul, Units.val_mul, mul_assoc, mul_assoc, ← mul_assoc (r g' : Matrix n n (Qbar l)),
    hN.mul_exp hl ht, mul_neg, mul_inv_cancel_left₀ hq, mul_assoc]
theorem IsMonodromy.wdMat_comm (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ht : IsTameChar t)
    (hN : IsMonodromy t r N) (hφ : deg φ = 1) (g : Weil h) :
    wdMat t hφ r N g * N = ((normV w : ℕ) : Qbar l) ^ deg g • (N * wdMat t hφ r N g) := by
  rw [wdMat, mul_assoc, exp_smul_mul hN.1, ← mul_assoc, hN.comm hl ht, smul_mul_assoc, mul_assoc]
theorem IsMonodromy.exists_conj (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ht : IsTameChar t)
    (hN : IsMonodromy t r N) (hφ : deg φ = 1) (hφ' : deg φ' = 1) :
    ∃ b : Qbar l, ∀ g, exp (b • N) * wdMat t hφ r N g = wdMat t hφ' r N g * exp (b • N) := by
  set q : Qbar l := ((normV w : ℕ) : Qbar l) with hq
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr (one_lt_normV w).ne_bot
  have hq1 : 1 - q⁻¹ ≠ 0 := by
    rw [sub_ne_zero, ne_comm, Ne, inv_eq_one]
    exact Nat.cast_ne_one.mpr (one_lt_normV w).ne'
  let D : Weil h → Qbar l := fun g => tval t (inePart hφ' g) - tval t (inePart hφ g)
  have hD : ∀ g g', D (g * g') = (q ^ deg g')⁻¹ * D g + D g' := fun g g' => by
    simp only [D, ht.tval_inePart_mul hl]; ring
  have hD0 : ∀ g, deg g = 0 → D g = 0 := fun g hg => by
    have e : g = ineIncl h ⟨g, deg_eq_zero_iff.mp hg⟩ := rfl
    rw [e]; simp [D]
  have key : ∀ g, D g = (1 - (q ^ deg g)⁻¹) * (D φ / (1 - q⁻¹)) := fun g => by
    have h1 := hD (φ * g) ((φ * g)⁻¹ * (g * φ))
    have h0 : deg ((φ * g)⁻¹ * (g * φ)) = 0 := by simp only [deg_mul, deg_inv]; ring
    rw [mul_inv_cancel_left, hD0 _ h0, h0, hD, hD, hφ, zpow_one, zpow_zero, inv_one, one_mul,
      add_zero] at h1
    rw [← mul_div_assoc, eq_div_iff hq1]
    linear_combination -h1
  refine ⟨D φ / (1 - q⁻¹), fun g => ?_⟩
  have h2 := hN.mul_exp hl ht g ((q ^ deg g)⁻¹ * (D φ / (1 - q⁻¹)))
  rw [mul_inv_cancel_left₀ (zpow_ne_zero _ hq0)] at h2
  rw [wdMat, wdMat, ← mul_assoc, ← h2, mul_assoc, mul_assoc, ← exp_add_smul hN.1,
    ← exp_add_smul hN.1]
  congr 3
  have := key g
  simp only [D] at this ⊢
  linear_combination this
def IsMonodromy.rep (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ht : IsTameChar t)
    (hN : IsMonodromy t r N) (hφ : deg φ = 1) (ι : Qbar l ≃+* ℂ) :
    Representation ℂ (Weil h) (n → ℂ) where
  toFun g := toEndC ι (wdMat t hφ r N g)
  map_one' := by rw [wdMat_one, map_one]
  map_mul' g g' := by rw [hN.wdMat_mul hl ht, map_mul]
@[simp] theorem IsMonodromy.rep_apply (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ht : IsTameChar t)
    (hN : IsMonodromy t r N) (hφ : deg φ = 1) (ι : Qbar l ≃+* ℂ) (g : Weil h) :
    hN.rep hl ht hφ ι g = toEndC ι (wdMat t hφ r N g) := rfl
theorem IsMonodromy.isSmooth_rep (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ht : IsTameChar t)
    (hN : IsMonodromy t r N) (hφ : deg φ = 1) (ι : Qbar l ≃+* ℂ) :
    IsSmooth (hN.rep hl ht hφ ι) := by
  obtain ⟨U, hU, H⟩ := hN.2
  refine .of_open hU U.one_mem fun σ hσ => ?_
  rw [hN.rep_apply, wdMat_ineIncl, H σ hσ, ← exp_add_smul hN.1]
  simp
theorem IsMonodromy.rep_comm (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ht : IsTameChar t)
    (hN : IsMonodromy t r N) (hφ : deg φ = 1) (ι : Qbar l ≃+* ℂ) (g : Weil h) :
    hN.rep hl ht hφ ι g * toEndC ι N =
      ((normV w : ℕ) : ℂ) ^ deg g • (toEndC ι N * hN.rep hl ht hφ ι g) := by
  rw [hN.rep_apply, ← map_mul, hN.wdMat_comm hl ht, toEndC_smul, map_mul, map_zpow₀, map_natCast]
end Monodromy
def IsWDOfWith (t : Ine (F := E) A →* Multiplicative ℤ_[l]) {φ : Weil h} (hφ : deg φ = 1)
    (ι : Qbar l ≃+* ℂ) (r : G E Ω →* GL n (Qbar l)) (x : WD h) : Prop :=
  ∃ (N : Matrix n n (Qbar l)) (a : WDRep h (n → ℂ)), IsMonodromy t r N ∧
    IsFrobSS (fun g => toEndC ι (wdMat t hφ r N g)) (toEndC ι N) a ∧ WD.mk a = x
def IsWDOf (ι : Qbar l ≃+* ℂ) (r : G E Ω →* GL n (Qbar l)) (x : WD h) : Prop :=
  ∃ t : Ine (F := E) A →* Multiplicative ℤ_[l], IsTameChar t ∧
    ∃ (φ : Weil h) (hφ : deg φ = 1), IsWDOfWith t hφ ι r x
variable (h) in
open Classical in

def wdOf (_hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ι : Qbar l ≃+* ℂ) (r : G E Ω →* GL n (Qbar l)) :
    WD h :=
  if H : ∃ x : WD h, IsWDOf ι r x then H.choose else WD.mk (WDRep.diag h fun _ : n => 1)
section Param
variable {t : Ine (F := E) A →* Multiplicative ℤ_[l]} {r : G E Ω →* GL n (Qbar l)}
  {N : Matrix n n (Qbar l)} {φ : Weil h} {ι : Qbar l ≃+* ℂ}
  (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal)
include hl in

theorem IsMonodromy.exists_isFrobSS (ht : IsTameChar t) (hN : IsMonodromy t r N) (hφ : deg φ = 1)
    (ι : Qbar l ≃+* ℂ) : ∃ a : WDRep h (n → ℂ),
      IsFrobSS (fun g => toEndC ι (wdMat t hφ r N g)) (toEndC ι N) a :=
  WeilDeligne.exists_isFrobSS (hN.rep hl ht hφ ι) _ (hN.isSmooth_rep hl ht hφ ι) (hN.1.map _)
    (hN.rep_comm hl ht hφ ι)
include hl in

theorem IsWDOf.unique {x y : WD h} (hx : IsWDOf ι r x) (hy : IsWDOf ι r y) : x = y := by
  obtain ⟨t, ht, φ, hφ, N, a, hN, ha, rfl⟩ := hx
  obtain ⟨t', ht', φ', hφ', N', b, hN', hb, rfl⟩ := hy
  obtain ⟨c, hc0, hc⟩ := ht.exists_mul h hl ht'
  obtain rfl : N' = c • N := hN'.unique ht' (hN.smul hc)
  obtain ⟨a', ha'⟩ := hN.exists_isFrobSS hl ht hφ' ι
  obtain ⟨s, hs⟩ := hN.exists_conj hl ht hφ hφ'
  obtain ⟨u, hu⟩ := (isUnit_exp (hN.1.smul s)).map (toEndC ι)
  have h1 : a.Iso a' := ha.iso ha' (LinearMap.GeneralLinearGroup.toLinearEquiv u)
    (fun g v => by
      show ((u : End ℂ (n → ℂ)) * toEndC ι (wdMat t hφ r N g)) v =
        (toEndC ι (wdMat t hφ' r N g) * (u : End ℂ (n → ℂ))) v
      rw [hu, ← map_mul, hs, map_mul])
    (fun v => by
      show ((u : End ℂ (n → ℂ)) * toEndC ι N) v = (toEndC ι N * (u : End ℂ (n → ℂ))) v
      rw [hu, ← map_mul, exp_smul_mul hN.1, map_mul])
  have e : ∀ g, wdMat t' hφ' r (c • N) g = wdMat t hφ' r N g := fun g => by
    rw [wdMat, wdMat, hc, smul_smul, neg_mul, mul_comm c]
  simp only [e, toEndC_smul] at hb
  exact WD.sound (h1.trans (ha'.iso_of_smul ((map_ne_zero ι).mpr hc0) hb))
theorem IsWDOf.wdOf_eq {x : WD h} (hx : IsWDOf ι r x) : wdOf h hl ι r = x := by
  rw [wdOf, dif_pos ⟨x, hx⟩]
  exact (Exists.choose_spec (⟨x, hx⟩ : ∃ x : WD h, IsWDOf ι r x)).unique hl hx
theorem wdOf_eq_mk (a : WDRep h (n → ℂ)) (ha : a.N = 0)
    (hr : ∀ g : Weil h, toEndC ι (r g : Matrix n n (Qbar l)) = a.ρ g) :
    wdOf h hl ι r = WD.mk a := by
  refine IsWDOf.wdOf_eq hl ⟨_, isTameChar_tameL h hl, _, deg_frob, 0, a,
    (isMonodromy_zero_iff (h := h)).mpr (a.smooth.of_le fun g hg => ?_), ?_, rfl⟩
  · exact Units.val_eq_one.mp ((map_eq_one_iff _ (toEndC_injective ι)).mp ((hr g).trans hg))
  · simp only [wdMat_zero, hr, map_zero, ← ha]
    exact isFrobSS_self a
end Param
section Examples
variable (l) in

def kummerRep (a : Eˣ) : G E Ω →* GL (Fin 2) (Qbar l) :=
  MonoidHom.toHomUnits
    { toFun := fun σ => !![algebraMap ℚ_[l] (Qbar l) ((cycZ E Ω l σ : ℤ_[l]ˣ) : ℤ_[l]),
        algebraMap ℚ_[l] (Qbar l) (kummer l a σ); 0, 1]
      map_one' := by simp [Matrix.one_fin_two]
      map_mul' := fun σ τ => by
        simp [kummer_mul, add_comm]
        simp [Algebra.smul_def] }
example (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ι : Qbar l ≃+* ℂ) :
    wdOf h hl ι (1 : G E Ω →* GL n (Qbar l)) = WD.mk (WDRep.diag h fun _ : n => 1) :=
  wdOf_eq_mk hl _ rfl fun g => LinearMap.ext fun v => funext fun i => by simp
end Examples
end GlobalTheory.WeilDeligne


