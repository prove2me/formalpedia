-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.exists_phiBridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:03:08.817439+00:00
-- url     : https://prove2.me/submissions/b5458efe-2d75-4c75-bd70-c53a6c41e32a

import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_7b.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffSubstAlgHom
import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_48.hex_93.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_isUnit_qA
import Theorems.hex_1f.hex_8a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_qA_mem
import Theorems.hex_5a.hex_18.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_quot_mem
import Theorems.hex_6e.hex_26.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_rd_of
import Theorems.hex_5e.hex_47.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PB_constantCoeff_substAlgHom
import Theorems.hex_71.hex_20.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PB_shiftEquiv_X
import Theorems.hex_40.hex_9a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PB_shiftEquiv_symm_X
import Theorems.hex_18.hex_8e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PB_subst_injective
import Theorems.hex_5a.hex_aa.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierD_injective
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_bf.hex_b7.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__pow_mem_5da806aa3c9a
import Theorems.hex_98.hex_ac.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_isUnit____b36b6b6d04ad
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
    [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (W : LocWach PD LL O v n)
    (hcase : Formalism.MainNotions.LiftingTheory.CaseA W) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ)
    (hO : ∀ x : O, 0 ≤ v (algebraMap O LL x)) (hinj : Function.Injective (algebraMap O LL)) :
    Nonempty (PhiBridge W) := by
  classical
  have hp1 : PD.p - 1 + 1 = PD.p := Nat.sub_add_cancel PD.hp.one_lt.le
  have hpos : PD.p - 1 ≠ 0 := by have := PD.hp.two_le; omega

  have hlO0 : ((PD.p : ℕ) : O) ≠ 0 := by
    intro h
    have h1 := W.v_l
    rw [← map_natCast (algebraMap O LL), h, _root_.map_zero, AddValuation.map_zero] at h1
    exact WithTop.top_ne_coe h1
  have hlm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    have h1 : ((PD.p : ℕ) : O) * ((u⁻¹ : Oˣ) : O) = 1 := by rw [← hu, Units.mul_inv]
    have h2 := congrArg (fun z => v (algebraMap O LL z)) h1
    simp only [_root_.map_mul, _root_.map_one, AddValuation.map_mul, AddValuation.map_one,
      map_natCast, W.v_l] at h2
    have h3 : (1 : WithTop ℚ) ≤ 0 := by
      calc (1 : WithTop ℚ) = 1 + 0 := (add_zero _).symm
        _ ≤ 1 + v (algebraMap O LL ((u⁻¹ : Oˣ) : O)) := add_le_add le_rfl (hO _)
        _ = 0 := h2
    have h4 : (0 : WithTop ℚ) < 1 := by exact_mod_cast (zero_lt_one : (0 : ℚ) < 1)
    exact absurd h3 (not_le.2 h4)
  have hres : IsLocalRing.residue O ((PD.p : ℕ) : O) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 hlm

  obtain ⟨hK, hs, hp2⟩ := hcase
  have hfr : Module.finrank K₀ K = 1 := by
    rw [← (LinearEquiv.ofBijective (Algebra.linearMap K₀ K) hK).finrank_eq, Module.finrank_self]
  have hR : GS.RD W := GS.rd_of W ((hP9 T hT hs hp2).2.2 hfr).1
  obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, -, hsub⟩ := id hR
  have hπ₁ : W.π₀₁ = (w₁ : LetA O n) 0 * X ^ (PD.p - 1) := congrFun hw₁ 0
  have hw₁u : IsUnit ((w₁ : LetA O n) 0) :=
    w₁.isUnit.map (Pi.evalMonoidHom (fun _ : ZMod n => PowerSeries O) 0)
  have hw₂u : IsUnit ((w₂ : LetA O n) 0) :=
    w₂.isUnit.map (Pi.evalMonoidHom (fun _ : ZMod n => PowerSeries O) 0)
  have h0 : constantCoeff W.π₀₁ = 0 := by
    rw [hπ₁, _root_.map_mul, _root_.map_pow, constantCoeff_X, zero_pow hpos, mul_zero]
  have hne : W.π₀₁ ≠ 0 := by
    rw [hπ₁]
    exact mul_ne_zero hw₁u.ne_zero (pow_ne_zero _ X_ne_zero)
  set σ : PowerSeries O →ₐ[O] PowerSeries O := substAlgHom (HasSubst.of_constantCoeff_zero' h0) with hσdef
  have hσX : σ X = W.π₀₁ := substAlgHom_X _
  have hσinj : Function.Injective σ := PB.subst_injective h0 hne
  have hσapp : ∀ F, σ F = PowerSeries.subst W.π₀₁ F := fun F => by
    rw [hσdef, coe_substAlgHom]

  have hw₂mem : (w₂ : LetA O n) ∈ W.AΔ := by
    have hc : W.π₀ * qA W ^ (PD.p - 1) ∈ W.AΔ :=
      W.AΔ.mul_mem (GS.π₀_mem W) (W.AΔ.pow_mem (GS.qA_mem W) _)
    have hcu : IsUnit (algebraMap (LetA O n) W.EE (W.π₀ * qA W ^ (PD.p - 1))) := by
      rw [_root_.map_mul, _root_.map_pow]
      exact (GS.isUnit_π₀ hR).mul ((GS.isUnit_qA hR).pow _)
    refine GS.quot_mem W hc hcu ?_
    have e : W.π₀ * qA W ^ (PD.p - 1) * (w₂ : LetA O n) = W.φA W.π₀ := by rw [hw₂]; ring
    rw [e]
    have := GS.φpow_mem W 1 (GS.π₀_mem W)
    rwa [pow_one] at this
  obtain ⟨Fw, hFw⟩ := hsub _ hw₂mem
  set W' := Fw 0
  have hσW' : σ W' = (w₂ : LetA O n) 0 := by rw [hσapp, hFw 0]; rfl
  have hW'u : IsUnit W' := by
    rw [isUnit_iff_constantCoeff]
    have := (isUnit_iff_constantCoeff.1 hw₂u)
    rwa [← hσW', hσdef, PB.constantCoeff_substAlgHom h0] at this

  have hφ0 : constantCoeff (W' * X * (X + C ((PD.p : ℕ) : O)) ^ (PD.p - 1)) = 0 := by
    rw [_root_.map_mul, _root_.map_mul, constantCoeff_X, mul_zero, zero_mul]
  set φY : PowerSeries O →ₐ[O] PowerSeries O := substAlgHom (HasSubst.of_constantCoeff_zero' hφ0)
  have hφYX : φY X = W' * X * (X + C ((PD.p : ℕ) : O)) ^ (PD.p - 1) := substAlgHom_X _
  have hφ₀π : W.φ₀ W.π₀₁ = (w₂ : LetA O n) 0 * W.π₀₁ * (W.π₀₁ + C ((PD.p : ℕ) : O)) ^ (PD.p - 1) := by
    have h := congrFun hw₂ 0
    have e1 : W.φA W.π₀ 0 = W.φ₀ W.π₀₁ := rfl
    rw [e1] at h
    rw [h]
    show (w₂ : LetA O n) 0 * W.π₀₁ * (W.π₀₁ + ((PD.p : ℕ) : LetA O n) 0) ^ (PD.p - 1) = _
    rw [Pi.natCast_apply, map_natCast]
  have hσφ : σ.toRingHom.comp φY.toRingHom = W.φ₀.toRingHom.comp σ.toRingHom := by
    have hX1 : (σ.toRingHom.comp φY.toRingHom) X =
        (w₂ : LetA O n) 0 * W.π₀₁ * (W.π₀₁ + C ((PD.p : ℕ) : O)) ^ (PD.p - 1) := by
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.comp_apply, hφYX,
        _root_.map_mul, _root_.map_pow, _root_.map_add, hσX, hσW', PB.algC]
    apply PB.ringHom_ext_nil
    · intro r
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.comp_apply, PB.algC]
    · rw [hX1, ← hφ₀π]
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.comp_apply, hσX]
    · rw [hX1, _root_.map_mul, _root_.map_mul, h0, mul_zero, zero_mul]
      exact IsNilpotent.zero

  set τ := PB.shiftEquiv ((PD.p : ℕ) : O) hlm
  have hτX : τ X = X + C ((PD.p : ℕ) : O) := PB.shiftEquiv_X _ _
  have hτsX : τ.symm X = X - C ((PD.p : ℕ) : O) := PB.shiftEquiv_symm_X _ _
  have hτC : ∀ r, τ.symm (C r) = C r := fun r => PB.algC τ.symm.toAlgHom r
  have hτC' : ∀ r, τ (C r) = C r := fun r => PB.algC τ.toAlgHom r
  set φX : PowerSeries O →ₐ[O] PowerSeries O := τ.symm.toAlgHom.comp (φY.comp τ.toAlgHom)
  have hφXapp : ∀ F, φX F = τ.symm (φY (τ F)) := fun F => rfl
  have hτXl : τ (X - C ((PD.p : ℕ) : O)) = X := by
    rw [_root_.map_sub, hτX, hτC']; ring
  set u := τ.symm W'
  have hφX0 : φX (X - C ((PD.p : ℕ) : O)) = u * (X - C ((PD.p : ℕ) : O)) * X ^ (PD.p - 1) := by
    rw [hφXapp, hτXl, hφYX, _root_.map_mul, _root_.map_mul, _root_.map_pow, _root_.map_add, hτsX, hτC]
    ring
  have hφXX : φX X = u * (X - C ((PD.p : ℕ) : O)) * X ^ (PD.p - 1) + C ((PD.p : ℕ) : O) := by
    have : X = (X - C ((PD.p : ℕ) : O)) + C ((PD.p : ℕ) : O) := by ring
    conv_lhs => rw [this]
    rw [_root_.map_add, hφX0, PB.algC]
  have hφred : ∀ f : PowerSeries O, (φX f).map (IsLocalRing.residue O) =
      PowerSeries.subst ((u * X ^ PD.p).map (IsLocalRing.residue O)) (f.map (IsLocalRing.residue O)) := by
    have hc0 : constantCoeff ((u * X ^ PD.p).map (IsLocalRing.residue O)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        _root_.map_mul, _root_.map_pow, constantCoeff_X, zero_pow (by have := PD.hp.two_le; omega),
        mul_zero, _root_.map_zero]
    let ψ : PowerSeries (IsLocalRing.ResidueField O) →ₐ[IsLocalRing.ResidueField O]
      PowerSeries (IsLocalRing.ResidueField O) := substAlgHom (HasSubst.of_constantCoeff_zero' hc0)
    have hψX : ψ X = (u * X ^ PD.p).map (IsLocalRing.residue O) := substAlgHom_X _
    have hX1 : ((map (IsLocalRing.residue O)).comp φX.toRingHom) X =
        (u * X ^ PD.p).map (IsLocalRing.residue O) := by
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.comp_apply, hφXX,
        _root_.map_add, _root_.map_mul, _root_.map_sub, _root_.map_pow, map_X, map_C, hres,
        _root_.map_zero, sub_zero, add_zero]
      rw [mul_assoc, ← pow_succ', hp1]
    have h := PB.ringHom_ext_nil (h₁ := (map (IsLocalRing.residue O)).comp φX.toRingHom)
      (h₂ := ψ.toRingHom.comp (map (IsLocalRing.residue O)))
      (fun r => by simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.comp_apply,
        PB.algC, map_C])
      (by rw [hX1]; simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.comp_apply,
        map_X, hψX])
      (by rw [hX1, hc0]; exact IsNilpotent.zero)
    intro f
    have := RingHom.congr_fun h f
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.comp_apply] at this
    rw [this]
    show ψ _ = _
    rw [coe_substAlgHom]
  let P : PhiData O PD.p :=
    { φ := φX
      u := u
      hu := hW'u.map τ.symm
      hl := hlm
      hl0 := hlO0
      hφ0 := hφX0
      hred := hφred }
  let ι : PowerSeries O →ₐ[O] PowerSeries O := σ.comp τ.toAlgHom
  have hιapp : ∀ F, ι F = σ (τ F) := fun F => rfl
  have hγ : ∀ δ ∈ W.DelF, (W.γ₀ δ).toRingHom.comp σ.toRingHom = σ.toRingHom := by
    intro δ hδ
    have hπ : W.γ₀ δ W.π₀₁ = W.π₀₁ := congrFun (GS.π₀_mem W δ hδ) 0
    apply PB.ringHom_ext_nil
    · intro r
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.comp_apply, PB.algC]
    · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.comp_apply, hσX, hπ]
    · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.comp_apply, hσX, hπ, h0]
      exact IsNilpotent.zero
  exact ⟨{
    P := P
    ι := ι
    inj := hσinj.comp τ.injective
    ι_X := by rw [hιapp, hτX, _root_.map_add, hσX, PB.algC]
    ι_φ := fun F => by
      rw [hιapp, hιapp]
      show σ (τ (τ.symm (φY (τ F)))) = W.φ₀ (σ (τ F))
      rw [AlgEquiv.apply_symm_apply]
      exact RingHom.congr_fun hσφ (τ F)
    range := fun a ha i => by
      obtain ⟨F, hF⟩ := hsub a ha
      refine ⟨τ.symm (F i), ?_⟩
      rw [hιapp, AlgEquiv.apply_symm_apply, hσapp, hF i]
      rfl
    mem := fun F δ hδ => by
      funext i
      rw [GS.γA_apply]
      exact RingHom.congr_fun (hγ δ hδ) (τ F) }⟩
end Formalism.MainNotions.N.FrobeniusPowerSeries
