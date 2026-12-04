-- Prove2me | Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZColC
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T09:49:49.460154+00:00
-- url     : https://prove2.me/theorems/5cc42276-e863-5322-abca-00b23241a3f8
-- title:
--   NZCol C
-- statement:
--   Definitions and structural lemmas for NZCol C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColC.lean

import Definitions.hex_01.hex_de.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ClassRecordRowDimensionZero
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
namespace Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
section Std
variable (K : Type) [Field K] [NumberField K] [StarRing K] (ι : Type) [Fintype ι] [DecidableEq ι]
abbrev stdHLat : HLat K where
  V := ι → K
  ι := ι
  b := Pi.basisFun K ι
  X := fun _ => 1
  L := Submodule.span (𝓞 K) (Set.range (Pi.basisFun K ι))
theorem stdHLat_span : Submodule.span K ((stdHLat K ι).L : Set (stdHLat K ι).V) = ⊤ := by
  show Submodule.span K ((Submodule.span (𝓞 K) (Set.range (stdHLat K ι).b) : Submodule (𝓞 K) (ι → K)) : Set (ι → K)) = ⊤
  rw [Submodule.span_span_of_tower]
  exact (stdHLat K ι).b.span_eq
theorem stdHLat_good : (stdHLat K ι).Good := by
  refine ⟨fun _ => ?_, Submodule.fg_span (Set.finite_range _), stdHLat_span K ι⟩
  rw [show (stdHLat K ι).X _ = 1 from rfl, Matrix.det_one]
  exact isUnit_one
variable {K ι} (σ : K →+* ℂ)
abbrev FK (ι : Type) : Type := ι → Unit → ℂ
def eF (ι : Type) : (ι → ℂ) ≃ₗ[ℂ] FK ι where
  toFun f := fun c _ => f c
  invFun g := fun c => g c ()
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
def slK : (ι → K) →ₛₗ[σ] FK ι where
  toFun x := fun c _ => σ (x c)
  map_add' x y := by funext _ _; simp
  map_smul' c x := by funext _ _; simp
theorem slK_basis : LinearIndependent ℂ (fun i => slK σ ((stdHLat K ι).b i)) ∧
    Submodule.span ℂ (Set.range (fun i => slK σ ((stdHLat K ι).b i))) = ⊤ := by
  have h : (fun i => slK σ ((stdHLat K ι).b i)) = ((Pi.basisFun ℂ ι).map (eF ι)) := by
    funext i c y
    show σ ((stdHLat K ι).b i c) = (Pi.basisFun ℂ ι) i c
    show σ ((Pi.basisFun K ι) i c) = _
    rw [Pi.basisFun_apply, Pi.basisFun_apply]
    by_cases hc : c = i
    · subst hc; simp
    · simp [Pi.single_eq_of_ne hc]
  rw [h]
  exact ⟨((Pi.basisFun ℂ ι).map (eF ι)).linearIndependent, ((Pi.basisFun ℂ ι).map (eF ι)).span_eq⟩
theorem fcoord_std (v : InfinitePlace K) (x : ι → K) (i : ι) :
    Formalism.HermitianLatticesTheory.fcoord (Pi.basisFun K ι) (fun _ => (1 : Matrix ι ι ℂ)) v x i = v.embedding (x i) := by
  classical
  simp [Formalism.HermitianLatticesTheory.fcoord, Formalism.HermitianLatticesTheory.vecAt]
theorem maj_std (x : ι → K) :
    (Formalism.HermitianLatticesTheory.majAt (stdHLat K ι).b (stdHLat K ι).X (InfinitePlace.mk σ) x x).re = ∑ c, ‖σ (x c)‖ ^ 2 := by
  show (∑ i : ι, star (Formalism.HermitianLatticesTheory.fcoord (Pi.basisFun K ι) (fun _ => (1 : Matrix ι ι ℂ)) _ x i) *
    Formalism.HermitianLatticesTheory.fcoord (Pi.basisFun K ι) (fun _ => (1 : Matrix ι ι ℂ)) _ x i).re = _
  simp only [fcoord_std, Complex.star_def]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, InfinitePlace.norm_embedding_eq,
    InfinitePlace.apply]
end Std
section Member
variable {R : Ranks} {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R) (K : ClsPkg)
abbrev chainN : ColumnChain R Tau hc :=
  { chain3 hc K with
    Y := fun _ => Unit
    de := fun _ _ _ => 1
    de_ne := fun _ _ _ => one_ne_zero
    unf := fun _ _ _ => LinearMap.id }
instance (i : ℕ) : Fintype (K.cls i) := K.clsFin i
instance (i : ℕ) : DecidableEq (K.cls i) := Classical.decEq _
instance (i : ℕ) (c : K.cls i) : Group (K.stab i c) := K.stabGrp i c
variable (T : ℕ) [hT : Fact T.Prime]
def rhoN (ι : Type) : (ZMod T)ˣ →* (FK ι →ₗ[ℂ] FK ι) :=
  (algebraMap ℂ (Module.End ℂ (FK ι))).toMonoidHom.comp ((Units.coeHom ℂ).comp (chiU T))
abbrev atTN (Dst : ℝ) (hD : 0 < Dst) (du : ℕ) (hdu : 0 < du) (Gam : ℝ) (hG : 1 < Gam) :
    ColumnsAtT R (chainN hc K) :=
  haveI : NeZero T := ⟨hT.out.ne_zero⟩
  { T := T
    T_prime := hT.out
    vT := Fin R.f
    card_vT := Fintype.card_fin _
    Fv := fun _ => ZMod T
    card_Fv := fun _ => ZMod.card T
    psiT := fun _ => ZMod.stdAddChar
    psiT_ne := fun _ => by
      have := ZMod.isPrimitive_stdAddChar T (one_ne_zero (α := ZMod T))
      rwa [AddChar.mulShift_one] at this
    rhoT := fun _ => rhoN T (K.cls 0)
    Mu0 := ⊤
    Mu0_fd := inferInstanceAs (FiniteDimensional ℂ (⊤ : Submodule ℂ (FK (K.cls 0))))
    Mu0_stable := fun _ _ => le_top
    duStar := du
    duStar_pos := hdu
    Dstar := Dst
    Dstar_pos := hD
    GamP := Gam
    one_lt_gammaP := hG }
variable (Dst : ℝ) (hD : 0 < Dst) (du : ℕ) (hdu : 0 < du) (Gam : ℝ) (hG : 1 < Gam)
abbrev periodN (Mt : Type) [AddCommGroup Mt] [Module ℂ Mt] (per : FK (K.cls R.m) →ₗ[ℂ] Mt →ₗ[ℂ] ℂ) :
    PeriodMap R (chainN hc K) where
  Mt := Mt
  Wz := FK (K.cls R.m)
  evz := LinearMap.id
  Wrow := FK (K.cls R.m)
  lowerMap := LinearMap.id
  period := per
end Member
section Forms
variable {R : Ranks} {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R) (K : ClsPkg) (T : ℕ) [hT : Fact T.Prime]
  (Dst : ℝ) (hD : 0 < Dst) (du : ℕ) (hdu : 0 < du) (Gam : ℝ) (hG : 1 < Gam)
  (Mt : Type) [AddCommGroup Mt] [Module ℂ Mt] (per : FK (K.cls R.m) →ₗ[ℂ] Mt →ₗ[ℂ] ℂ)
  {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (embLL : LL →+* ℂ)
  (Pl : Rows.Places LL) (hTau : Fintype.card Tau = R.f)
theorem card_stab_ne (i : ℕ) (c : K.cls i) : ((Nat.card (K.stab i c) : ℕ) : ℂ) ≠ 0 := by
  have := K.stabFin i c
  have := K.stabGrp i c
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
def ipS (ι : Type) [Fintype ι] : FK ι →ₗ⋆[ℂ] FK ι →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun f g => ∑ c, starRingEnd ℂ (f c ()) * g c ())
    (by intros; simp [add_mul, Finset.sum_add_distrib]) (by intros; simp [mul_assoc, Finset.mul_sum])
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)
theorem ipS_apply (ι : Type) [Fintype ι] (f g : FK ι) : ipS ι f g = ∑ c, starRingEnd ℂ (f c ()) * g c () := rfl
def formsN : MemberForms LL embLL Pl Tau hc (chainN hc K) (atTN hc K T Dst hD du hdu Gam hG)
    (periodN hc K Mt per) where
  lv := fun i _ _ => Fin (R.N i) → ZMod T
  lv_rank := fun _ _ _ => Module.finrank_fin_fun (ZMod T)
  fv := fun i _ _ => LinearMap.proj ⟨0, R.N_pos i⟩
  fv_ne := fun i _ _ h => by
    have := LinearMap.congr_fun h (Pi.single ⟨0, R.N_pos i⟩ 1)
    simp at this
  up := fun _ _ c _ => c
  upT := fun _ _ _ _ => LinearEquiv.refl ℂ _
  lk := fun i _ _ => Fin (R.N i) → ZMod T
  lk_rank := fun _ _ _ => Module.finrank_fin_fun (ZMod T)
  te := fun i _ _ => Pi.single ⟨0, R.N_pos i⟩ 1
  te_ne := fun i _ _ h => by
    have := congrFun h ⟨0, R.N_pos i⟩
    simp at this
  dn := fun _ _ c _ => c
  dnT := fun _ _ _ _ => LinearEquiv.refl ℂ _
  dil := fun _ _ _ c => c
  dilT := fun _ _ a _ => LinearEquiv.smulOfUnit (chiU T a)
  dil_one := fun _ _ _ => rfl
  dil_mul := fun _ _ _ _ _ => rfl
  dil_fv := fun i _ a _ => ⟨LinearEquiv.smulOfUnit a⁻¹, by
    refine LinearMap.ext fun x => ?_
    show x ⟨0, R.N_pos i⟩ = (a : ZMod T) * ((a⁻¹ : (ZMod T)ˣ) • x) ⟨0, R.N_pos i⟩
    rw [Pi.smul_apply, Units.smul_def, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul]⟩
  dil_stab := fun _ _ _ _ => rfl
  rhoT_dil := fun _ _ _ _ => rfl
  tauOf := fun _ => Fintype.equivOfCardEq (by rw [(atTN hc K T Dst hD du hdu Gam hG).card_vT, hTau])
  seenP := fun _ => true
  lam := fun j τ => lamOf (hc τ) j
  lam_eq := fun j hj τ i => lamOf_eq (hc τ) j hj i
  sg := fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  Fi := fun _ => ⊤
  Fi_zero := rfl
  ipV := fun i c => ((Nat.card (K.stab i c) : ℕ) : ℂ) • ip1
  lat := fun i => stdHLat LL (K.cls i)
  lat_good := fun i => stdHLat_good LL (K.cls i)
  emb := fun _ => slK embLL
  emb_basis := fun _ => slK_basis embLL
  emb_norm := fun i x => by
    rw [maj_std, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    show _ = ((((Nat.card (K.stab i c) : ℕ) : ℂ))⁻¹ * (((Nat.card (K.stab i c) : ℕ) : ℂ) *
      (starRingEnd ℂ (embLL (x c)) * embLL (x c)))).re
    rw [inv_mul_cancel_left₀ (card_stab_ne K i c), Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rhoT_lat := fun _ a x hx => by
    rcases chiU_pm T a with h | h
    · exact ⟨x, hx, by
        show slK embLL x = ((chiU T a : ℂˣ) : ℂ) • slK embLL x
        rw [h, one_smul]⟩
    · exact ⟨-x, neg_mem hx, by
        show slK embLL (-x) = ((chiU T a : ℂˣ) : ℂ) • slK embLL x
        rw [h, map_neg, neg_one_smul]⟩
  Bw := fun _ _ _ => ⊤
  Bw_span := fun _ _ _ => by simp
  clsP := K.cls R.m
  stabilizer₂ := K.stab R.m
  stabPGrp := K.stabGrp R.m
  stabPFin := K.stabFin R.m
  til := id
  stabMap := fun c => MonoidHom.id (K.stab R.m c)
  stabMap_inj := fun _ _ _ h => h
  evz_til := fun φ ψ h => by
    have : φ = ψ := funext h
    rw [this]
  ptC := ⊤
  ipP := ipS (K.cls R.m)
  ptLat := stdHLat LL (K.cls R.m)
  ptLat_good := stdHLat_good LL (K.cls R.m)
  ptEmb := slK embLL
  ptEmb_basis := slK_basis embLL
  ptEmb_norm := fun x => by
    rw [maj_std, ipS_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    show _ = (starRingEnd ℂ (embLL (x c)) * embLL (x c)).re
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  beOn := fun _ => 0
  beOn_nonneg := fun _ => le_rfl
  thFree := fun _ _ _ _ => 1
  thFree_nonneg := fun _ _ _ _ => zero_le_one
end Forms
end Formalism.BasicNotions.Examples₂.NZ


