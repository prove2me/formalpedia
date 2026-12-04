-- Prove2me | Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:10:05.09912+00:00
-- url     : https://prove2.me/theorems/b9efe353-34df-5049-a619-f3bb66e15ac2
-- title:
--   Al Tie Pl
-- statement:
--   Definitions and structural lemmas for Al Tie Pl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTiePl.lean

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_a6.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_AFTransport
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
namespace Formalism.L2.SG.Pf.AlTie
open NumberField IsDedekindDomain
open scoped TensorProduct
def mapPl {F L : Type} [Field F] [Field L] (j : F ≃+* L) (v : HeightOneSpectrum (𝓞 F)) :
    HeightOneSpectrum (𝓞 L) :=
  HeightOneSpectrum.comap ((RingOfIntegers.mapRingEquiv j).symm : 𝓞 L →+* 𝓞 F)
    (RingOfIntegers.mapRingEquiv j).symm.surjective v
theorem mem_mapPl {F L : Type} [Field F] [Field L] (j : F ≃+* L) (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    RingOfIntegers.mapRingEquiv j x ∈ (mapPl j v).asIdeal ↔ x ∈ v.asIdeal := by
  show (RingOfIntegers.mapRingEquiv j).symm (RingOfIntegers.mapRingEquiv j x) ∈ v.asIdeal ↔ x ∈ v.asIdeal
  rw [RingEquiv.symm_apply_apply]
section comp
open MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀
open MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
theorem asIdeal_mapPl (j : E ≃+* L) (w : HeightOneSpectrum (𝓞 E)) :
    (mapPl j w).asIdeal = w.asIdeal.map (RingOfIntegers.mapRingEquiv j) := by
  ext y
  obtain ⟨x, rfl⟩ := (RingOfIntegers.mapRingEquiv j).surjective y
  rw [mem_mapPl, Ideal.mem_map_of_equiv]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x', hx', hxx⟩
    rwa [(RingOfIntegers.mapRingEquiv j).injective hxx] at hx'
theorem mem_mapPl_pow (j : E ≃+* L) (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) (x : 𝓞 E) :
    RingOfIntegers.mapRingEquiv j x ∈ (mapPl j w).asIdeal ^ n ↔ x ∈ w.asIdeal ^ n := by
  rw [asIdeal_mapPl, ← Ideal.map_pow, Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨x', hx', hxx⟩
    rwa [(RingOfIntegers.mapRingEquiv j).injective hxx] at hx'
  · intro hx
    exact ⟨x, hx, rfl⟩
theorem eq_of_forall_le_exp {a b : WithZero (Multiplicative ℤ)} (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : a ≤ 1)
    (hb1 : b ≤ 1) (h : ∀ n : ℕ, a ≤ WithZero.exp (-(n : ℤ)) ↔ b ≤ WithZero.exp (-(n : ℤ))) : a = b := by
  have hA := WithZero.exp_log ha
  have hB := WithZero.exp_log hb
  have la : WithZero.log a ≤ 0 := by
    rw [← WithZero.exp_le_exp, hA, WithZero.exp_zero]
    exact ha1
  have lb : WithZero.log b ≤ 0 := by
    rw [← WithZero.exp_le_exp, hB, WithZero.exp_zero]
    exact hb1
  obtain ⟨ka, hka⟩ := Int.exists_eq_neg_ofNat la
  obtain ⟨kb, hkb⟩ := Int.exists_eq_neg_ofNat lb
  have h1 : WithZero.log b ≤ WithZero.log a := by
    have h3 := (h ka).1 (by rw [← hA, WithZero.exp_le_exp, hka])
    rw [← hB, WithZero.exp_le_exp] at h3
    omega
  have h2 : WithZero.log a ≤ WithZero.log b := by
    have h3 := (h kb).2 (by rw [← hB, WithZero.exp_le_exp, hkb])
    rw [← hA, WithZero.exp_le_exp] at h3
    omega
  rw [← hA, ← hB, le_antisymm h2 h1]
theorem intValuation_mapPl (j : E ≃+* L) (w : HeightOneSpectrum (𝓞 E)) (x : 𝓞 E) :
    (mapPl j w).intValuation (RingOfIntegers.mapRingEquiv j x) = w.intValuation x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · apply eq_of_forall_le_exp
    · exact (mapPl j w).intValuation_ne_zero _ ((map_ne_zero_iff _ (RingOfIntegers.mapRingEquiv j).injective).2 hx)
    · exact w.intValuation_ne_zero x hx
    · exact (mapPl j w).intValuation_le_one _
    · exact w.intValuation_le_one x
    · intro n
      rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem,
        mem_mapPl_pow]
theorem valuation_mapPl (j : E ≃+* L) (w : HeightOneSpectrum (𝓞 E)) (x : E) :
    (mapPl j w).valuation L (j x) = w.valuation E x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
  have ha' : j (algebraMap (𝓞 E) E a) = algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv j a) := by
    first
      | rfl
      | simp
  have hb' : j (algebraMap (𝓞 E) E b) = algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv j b) := by
    first
      | rfl
      | simp
  rw [map_div₀, map_div₀, map_div₀, ha', hb', HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, intValuation_mapPl, intValuation_mapPl]
theorem continuous_withVal {R S : Type} [Field R] [Field S] {v : Valuation R (WithZero (Multiplicative ℤ))}
    {v' : Valuation S (WithZero (Multiplicative ℤ))} (hs : Function.Surjective v) (f : WithVal v →+* WithVal v')
    (hf : ∀ x, Valued.v (f x) = Valued.v x) : Continuous f := by
  refine continuous_of_continuousAt_zero f ?_
  intro s hs'
  rw [map_zero] at hs'
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hs'
  obtain ⟨x0, hx0⟩ := hs (embedding (γ : ValueGroup₀ (.ofClass (Valued.v : Valuation (WithVal v') _))))
  have hpos : 0 < embedding (γ : ValueGroup₀ (.ofClass (Valued.v : Valuation (WithVal v') _))) := by
    rw [← map_zero (embedding (f := .ofClass (Valued.v : Valuation (WithVal v') _)))]
    exact embedding_strictMono (Units.zero_lt γ)
  have hx0' : 0 < Valued.v.restrict (WithVal.toVal v x0) := by
    rw [Valuation.restrict_pos_iff, WithVal.valued_toVal, hx0]
    exact hpos
  refine Filter.mem_map.mpr (Valued.mem_nhds_zero.mpr ⟨Units.mk0 _ hx0'.ne', fun x hx => hγ ?_⟩)
  have hx1 : Valued.v.restrict x < Valued.v.restrict (WithVal.toVal v x0) := hx
  rw [Valuation.restrict_lt_iff] at hx1
  have e0 : Valued.v (WithVal.toVal v x0) = v x0 := WithVal.valued_toVal _ _
  rw [e0, hx0] at hx1
  show Valued.v.restrict (f x) < (γ : ValueGroup₀ _)
  rw [Valuation.restrict_lt_iff_lt_embedding, hf]
  exact hx1
theorem continuous_congrVal (j : E ≃+* L) (w : HeightOneSpectrum (𝓞 E)) :
    Continuous (WithVal.congr (w.valuation E) ((mapPl j w).valuation L) j) :=
  continuous_withVal (HeightOneSpectrum.valuation_surjective E w) (WithVal.congr _ _ j).toRingHom fun x => by
    show Valued.v (WithVal.toVal _ (j x.ofVal)) = _
    rw [WithVal.valued_toVal, valuation_mapPl, WithVal.apply_ofVal]
theorem continuous_congrVal_symm (j : E ≃+* L) (w : HeightOneSpectrum (𝓞 E)) :
    Continuous (WithVal.congr (w.valuation E) ((mapPl j w).valuation L) j).symm :=
  continuous_withVal (HeightOneSpectrum.valuation_surjective L (mapPl j w))
    (WithVal.congr (w.valuation E) ((mapPl j w).valuation L) j).symm.toRingHom fun x => by
    show Valued.v (WithVal.toVal _ (j.symm x.ofVal)) = _
    rw [WithVal.valued_toVal, ← WithVal.apply_ofVal, ← valuation_mapPl j w, RingEquiv.apply_symm_apply]
def compEquiv (j : E ≃+* L) (w : HeightOneSpectrum (𝓞 E)) :
    w.adicCompletion E ≃+* (mapPl j w).adicCompletion L :=
  (HeightOneSpectrum.adicCompletion.equiv E w).trans ((UniformSpace.Completion.mapRingEquiv
    (WithVal.congr (w.valuation E) ((mapPl j w).valuation L) j) (continuous_congrVal j w)
    (continuous_congrVal_symm j w)).trans (HeightOneSpectrum.adicCompletion.equiv L (mapPl j w)).symm)
theorem compEquiv_algebraMap (j : E ≃+* L) (w : HeightOneSpectrum (𝓞 E)) (x : E) :
    compEquiv j w (algebraMap E (w.adicCompletion E) x) = algebraMap L ((mapPl j w).adicCompletion L) (j x) := by
  apply HeightOneSpectrum.adicCompletion.ext
  show UniformSpace.Completion.map (WithVal.congr (w.valuation E) ((mapPl j w).valuation L) j)
    ((algebraMap E (w.adicCompletion E) x).toCompletion) = _
  rw [HeightOneSpectrum.algebraMap_adicCompletion_toCompletion,
    HeightOneSpectrum.algebraMap_adicCompletion_toCompletion, UniformSpace.Completion.algebraMap_def,
    UniformSpace.Completion.algebraMap_def,
    UniformSpace.Completion.map_coe (uniformContinuous_addMonoidHom_of_continuous (continuous_congrVal j w))]
  rfl
theorem compEquiv_symm_algebraMap (j : E ≃+* L) (w : HeightOneSpectrum (𝓞 E)) (x : E) :
    (compEquiv j w).symm (algebraMap L ((mapPl j w).adicCompletion L) (j x)) = algebraMap E (w.adicCompletion E) x := by
  rw [RingEquiv.symm_apply_eq, compEquiv_algebraMap]
end comp
section Tens
variable {F E F' E' : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] [CommRing E] [Algebra F E]
  [CommRing E'] [Algebra F' E'] (j : F ≃+* F') (k : E ≃+* E')
  (hjk : ∀ a : F, k (algebraMap F E a) = algebraMap F' E' (j a)) (v : HeightOneSpectrum (𝓞 F))
def tensTo : v.adicCompletion F ⊗[F] E →+* (mapPl j v).adicCompletion F' ⊗[F'] E' :=
  letI : Algebra F ((mapPl j v).adicCompletion F' ⊗[F'] E') :=
    ((algebraMap F' ((mapPl j v).adicCompletion F' ⊗[F'] E')).comp j.toRingHom).toAlgebra
  (Algebra.TensorProduct.productMap
    ({ toRingHom := (Algebra.TensorProduct.includeLeftRingHom :
          (mapPl j v).adicCompletion F' →+* (mapPl j v).adicCompletion F' ⊗[F'] E').comp (compEquiv j v).toRingHom
       commutes' := fun a => by
          show (Algebra.TensorProduct.includeLeftRingHom :
              (mapPl j v).adicCompletion F' →+* (mapPl j v).adicCompletion F' ⊗[F'] E')
            (compEquiv j v (algebraMap F (v.adicCompletion F) a)) =
            algebraMap F' ((mapPl j v).adicCompletion F' ⊗[F'] E') (j a)
          rw [compEquiv_algebraMap, Algebra.TensorProduct.algebraMap_apply]
          rfl } : v.adicCompletion F →ₐ[F] (mapPl j v).adicCompletion F' ⊗[F'] E')
    ({ toRingHom := (Algebra.TensorProduct.includeRight :
          E' →ₐ[F'] (mapPl j v).adicCompletion F' ⊗[F'] E').toRingHom.comp k.toRingHom
       commutes' := fun a => by
          show (Algebra.TensorProduct.includeRight : E' →ₐ[F'] (mapPl j v).adicCompletion F' ⊗[F'] E')
            (k (algebraMap F E a)) = algebraMap F' ((mapPl j v).adicCompletion F' ⊗[F'] E') (j a)
          rw [hjk, AlgHom.commutes] } : E →ₐ[F] (mapPl j v).adicCompletion F' ⊗[F'] E')).toRingHom
def tensFrom : (mapPl j v).adicCompletion F' ⊗[F'] E' →+* v.adicCompletion F ⊗[F] E :=
  letI : Algebra F' (v.adicCompletion F ⊗[F] E) :=
    ((algebraMap F (v.adicCompletion F ⊗[F] E)).comp j.symm.toRingHom).toAlgebra
  (Algebra.TensorProduct.productMap
    ({ toRingHom := (Algebra.TensorProduct.includeLeftRingHom :
          v.adicCompletion F →+* v.adicCompletion F ⊗[F] E).comp (compEquiv j v).symm.toRingHom
       commutes' := fun a => by
          show (Algebra.TensorProduct.includeLeftRingHom : v.adicCompletion F →+* v.adicCompletion F ⊗[F] E)
            ((compEquiv j v).symm (algebraMap F' ((mapPl j v).adicCompletion F') a)) =
            algebraMap F (v.adicCompletion F ⊗[F] E) (j.symm a)
          have ha : a = j (j.symm a) := (j.apply_symm_apply a).symm
          conv_lhs => rw [ha]
          rw [compEquiv_symm_algebraMap, Algebra.TensorProduct.algebraMap_apply]
          rfl } : (mapPl j v).adicCompletion F' →ₐ[F'] v.adicCompletion F ⊗[F] E)
    ({ toRingHom := (Algebra.TensorProduct.includeRight :
          E →ₐ[F] v.adicCompletion F ⊗[F] E).toRingHom.comp k.symm.toRingHom
       commutes' := fun a => by
          show (Algebra.TensorProduct.includeRight : E →ₐ[F] v.adicCompletion F ⊗[F] E)
            (k.symm (algebraMap F' E' a)) = algebraMap F (v.adicCompletion F ⊗[F] E) (j.symm a)
          have hk : k.symm (algebraMap F' E' a) = algebraMap F E (j.symm a) := by
            apply k.injective
            rw [RingEquiv.apply_symm_apply, hjk, RingEquiv.apply_symm_apply]
          rw [hk, AlgHom.commutes] } : E' →ₐ[F'] v.adicCompletion F ⊗[F] E)).toRingHom
end Tens
def IdemNT (R : Type) [Ring R] : Prop := ∃ x : R, x * x = x ∧ x ≠ 0 ∧ x ≠ 1
end Formalism.L2.SG.Pf.AlTie
namespace Formalism.L2.SG.Pf.AlTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D)
def plEquiv : HeightOneSpectrum (𝓞 X.B.I.F) ≃ PlF D where
  toFun := mapPl (Formalism.L2.GlobalTheoryTheory.AFTransport.iotaF X)
  invFun w := HeightOneSpectrum.comap
    (RingOfIntegers.mapRingEquiv (Formalism.L2.GlobalTheoryTheory.AFTransport.iotaF X) : 𝓞 X.B.I.F →+* 𝓞 D.host.F)
    (RingOfIntegers.mapRingEquiv (Formalism.L2.GlobalTheoryTheory.AFTransport.iotaF X)).surjective w
  left_inv v := by
    apply HeightOneSpectrum.ext
    ext x
    show (RingOfIntegers.mapRingEquiv (Formalism.L2.GlobalTheoryTheory.AFTransport.iotaF X)).symm
      (RingOfIntegers.mapRingEquiv (Formalism.L2.GlobalTheoryTheory.AFTransport.iotaF X) x) ∈ v.asIdeal ↔ x ∈ v.asIdeal
    rw [RingEquiv.symm_apply_apply]
  right_inv w := by
    apply HeightOneSpectrum.ext
    ext x
    show RingOfIntegers.mapRingEquiv (Formalism.L2.GlobalTheoryTheory.AFTransport.iotaF X)
      ((RingOfIntegers.mapRingEquiv (Formalism.L2.GlobalTheoryTheory.AFTransport.iotaF X)).symm x) ∈ w.asIdeal ↔ x ∈ w.asIdeal
    rw [RingEquiv.apply_symm_apply]
def EtaTie : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 X.B.I.F),
    ((Formalism.L2.SG.LocVol.etaV (E := X.B.I.E) v : ℤ) : ℝ) = Formalism.L2.SG.DataInst.eta₃ (plEquiv X v)
end Formalism.L2.SG.Pf.AlTie


