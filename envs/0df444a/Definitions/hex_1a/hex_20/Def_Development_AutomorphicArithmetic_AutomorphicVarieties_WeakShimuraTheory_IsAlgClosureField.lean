-- Prove2me | Definitions.hex_1a.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_IsAlgClosureField
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_IsAlgClosureField
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T11:08:06.981623+00:00
-- url     : https://prove2.me/theorems/1a20ae2c-b6bb-5d8f-807c-a44efa6f4f19
-- title:
--   Is Alg Closure Field
-- statement:
--   Definitions and structural lemmas for Is Alg Closure Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/IsAlgClosureField.lean

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_eb.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ArithmeticPointClassicality
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_2f.hex_47.Thm_Formalism_BehrendSets_E4_residue
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d4.hex_bd.Thm_Formalism_HermitianLatticeCounting_Final_S8_residue
import Theorems.hex_15.hex_b5.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_conj
import Theorems.hex_68.hex_45.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_conj
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_95.hex_32.Thm_Formalism_L2_Pj_Par_F_le
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_5d.hex_3c.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_b0
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_36.hex_49.Thm_Formalism_MainNotions_Pk_Closed_large
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_57.hex_a1.Thm_GlobalTheory_ChooseForms_single
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_27.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CMTypeEmbeddings_IsCuspParam_unr
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_NewPrime_IsChar_single
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_e7.hex_47.Thm_GlobalTheory_ToricDistribution_Corr_unr
import Theorems.hex_69.hex_85.Thm_GlobalTheory_TrueGeo_ExtConj_conj
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5f.hex_88.Thm_GlobalTheory_ZM_CycBase_cyc
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp
namespace UpperTheory.V.Ws
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {D : Raw Ω c}
instance isAlgClosure_field (F : IntermediateField ℚ Ω) : IsAlgClosure F Ω where
  isAlgClosed := IsAlgClosure.isAlgClosed ℚ
  isAlgebraic := haveI : Algebra.IsAlgebraic ℚ Ω := IsAlgClosure.isAlgebraic; Algebra.IsAlgebraic.tower_top (K := ℚ) F
structure Link (T : Tower D) (c' : Coef l) (h : c.O ≤ c'.O) where
  s : W.HidaSetting l T.L Ω
  V : s.Lev
  hV : V.S' = s.S
  noMu : ¬ ∃ ζ : T.L, IsPrimitiveRoot ζ l
  large : W.Large T.L c'
  e : W.Vl l T.L ≃ T.ι
  hA : ∀ v : W.Vl l T.L, s.A v = T.pl (e v)
  κ : G T.L Ω →* c'.Oˣ
  β : G T.L Ω →* c'.Oˣ
  t : G T.L Ω →* Multiplicative ℤ_[l]
  κ_cont : AdicCont (maximalIdeal c'.O) fun g => (κ g : c'.O)
  β_cont : AdicCont (maximalIdeal c'.O) fun g => (β g : c'.O)
  t_cont : Continuous t
  β_t : t.ker ≤ β.ker
  β_red : ∀ g, residue c'.O (β g) = 1
  conj : ∀ g g' : G T.L Ω, W.resP T.L Ω g' = s.c * W.resP T.L Ω g * s.c⁻¹ →
    (κ g * κ g' : c'.O) * inc h (D.th (resQ T.L g)) * chiO T.L Ω l c'.O g ^ 3 = 1 ∧ β g * β g' = 1 ∧ t g * t g' = 1
  t_unr : ∀ A : ValuationSubring Ω, ¬ A.valuation (l : Ω) < 1 → Ine (F := T.L) A ≤ t.ker
  unr : ∀ (A : ValuationSubring Ω) (v : W.Plc (W.Lp T.L)), IsPlaceOver A v → v ∉ s.S → ∀ g ∈ Ine (F := T.L) A,
    κ g = 1 ∧ D.rbar (resQ T.L g) = 1
  tame : ∃ m : ℕ, l.Coprime m ∧ ∀ A : ValuationSubring Ω, ¬ A.valuation (l : Ω) < 1 → ∀ g ∈ Ine (F := T.L) A, κ g ^ m = 1
  mu : ∀ (v : W.Vl l T.L) (g : Dec (F := T.L) (s.A v)), g ∈ V.frame.mu v → κ g = 1 ∧ t g = 1
  cyc : ∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → ∃ (a b : ℤ) (k : ℕ), 0 < k ∧ Odd b ∧ ∀ g ∈ Ine (F := T.L) A,
    (κ g * chiO T.L Ω l c'.O g ^ (-a)) ^ k = 1 ∧ (β g ^ 2 * chiO T.L Ω l c'.O g ^ (-b)) ^ k = 1
  r : W.Resid V.frame c'.O 4
  chib : ∀ i (g : G T.L Ω), (r.chib i (V.pr g) : ResidueField c'.O) = residue c'.O (κ g * inc h (chi D T.pr i (resQ T.L g)))
  psib : ∀ (v : W.Vl l T.L) i (g : Dec (F := T.L) (s.A v)), r.psib v i g = r.chib i (V.pr g)
  th : ∀ v i, r.th v i = 1
  v0 : r.V0ok
namespace Link
variable {T : Tower D} {c' : Coef l} {h : c.O ≤ c'.O} (K : Link T c' h) (X : Space (T.fr ∅) (inc h))
def IsPhi (n : ℕ) (B : W.UniversalOrdinaryDeterminantRing K.r) (φ : B.B →ₐ[c'.O] X.B) : Prop :=
  (∀ g : G T.L Ω, (B.u.D.chi (MonoidAlgebra.single (K.V.pr g) 1)).map (φ : B.B →+* X.B) =
    (X.cp (resLe T.F_le g)).scaleRoots (algebraMap c'.O X.B (K.κ g * K.β g ^ n))) ∧
  ∀ (v : W.Vl l T.L) (i : Fin 4) (g : Dec (F := T.L) (K.s.A v)),
    φ (B.u.ψ v i g) = algebraMap c'.O X.B (K.κ g * K.β g ^ n) * X.ψ (K.e v) i (resLe T.F_le g)
end Link
structure UIn : Prop where
  coh : CohomologyHyp
  pr : Af.HypothesesH
  modU : W.ModU
  lev : W.LevEx
  lam : W.LamEx
  b0 : W.ProModularRingExists
end UpperTheory.V.Ws
end


