-- Prove2me | Definitions.hex_eb.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OverOnePrimeOfCardLeOne
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OverOnePrimeOfCardLeOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T08:09:45.046058+00:00
-- url     : https://prove2.me/theorems/ebd888cd-d9af-51cb-9d33-d1fff6ce31ff
-- title:
--   Over One Prime Of Card Le One
-- statement:
--   Definitions and structural lemmas for Over One Prime Of Card Le One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/OverOnePrimeOfCardLeOne.lean

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_40.hex_8c.Thm_Formalism_L2_Col_Fields_AbelianUnramifiedExtensionConditions_eight_le_f
import Theorems.hex_18.hex_0e.Thm_Formalism_L2_Col_Fields_AbelianUnramifiedExtensionConditions_f_even
import Theorems.hex_c5.hex_7b.Thm_Formalism_L2_Col_Fields_AbelianUnramifiedExtensionConditions_four_dvd_f
import Theorems.hex_4b.hex_1f.Thm_Formalism_L2_Col_Fields_AbelianUnramifiedExtensionConditions_two_le_f
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_15.hex_4c.Thm_Formalism_L2_Col_Fields_Ok_f_pos
import Theorems.hex_2c.hex_21.Thm_Formalism_L2_Col_Primes_PiGCong_g_cong
import Theorems.hex_ab.hex_78.Thm_Formalism_L2_Col_Primes_natCast_dvd_intCast
import Theorems.hex_32.hex_ec.Thm_Formalism_L2_Col_Sizes_T_big
import Theorems.hex_4d.hex_92.Thm_Formalism_L2_Col_Sizes_T_spread
import Theorems.hex_f8.hex_53.Thm_Formalism_L2_Col_Sizes_T_spread_true
import Theorems.hex_2b.hex_58.Thm_Formalism_L2_Col_Sizes_a_pos
import Theorems.hex_c8.hex_aa.Thm_Formalism_L2_Col_Sizes_spread_le_N
import Theorems.hex_8c.hex_54.Thm_Formalism_L2_Col_Sizes_two_spread_lt
import Theorems.hex_d8.hex_34.Thm_Formalism_L2_Col_spread_shiftW
import Theorems.hex_62.hex_ef.Thm_Formalism_L2_Col_two_le_N
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply


set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
namespace GlobalTheory.Formalism.L2.Col
open _root_.Formalism.BasicNotions _root_.Formalism.L2.Host _root_.Formalism.L2.DIV _root_.Formalism.FrobeniusOrbits
export _root_.Formalism.L2.Col (
  Chars Chars.FromHecke Chars.Ok Chars.Tied Dat Dat.Ok FQ_le_EQ Fields Fields.Core Fields.IsCond Fields.Kq Fields.Ok
  Fields.Ok.core Fields.Ok.f_pos Fields.AbelianUnramifiedExtensionConditions Fields.AbelianUnramifiedExtensionConditions.eight_le_f Fields.AbelianUnramifiedExtensionConditions.f_even Fields.AbelianUnramifiedExtensionConditions.four_dvd_f
  Fields.AbelianUnramifiedExtensionConditions.two_le_f Fields.conjO Fields.embBar Fields.embC Fields.f Fields.sig IsEtaT IsMu0 Primes Primes.Ok
  Primes.PiGCong Primes.PiGCong.g_cong Primes.natCast_dvd_intCast Primes.vG Primes.vGs Primes.vT Primes.vTbar QDat
  QDat.HasBase QDat.Off QDat.Ok QDat.TiedTo QDat.empty RowPar RowPar.aMinusRev RowPar.aPlus RowPar.bAt RowPar.dV
  RowPar.eAt RowPar.lamV RowPar.lamVQ RowPar.of RowPar.pOf RowPar.qOf RowPar.sg RowPar.sgHC RowPar.sgQ RowPar.sgTrue
  RowPar.vb Sizes Sizes.T_big Sizes.T_spread Sizes.T_spread_true Sizes.a_pos Sizes.spread_le_N Sizes.two_spread_lt Wts
  Wts.Ok Wts.aTop Wts.bTop Wts.deg Wts.degTrue Wts.lamN Wts.lamTrue Wts.lamV Wts.nuW Wts.sgTrue Wts.sgW divs embQ fin_EQ
  fin_F1Q fin_FQ fin_adjoin fin_sqQ finite_pow_eq fintypePsi hostFields hostTops map_le_of_normal normal_EQ normal_F1Q
  normal_adjoin normal_of_map_le normal_sqQ normal_sup' ofQ shiftW spread_shiftW two_le_N)
def quadFields (K : Type) [Field K] [NumberField K] [IsCMField K] : Fields where
  F := ℚ
  E := K
  K := K
  starE := IsCMField.starRing K
  starK := IsCMField.starRing K
  Tau := Unit
  emb := fun _ => RingHom.id K
instance isCyclotomicExtension_gauss : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
  CyclotomicField.isCyclotomicExtension 4 ℚ
def Wts.const {X : Fields} (Word : Type) {R : Ranks} (P : X.Tau → HCParam R) (tops : Finset X.Tau) : Wts X Word R :=
  ⟨fun τ => RowPar.of (P τ), fun _ τ => P τ, tops⟩
def QDat.OverOnePrime {X : Fields} (Z : QDat X) (p : ℕ) : Prop :=
  ∀ P ∈ Z.Q, ∀ P' ∈ Z.Q, ((p : ℕ) : 𝓞 X.E) ∈ P.asIdeal → ((p : ℕ) : 𝓞 X.E) ∈ P'.asIdeal →
    P.asIdeal.comap (RingOfIntegers.mapRingHom X.Kq.subtype) = P'.asIdeal.comap (RingOfIntegers.mapRingHom X.Kq.subtype)
example : GlobalTheory.Formalism.L2.Col.Dat = _root_.Formalism.L2.Col.Dat := rfl
example {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R) (u : Word) (j : ℕ) (τ : X.Tau) (i : Fin (R.N j)) :
    (W.lamTrue u j τ).w i + (j : ℤ) * (((R.t + 1) / 2 : ℕ) : ℤ) = (W.lamN u j τ).w i := by
  simp [Wts.lamTrue, shiftW]
example : (ofQ ![(3 : ℚ), 1]).w 0 = 3 := by
  have h : Antitone ![(3 : ℚ), 1] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  simp [ofQ, h]
example : divs (1 : ℤ) = ∅ := by
  ext P
  have h : {P : HeightOneSpectrum ℤ | (1 : ℤ) ∈ P.asIdeal} = ∅ :=
    Set.eq_empty_of_forall_notMem fun P hP => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 hP)
  simp [divs, h]
end GlobalTheory.Formalism.L2.Col


