-- Prove2me | Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T18:52:02.396772+00:00
-- url     : https://prove2.me/theorems/68b860be-8f2d-5d36-9775-81c8ecea2237
-- title:
--   Inv Smul Mem Of Red L
-- statement:
--   Definitions and structural lemmas for Inv Smul Mem Of Red L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/InvSmulMemOfRedL.lean

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValOUnramifiedDegreeOne
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnimodularLatticeLocalMatch
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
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
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cc.hex_7f.Thm_GlobalTheory_LatticeLocBasis_exists_matrix_up_to_notMem
import Theorems.hex_a8.hex_3c.Thm_GlobalTheory_LvT_Inh_mem_valO
import Theorems.hex_ed.hex_4d.Thm_GlobalTheory_LvT_LocUnr_valuation_eq_exp_neg_one
import Theorems.hex_43.hex_4d.Thm_GlobalTheory_Mem_Col2_LevLaws_exists_mul_mem_span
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
namespace GlobalTheory.LvT.Pts
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix GlobalTheory.Mem.Col2 GlobalTheory.LvT.Inh
open Formalism.HermitianLatticesTheory (localization₂ gmap IsUnimodular dual)
section Loc
variable {E : Type} [Field E] [NumberField E]
theorem intAt_iff (P : HeightOneSpectrum (𝓞 E)) (a : E) : IntAt P a ↔ a ∈ valO P := by
  constructor
  · rintro ⟨r, s, hs, h⟩
    have h1 : P.valuation E (algebraMap (𝓞 E) E s) = 1 := by
      refine le_antisymm (P.valuation_le_one s) (not_lt.1 fun hl => hs ((P.valuation_lt_one_iff_mem s).1 hl))
    have h2 := congrArg (P.valuation E) h
    rw [map_mul, h1, one_mul] at h2
    rw [mem_valO, h2]
    exact P.valuation_le_one r
  · intro ha
    obtain ⟨n, d, h⟩ := P.exists_primeCompl_mul_eq_of_integer a ha
    exact ⟨n, d, d.2, by rw [mul_comm]; exact h⟩
def resP (P : HeightOneSpectrum (𝓞 E)) : valO P →+* Res P where
  toFun a := redP P a
  map_one' := by
    have := reduction_coe P 1
    rw [map_one, map_one] at this
    exact this
  map_mul' a b := reduction_mul ((intAt_iff P _).2 a.2) ((intAt_iff P _).2 b.2)
  map_zero' := by
    have := reduction_coe P 0
    rw [map_zero, map_zero] at this
    exact this
  map_add' a b := reduction_add ((intAt_iff P _).2 a.2) ((intAt_iff P _).2 b.2)
def toO (P : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) : valO P := ⟨algebraMap (𝓞 E) E r, (intAt_iff P _).1 (IntAt.coe P r)⟩
theorem resP_toO (P : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) : resP P (toO P r) = Ideal.Quotient.mk P.asIdeal r := reduction_coe P r
structure Unif (T : ℕ) (P : HeightOneSpectrum (𝓞 E)) : Prop where
  mem : (T : 𝓞 E) ∈ P.asIdeal
  nsq : (T : 𝓞 E) ∉ P.asIdeal ^ 2
theorem Unif.ne_zero {T : ℕ} {P : HeightOneSpectrum (𝓞 E)} (h : Unif T P) : (T : E) ≠ 0 := by
  intro h0
  have : T = 0 := by exact_mod_cast h0
  subst this
  exact h.nsq (by simp)
theorem Unif.sep {T : ℕ} {P : HeightOneSpectrum (𝓞 E)} (h : Unif T P) (x : E) (hx : x ≠ 0) :
    ∃ (n : ℤ) (y : E), y ∈ valO P ∧ y⁻¹ ∈ valO P ∧ x = (T : E) ^ n * y := by
  have hv : P.valuation E (T : E) = WithZero.exp (-1 : ℤ) := by
    have := LocUnr.valuation_eq_exp_neg_one P T h.mem h.nsq
    rwa [map_natCast] at this
  have hx' : P.valuation E x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hy : P.valuation E ((T : E) ^ (WithZero.log (P.valuation E x)) * x) = 1 := by
    rw [map_mul, map_zpow₀, hv, ← WithZero.exp_zsmul]
    conv_lhs => rw [← WithZero.exp_log hx']
    rw [WithZero.log_exp, ← WithZero.exp_add]
    simp
  refine ⟨-WithZero.log (P.valuation E x), (T : E) ^ (WithZero.log (P.valuation E x)) * x, hy.le, ?_, ?_⟩
  · rw [mem_valO, map_inv₀, hy, inv_one]
  · rw [← mul_assoc, ← zpow_add₀ h.ne_zero, neg_add_cancel, zpow_zero, one_mul]
theorem Unif.res_ker {T : ℕ} {P : HeightOneSpectrum (𝓞 E)} (h : Unif T P) (x : valO P) :
    resP P x = 0 ↔ ∃ y : valO P, (x : E) = (T : E) * y := by
  constructor
  · intro h0
    obtain ⟨r, s, hs, e⟩ := (intAt_iff P _).2 x.2
    have h1 := reduction_spec P hs e
    rw [show redP P x = 0 from h0, mul_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at h1
    obtain ⟨s0, hs0, hh⟩ := LevLaws.exists_mul_mem_span P h.mem h.nsq
    obtain ⟨t, ht⟩ := hh r h1
    refine ⟨⟨x / T, (intAt_iff P _).1 ⟨t, s0 * s, fun hm => (P.isPrime.mem_or_mem hm).elim hs0 hs, ?_⟩⟩,
      (mul_div_cancel₀ _ h.ne_zero).symm⟩
    have h2 := congrArg (algebraMap (𝓞 E) E) ht
    rw [map_mul, map_mul, map_natCast, ← e] at h2
    rw [map_mul, ← mul_div_assoc, mul_assoc, h2, mul_div_cancel_left₀ _ h.ne_zero]
  · rintro ⟨y, hy⟩
    have : x = toO P T * y := Subtype.ext (by rw [hy]; simp [toO])
    rw [this, map_mul, resP_toO, Ideal.Quotient.eq_zero_iff_mem.2 h.mem, zero_mul]
@[reducible] def locF {T : ℕ} {P : HeightOneSpectrum (𝓞 E)} (h : Unif T P) : LocF T (Res P) where
  K := E
  O := valO P
  frac x := (P.valuation E).valuationSubring.mem_or_inv_mem x
  q_ne := h.ne_zero
  sep := h.sep
  res := resP P
  res_surj c := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨toO P r, resP_toO P r⟩
  res_ker := h.res_ker
variable {n : ℕ}
theorem memLoc (P : HeightOneSpectrum (𝓞 E)) (L : Submodule (𝓞 E) (Fin n → E)) (x : Fin n → E) :
    x ∈ localization₂ P.asIdeal L ↔ ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ s • x ∈ L :=
  ⟨fun ⟨s, hs, hx⟩ => ⟨s, hs, hx⟩, fun ⟨s, hs, hx⟩ => ⟨s, hs, hx⟩⟩
theorem mul_notMem {P : HeightOneSpectrum (𝓞 E)} {s t : 𝓞 E} (hs : s ∉ P.asIdeal) (ht : t ∉ P.asIdeal) :
    s * t ∉ P.asIdeal := fun hm => (P.isPrime.mem_or_mem hm).elim hs ht
theorem smul_eq_of {P : HeightOneSpectrum (𝓞 E)} (a : valO P) {r s : 𝓞 E}
    (h : algebraMap (𝓞 E) E s * a = algebraMap (𝓞 E) E r) (x : Fin n → E) : s • a • x = r • x := by
  rw [← algebraMap_smul E s, ← algebraMap_smul E r, ← h, mul_smul]
  rfl
def locO (P : HeightOneSpectrum (𝓞 E)) (M : Submodule (𝓞 E) (Fin n → E)) : Submodule (valO P) (Fin n → E) where
  carrier := localization₂ P.asIdeal M
  add_mem' := (localization₂ P.asIdeal M).add_mem
  zero_mem' := (localization₂ P.asIdeal M).zero_mem
  smul_mem' a x hx := by
    obtain ⟨r, s, hs, h⟩ := (intAt_iff P _).2 a.2
    obtain ⟨t, ht, hx⟩ := (memLoc P M x).1 hx
    refine (memLoc P M _).2 ⟨t * s, mul_notMem ht hs, ?_⟩
    rw [mul_smul, smul_eq_of a h, smul_comm]
    exact M.smul_mem r hx
theorem mem_std {T : ℕ} {P : HeightOneSpectrum (𝓞 E)} (h : Unif T P) (x : Fin n → E) :
    x ∈ (locF h).std n ↔ ∀ i, IntAt P (x i) :=
  (LevModel.mem_std (Lc := locF h) x).trans (forall_congr' fun i => (intAt_iff P (x i)).symm)
theorem exists_frame {T : ℕ} {P : HeightOneSpectrum (𝓞 E)} (h : Unif T P) {M : Submodule (𝓞 E) (Fin n → E)}
    (hM : Submodule.IsLattice E M) : ∃ g, (locF h).IsFrame n g (locO P M) := by
  obtain ⟨g, hg, t, ht, h1, h2⟩ :=
    GlobalTheory.LatticeLocBasis.exists_matrix_up_to_notMem E (Fin n) M P hM.fg hM.span_eq_top
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero g hg.ne_zero, fun x => ?_⟩
  rw [mem_std]
  show g *ᵥ x ∈ localization₂ P.asIdeal M ↔ _
  constructor
  · intro hx i
    obtain ⟨s, hs, hx⟩ := (memLoc P M _).1 hx
    obtain ⟨r, hr⟩ := h1 _ hx i
    refine ⟨r, t * s, mul_notMem ht hs, ?_⟩
    rw [hr, ← algebraMap_smul E s, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg, Matrix.one_mulVec,
      map_mul, mul_assoc]
    rfl
  · intro hx
    have e : g *ᵥ x = ∑ j, x j • fun i => g i j := by
      funext i
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [e]
    refine (locO P M).sum_mem fun j _ => ?_
    exact (locO P M).smul_mem ⟨x j, (intAt_iff P _).1 (hx j)⟩
      ((memLoc P M _).2 ⟨t, ht, by rw [← algebraMap_smul E t]; exact h2 j⟩)
theorem f_osmul {P : HeightOneSpectrum (𝓞 E)} {M : Submodule (𝓞 E) (Fin n → E)} {f : (Fin n → E) → Res P}
    (hs : ∀ (a : 𝓞 E), ∀ x ∈ localization₂ P.asIdeal M, f (a • x) = Ideal.Quotient.mk P.asIdeal a * f x)
    (a : valO P) {x : Fin n → E} (hx : x ∈ localization₂ P.asIdeal M) : f (a • x) = resP P a * f x := by
  obtain ⟨r, s, hs', h⟩ := (intAt_iff P _).2 a.2
  apply mul_left_cancel₀ (mk_ne_zero hs')
  rw [← hs s _ ((locO P M).smul_mem a hx), smul_eq_of a h, hs r x hx, ← mul_assoc]
  congr 1
  exact (reduction_spec P hs' h).symm
open Classical in

def redL (M : Submodule (𝓞 E) (Fin n → E)) (P : HeightOneSpectrum (𝓞 E)) (x : Fin n → E) : TDat.Red M P :=
  if h : ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ s • x ∈ M then
    (Ideal.Quotient.mk P.asIdeal h.choose : Res P)⁻¹ • Submodule.Quotient.mk (⟨_, h.choose_spec.2⟩ : M) else 0
variable {M : Submodule (𝓞 E) (Fin n → E)} {P : HeightOneSpectrum (𝓞 E)}
end Loc
section PP
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
end PP
section Deco
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {T : ℕ}
structure TAt (T : ℕ) (ST : Finset (HeightOneSpectrum (𝓞 E))) : Prop where
  unif : ∀ P : ST, Unif T P.1
  st : ∀ P Q : ST, Q.1 ≠ conjPrime₂ P.1
variable (ST) in

def OffT (w : HeightOneSpectrum (𝓞 E)) : Prop := ∀ P : ST, w ≠ P.1 ∧ w ≠ conjPrime₂ P.1
variable (ST) in

def AgreeOff (N N' : Submodule (𝓞 E) (Sp E n)) : Prop := ∀ w, OffT ST w → localization₂ w.asIdeal N = localization₂ w.asIdeal N'
def pair {P : ST} (h : Unif T P.1) (d : Deco E n ST SG) (hd : d.Ok) : LocF.PP (locF h) n :=
  ⟨⟨locO P.1 d.N, d.f P⟩, exists_frame h hd.lat, hd.f_add P, fun a _ hx => f_osmul (hd.f_smul P) a hx, hd.f_off P,
    (hd.f_ne P).imp fun _ hx => hx.2⟩
end Deco
end GlobalTheory.LvT.Pts


