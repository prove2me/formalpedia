-- Prove2me | Definitions.hex_13.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccSubOneDvd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccSubOneDvd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:07:25.603677+00:00
-- url     : https://prove2.me/theorems/138d07ca-fc89-59ca-b036-e0cf95ca3a30
-- title:
--   Zeta Succ Sub One Dvd
-- statement:
--   Definitions and structural lemmas for Zeta Succ Sub One Dvd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaSuccSubOneDvd.lean

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2e.hex_b5.Thm_GlobalTheory_PerfdLat_ConstTate_Stable_add
import Theorems.hex_88.hex_0c.Thm_GlobalTheory_PerfdLat_CycElem_exists_zeta_sub_one
import Theorems.hex_3a.hex_e9.Thm_GlobalTheory_PerfdLat_CycElem_theta_phiInv_pow
import Theorems.hex_a4.hex_0a.Thm_GlobalTheory_PerfdLat_isSMulRegular_zeta_sub_one
import Theorems.hex_27.hex_21.Thm_GlobalTheory_PerfdLat_zeta_one_sub_one_dvd
import Theorems.hex_a6.hex_7b.Thm_GlobalTheory_PerfdLat_zeta_sub_one_dvd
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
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
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
namespace GlobalTheory.PerfdLat.FrobQuot
variable {p : ℕ} [Fact p.Prime] (S : CycPerfd p)
theorem theta_frobenius (a : Ainf p S.R) :
    ∃ t : S.R, fontaineTheta S.R p (frobenius a) = fontaineTheta S.R p a ^ p + p * t := by
  have h := CycElem.theta_phiInv_pow S (frobenius a)
  rw [Dieudonne.phiInv_frobenius, ← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨t, ht⟩ := h
  exact ⟨-t, by linear_combination ht⟩
theorem zeta_sub_one_dvd_p (n : ℕ) : zeta S.ε (n + 1) - 1 ∣ (p : S.R) :=
  (zeta_sub_one_dvd S n).trans (zeta_one_sub_one_dvd S)
theorem mem_base_iff {h : ℕ} (x : Fin h → S.R) : x ∈ base S h ↔ ∀ j, ∃ v, x j = (zeta S.ε 1 - 1) * v := by
  rw [mem_base]
  constructor
  · rintro ⟨y, rfl⟩ j
    exact ⟨y j, rfl⟩
  · intro h
    choose v hv using h
    exact ⟨v, funext fun j => (hv j).symm⟩
theorem step_base (r : ℕ) (a : Ainf p S.R) (x y w : S.R)
    (hx : (zeta S.ε 1 - 1) * fontaineTheta S.R p a = (zeta S.ε (r + 2) - 1) * x)
    (hy : (zeta S.ε 1 - 1) * fontaineTheta S.R p (frobenius a) = (zeta S.ε (r + 1) - 1) * y)
    (hw : x = (zeta S.ε 1 - 1) * w) : ∃ v, y = (zeta S.ε 1 - 1) * v := by
  have hπ : IsSMulRegular S.R (zeta S.ε 1 - 1) := isSMulRegular_zeta_sub_one S 0
  have h1 : fontaineTheta S.R p a = (zeta S.ε (r + 2) - 1) * w := hπ (by
    simp only [smul_eq_mul]
    rw [hx, hw]
    ring)
  obtain ⟨t, ht⟩ := theta_frobenius S a
  obtain ⟨s, hs⟩ := CycElem.exists_zeta_sub_one S (r + 1)
  obtain ⟨q, hq⟩ := zeta_sub_one_dvd_p S r
  set m := (zeta S.ε (r + 1 + 1) - 1) * ((zeta S.ε (r + 1 + 1) - 1) * s + 1)
  have h2 : fontaineTheta S.R p (frobenius a) = (zeta S.ε (r + 1) - 1) * (w ^ p + q * (t - m * w ^ p)) := by
    rw [ht, h1, mul_pow]
    have hs' : zeta S.ε (r + 1) - 1 = (zeta S.ε (r + 2) - 1) ^ p + p * m := by rw [hs]; ring
    linear_combination (t - m * w ^ p) * hq - w ^ p * hs'
  refine ⟨w ^ p + q * (t - m * w ^ p), isSMulRegular_zeta_sub_one S r ?_⟩
  simp only [smul_eq_mul]
  rw [← hy, h2]
  ring
end GlobalTheory.PerfdLat.FrobQuot
namespace GlobalTheory.PerfdLat.FrobQuot
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
def Rel (r : ℕ) {n : ℕ} (k : Fin n → Ainf p S.R) (x y : Fin n → S.R) : Prop :=
  (zeta S.ε 1 - 1) • piMap (fontaineTheta S.R p) _ k = (zeta S.ε (r + 2) - 1) • x ∧
    (zeta S.ε 1 - 1) • piMap (fontaineTheta S.R p) _ (piMap frobenius _ k) = (zeta S.ε (r + 1) - 1) • y
variable {D c}
theorem Rel.sub {r n : ℕ} {k k' : Fin n → Ainf p S.R} {x x' y y' : Fin n → S.R} (h : Rel r k x y)
    (h' : Rel r k' x' y') : Rel r (k - k') (x - x') (y - y') :=
  ⟨by rw [map_sub, smul_sub, smul_sub, h.1, h'.1], by rw [map_sub, map_sub, smul_sub, smul_sub, h.2, h'.2]⟩
theorem Rel.add {r n : ℕ} {k k' : Fin n → Ainf p S.R} {x x' y y' : Fin n → S.R} (h : Rel r k x y)
    (h' : Rel r k' x' y') : Rel r (k + k') (x + x') (y + y') :=
  ⟨by rw [map_add, smul_add, smul_add, h.1, h'.1], by rw [map_add, map_add, smul_add, smul_add, h.2, h'.2]⟩
theorem Rel.zero (r n : ℕ) : Rel (S := S) r (0 : Fin n → Ainf p S.R) 0 0 :=
  ⟨by simp, by simp⟩
theorem Rel.base {r n : ℕ} {k : Fin n → Ainf p S.R} {x y : Fin n → S.R} (h : Rel r k x y) :
    x ∈ GlobalTheory.PerfdLat.base S n → y ∈ GlobalTheory.PerfdLat.base S n := by
  rw [mem_base_iff, mem_base_iff]
  intro hx j
  obtain ⟨w, hw⟩ := hx j
  exact step_base S r (k j) (x j) (y j) w (congrFun h.1 j) (congrFun h.2 j) hw
variable (D c)
theorem exists_rel (r : ℕ) (x : H D c (r + 1)) : ∃ y : H D c r, ∃ k, Rel r k (x : Fin G.height → S.R) y := by
  obtain ⟨k, hk, hx⟩ := (mem_H D c (r + 1) x).1 x.2
  obtain ⟨d, hd⟩ := zeta_sub_one_dvd S r
  have hy : d • piMap (fontaineTheta S.R p) _ (piMap frobenius _ k) ∈ H D c r :=
    (mem_H D c r _).2 ⟨_, (mem_K_succ D c (r + 1) k).1 hk, by rw [smul_smul, ← hd]⟩
  exact ⟨⟨_, hy⟩, k, hx, by rw [smul_smul, ← hd]⟩
theorem p_smul_mem_base (r : ℕ) (y : Fin G.height → S.R) (hy : y ∈ H D c r) : (p : S.R) • y ∈ GlobalTheory.PerfdLat.base S G.height := by
  obtain ⟨k, -, hk⟩ := (mem_H D c r y).1 hy
  obtain ⟨q, hq⟩ := zeta_sub_one_dvd_p S r
  refine (mem_base S _).2 ⟨q • piMap (fontaineTheta S.R p) _ k, ?_⟩
  rw [smul_comm, hk, hq, mul_comm, mul_smul]
abbrev cls (r : ℕ) (y : H D c r) : QQ D c r := Submodule.Quotient.mk y
theorem cls_eq_iff (r : ℕ) (y y' : H D c r) :
    cls D c r y = cls D c r y' ↔ (y : Fin G.height → S.R) - y' ∈ GlobalTheory.PerfdLat.base S G.height := by
  rw [cls, cls, Submodule.Quotient.eq]
  rfl
theorem p_smul_QQ (r : ℕ) (q : QQ D c r) : (p : S.R) • q = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact p_smul_mem_base D c r _ y.2
variable {D c}
theorem cls_eq_of_rel {r : ℕ} {x x' : H D c (r + 1)} {y y' : H D c r} {k k' : Fin G.height → Ainf p S.R}
    (h : Rel r k (x : Fin G.height → S.R) y) (h' : Rel r k' (x' : Fin G.height → S.R) y')
    (hx : cls D c (r + 1) x = cls D c (r + 1) x') : cls D c r y = cls D c r y' := by
  rw [cls_eq_iff] at hx ⊢
  exact (h.sub h').base hx
variable (D c)
def rep (r : ℕ) (q : QQ D c r) : H D c r := Function.surjInv (Submodule.Quotient.mk_surjective _) q
theorem cls_rep (r : ℕ) (q : QQ D c r) : cls D c r (rep D c r q) = q :=
  Function.surjInv_eq (Submodule.Quotient.mk_surjective _) q
def val (r : ℕ) (x : H D c (r + 1)) : H D c r := (exists_rel D c r x).choose
theorem rel_val (r : ℕ) (x : H D c (r + 1)) : ∃ k, Rel r k (x : Fin G.height → S.R) (val D c r x) :=
  (exists_rel D c r x).choose_spec
def psi (r : ℕ) : QQ D c (r + 1) →+ QQ D c r where
  toFun q := cls D c r (val D c r (rep D c (r + 1) q))
  map_zero' := by
    obtain ⟨k, hk⟩ := rel_val D c r (rep D c (r + 1) 0)
    have h := cls_eq_of_rel (x' := 0) (y' := 0) hk (Rel.zero r _) (by rw [cls_rep] <;> rfl)
    rw [h]
    rfl
  map_add' q q' := by
    obtain ⟨k, hk⟩ := rel_val D c r (rep D c (r + 1) (q + q'))
    obtain ⟨k1, hk1⟩ := rel_val D c r (rep D c (r + 1) q)
    obtain ⟨k2, hk2⟩ := rel_val D c r (rep D c (r + 1) q')
    have h := cls_eq_of_rel (x' := rep D c (r + 1) q + rep D c (r + 1) q')
      (y' := val D c r (rep D c (r + 1) q) + val D c r (rep D c (r + 1) q')) hk (hk1.add hk2)
      (by rw [cls_rep]; simp only [cls, Submodule.Quotient.mk_add]; rw [← cls, ← cls, cls_rep, cls_rep])
    rw [h]
    rfl
end GlobalTheory.PerfdLat.FrobQuot
namespace GlobalTheory.PerfdLat.FrobQuot
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
end GlobalTheory.PerfdLat.FrobQuot
namespace GlobalTheory.PerfdLat.FrobQuot
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
def actP (r : ℕ) : S.R ⧸ Ideal.span {(p : S.R)} →+* AddMonoid.End (QQ D c r) :=
  Ideal.Quotient.lift _ (Module.toAddMonoidEnd S.R (QQ D c r)) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    refine AddMonoidHom.ext fun q => ?_
    change (b * (p : S.R)) • q = 0
    rw [mul_smul, p_smul_QQ, smul_zero]
def bil (r : ℕ) : S.R ⧸ Ideal.span {(p : S.R)} →+ QQ D c (r + 1) →+ QQ D c r where
  toFun s := AddMonoidHom.comp (actP D c r s) (psi D c r)
  map_zero' := by rw [map_zero]; exact AddMonoidHom.zero_comp _
  map_add' s t := by rw [map_add]; exact AddMonoidHom.add_comp _ _ _
end GlobalTheory.PerfdLat.FrobQuot
namespace GlobalTheory.PerfdLat
end GlobalTheory.PerfdLat


