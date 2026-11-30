-- Prove2me | Definitions.hex_c6.hex_2c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyFrame
-- name    : Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyFrame
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:44:08.300293+00:00
-- url     : https://prove2.me/theorems/c62c0a5d-1ce3-4005-b6e7-ea6ac349c62a
-- title:
--   Any Frame
-- statement:
--   Definitions and structural lemmas for Any Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/AnyFrame.lean

import Definitions.hex_48.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_OfCharFrame
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_79.hex_57.Thm_Formalism_FrobeniusOrbits_hostGroup
import Theorems.hex_39.hex_51.Thm_Formalism_HC_D7_cop_qd
import Theorems.hex_16.hex_77.Thm_Formalism_HC_D7_d4
import Theorems.hex_97.hex_cc.Thm_Formalism_HC_D7_exists_sign
import Theorems.hex_4b.hex_37.Thm_Formalism_HC_D7_jac_congr
import Theorems.hex_74.hex_d7.Thm_Formalism_HC_D7_q4
import Theorems.hex_33.hex_0f.Thm_Formalism_HC_EvenData_exact
import Theorems.hex_1a.hex_3a.Thm_Formalism_HC_Frame_hostGroup
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_45.hex_63.Thm_Formalism_TwoAdicCyclotomicDecomposition_ModelEmbedding_unitsMap_neg_one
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


set_option autoImplicit false
noncomputable section
namespace Formalism.HC
open Formalism.FrobeniusOrbits
structure ModData where
  e : ℕ
  m : ℕ
  m_pos : 0 < m
  tower : 2 ^ (e + 2) ∣ m
  B : Type
  [grp : CommGroup B]
  ξ : (ZMod m)ˣ →* B
attribute [instance] ModData.grp
namespace ModData
variable (D : ModData)
instance neZero : NeZero D.m := ⟨D.m_pos.ne'⟩
def cl : (ZMod D.m)ˣ →* HGrp D.e := (QuotientGroup.mk' _).comp (ZMod.unitsMap D.tower)
theorem cl_apply (u : (ZMod D.m)ˣ) : D.cl u = hcl D.e (ZMod.unitsMap D.tower u) := rfl
def eta : (ZMod D.m)ˣ →* HGrp D.e × D.B := D.cl.prod D.ξ
theorem cl_neg_one : D.cl (-1) = 1 := by
  rw [cl_apply, D7.unitsMap_neg_one]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
abbrev R : Type := D.eta.range
instance : Finite D.R := Finite.of_surjective _ D.eta.rangeRestrict_surjective
instance : Fintype (Additive D.R) := Fintype.ofFinite _
def p1 : D.R →* HGrp D.e := (MonoidHom.fst _ _).comp D.eta.range.subtype
def p2 : D.R →* D.B := (MonoidHom.snd _ _).comp D.eta.range.subtype
theorem eq_one_of {x : D.R} (h1 : D.p1 x = 1) (h2 : D.p2 x = 1) : x = 1 := Subtype.ext (Prod.ext h1 h2)
theorem projection_surjective : Function.Surjective D.p1 := by
  intro h
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective h
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective D.tower u
  refine ⟨⟨D.eta v, v, rfl⟩, ?_⟩
  show D.cl v = _
  rw [cl_apply, hv]
  rfl
theorem exists_gen : ∃ a : D.R, ∀ x : D.R, D.p2 x = 1 ↔ x ∈ Subgroup.zpowers a := by
  haveI : IsCyclic (HGrp D.e) := (hostGroup D.e).2.2.2.2.2.1
  have hinj : Function.Injective (D.p1.comp D.p2.ker.subtype) := by
    intro x y hxy
    have hxy' : D.p1 x.1 = D.p1 y.1 := hxy
    have h1 : D.p1 (x.1 * y.1⁻¹) = 1 := by
      rw [map_mul, map_inv, hxy', mul_inv_cancel]
    have h2 : D.p2 (x.1 * y.1⁻¹) = 1 := by
      rw [map_mul, map_inv, MonoidHom.mem_ker.mp x.2, MonoidHom.mem_ker.mp y.2, inv_one, mul_one]
    exact Subtype.ext (mul_inv_eq_one.mp (D.eq_one_of h1 h2))
  haveI : IsCyclic D.p2.ker := isCyclic_of_injective (D.p1.comp D.p2.ker.subtype) hinj
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := D.p2.ker)
  refine ⟨g.1, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨x, hx⟩)
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
    have h3 := congrArg Subtype.val hk
    simpa using h3
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [map_zpow, MonoidHom.mem_ker.mp g.2, one_zpow]
def gen : D.R := D.exists_gen.choose
theorem gen_spec (x : D.R) : D.p2 x = 1 ↔ x ∈ Subgroup.zpowers D.gen := D.exists_gen.choose_spec x
def hA : Additive D.R →+ Additive (HGrp D.e) := MonoidHom.toAdditive D.p1
theorem hA_surj : Function.Surjective D.hA := D.projection_surjective
theorem hA_ker (k : ℤ) (hk : D.hA (k • Additive.ofMul D.gen) = 0) : k • Additive.ofMul D.gen = 0 := by
  rw [← ofMul_zpow] at hk ⊢
  have h2 : D.p2 (D.gen ^ k) = 1 := by
    rw [map_zpow, (D.gen_spec D.gen).mpr (Subgroup.mem_zpowers _), one_zpow]
  have h1 : D.p1 (D.gen ^ k) = 1 := by
    rw [← ofMul_eq_zero]
    exact hk
  rw [ofMul_eq_zero]
  exact D.eq_one_of h1 h2
def frame : Frame := Frame.ofGroup D.e D.hA D.hA_surj (Additive.ofMul D.gen) D.hA_ker
def isoA : D.frame.A ≃+ Additive D.R := Frame.ofGroupIso D.e D.hA D.hA_surj (Additive.ofMul D.gen) D.hA_ker
def iso : D.frame.MA ≃* D.R where
  toFun a := (D.isoA a.toAdd).toMul
  invFun x := Multiplicative.ofAdd (D.isoA.symm (Additive.ofMul x))
  left_inv a := by simp
  right_inv x := by simp
  map_mul' a b := by simp
theorem hH_eq (a : D.frame.MA) : D.frame.hH a = D.p1 (D.iso a) := rfl
def toA : (ZMod D.m)ˣ →* D.frame.MA := D.iso.symm.toMonoidHom.comp D.eta.rangeRestrict
theorem iso_toA (u : (ZMod D.m)ˣ) : D.iso (D.toA u) = D.eta.rangeRestrict u := D.iso.apply_symm_apply _
theorem toA_surj : Function.Surjective D.toA := D.iso.symm.surjective.comp (MonoidHom.rangeRestrict_surjective _)
theorem hH_toA (u : (ZMod D.m)ˣ) : D.frame.hH (D.toA u) = D.cl u := by
  rw [hH_eq, iso_toA]
  rfl
def xiA : D.frame.MA →* D.B := D.p2.comp D.iso.toMonoidHom
def w : ℤˣ →* D.frame.MA := D.toA.comp (Units.map (Int.castRingHom (ZMod D.m)).toMonoidHom)
theorem w_neg_one : D.w (-1) = D.toA (-1) := by
  show D.toA (Units.map (Int.castRingHom (ZMod D.m)).toMonoidHom (-1)) = _
  congr 1
  ext
  simp
theorem w_mul_self (s : ℤˣ) : D.w s * D.w s = 1 := by
  rw [← map_mul, Int.units_mul_self, map_one]
theorem hH_w (s : ℤˣ) : D.frame.hH (D.w s) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [map_one, map_one]
  · rw [w_neg_one, hH_toA, cl_neg_one]
    rfl
section Host
variable {q d : ℕ} (hH : HostHyp q d)
theorem m_dvd (q d : ℕ) : D.m ∣ D.m * q * d := ⟨q * d, by ring⟩
theorem q_dvd (q d : ℕ) : q ∣ D.m * q * d := ⟨D.m * d, by ring⟩
theorem d_dvd (q d : ℕ) : d ∣ D.m * q * d := ⟨D.m * q, by ring⟩
include hH in
theorem neZeroN : NeZero (D.m * q * d) := by
  have h1 := hH.1.pos
  have h2 := hH.2.1.pos
  have h3 := D.m_pos
  exact ⟨by positivity⟩
def art : (ZMod (D.m * q * d))ˣ →* D.frame.GG :=
  ((D7.sgnN hH.1 (D.q_dvd q d)).prod (D7.sgnN hH.2.1 (D.d_dvd q d))).prod
    (D.toA.comp (ZMod.unitsMap (D.m_dvd q d)) * D.w.comp (D7.sgnN hH.1 (D.q_dvd q d)))
theorem art_snd (u : (ZMod (D.m * q * d))ˣ) :
    (D.art hH u).2 = D.toA (ZMod.unitsMap (D.m_dvd q d) u) * D.w (D.art hH u).1.1 := rfl
theorem art_ps (u : (ZMod (D.m * q * d))ˣ) :
    (((D.art hH u).1.1 : ℤˣ) : ℤ) = jacobiSym (((u : ZMod (D.m * q * d)).val : ℕ) : ℤ) q := by
  haveI := D.neZeroN hH
  exact D7.sgnN_val hH.1 (D.q_dvd q d) u
theorem art_ch (u : (ZMod (D.m * q * d))ˣ) :
    (((D.art hH u).1.2 : ℤˣ) : ℤ) = jacobiSym (((u : ZMod (D.m * q * d)).val : ℕ) : ℤ) d := by
  haveI := D.neZeroN hH
  exact D7.sgnN_val hH.2.1 (D.d_dvd q d) u
theorem art_ps_one (u : (ZMod (D.m * q * d))ˣ) {y : ℕ} (hu : (u : ZMod (D.m * q * d)).val ≡ y [MOD q])
    (hy : jacobiSym (y : ℤ) q = 1) : (D.art hH u).1.1 = 1 := by
  have h := D.art_ps hH u
  have h2 : jacobiSym (((u : ZMod (D.m * q * d)).val : ℕ) : ℤ) q = jacobiSym (y : ℤ) q := by
    rw [jacobiSym.mod_left, jacobiSym.mod_left (y : ℤ), ← Int.natCast_mod, ← Int.natCast_mod,
      show (u : ZMod (D.m * q * d)).val % q = y % q from hu]
  exact Units.ext (by rw [h, h2, hy]; rfl)
theorem art_snd_one (u : (ZMod (D.m * q * d))ˣ) (hu : (u : ZMod (D.m * q * d)).val ≡ 1 [MOD D.m]) :
    (D.art hH u).2 = D.w (D.art hH u).1.1 := by
  haveI := D.neZeroN hH
  have h1 : ZMod.unitsMap (D.m_dvd q d) u = 1 := by
    apply Units.ext
    rw [D7.unitsMap_val, Units.val_one]
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu
    simpa using h2
  rw [art_snd, h1, map_one, one_mul]
variable (hc : Nat.Coprime D.m (q * d))
include hc in
theorem art_surj : Function.Surjective (D.art hH) := by
  have := D.neZeroN hH
  intro g
  obtain ⟨v, hv⟩ := D.toA_surj (g.2 * D.w g.1.1)
  obtain ⟨y, cy, hy⟩ := D7.exists_sign hH.1 (D7.q4 hH) g.1.1
  obtain ⟨z, cz, hz⟩ := D7.exists_sign hH.2.1 (D7.d4 hH) g.1.2
  obtain ⟨u, h1, h2, h3⟩ := exists_unit_three hc.coprime_mul_right_right hc.coprime_mul_left_right (D7.cop_qd hH)
    (v : ZMod D.m).val y z (ZMod.val_coe_unit_coprime v) cy cz
  have h4 : (D.art hH u).1.1 = g.1.1 := Units.ext (by rw [art_ps, D7.jac_congr h2, hy])
  refine ⟨u, Prod.ext (Prod.ext h4 (Units.ext ?_)) ?_⟩
  · rw [art_ch, D7.jac_congr h3, hz]
  · rw [art_snd, (unitsMap_eq_iff _ u v).mpr h1, hv, h4, mul_assoc, w_mul_self, mul_one]
variable (he : 2 ≤ D.e) (hs : ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ D.m → jacobiSym (-(d : ℤ)) l = 1)
def charData : CharData D.frame where
  q := q
  d := d
  QS := D.m
  hyp := hH
  two_le_e := he
  QS_pos := D.m_pos
  tower_dvd := D.tower
  QS_coprime := hc
  QS_split := hs
  art := D.art hH
  art_surj := D.art_surj hH hc
  art_neg_one := by
    have h1 : (D.art hH (-1)).1.1 = -1 := D7.sgnN_neg_one hH.1 (D7.q4 hH) _
    refine Prod.ext (Prod.ext h1 (D7.sgnN_neg_one hH.2.1 (D7.d4 hH) _)) ?_
    rw [art_snd, D7.unitsMap_neg_one, h1, ← w_neg_one]
    exact D.w_mul_self _
  art_h := fun u v hv => by
    have := D.neZeroN hH
    rw [art_snd, map_mul, hH_w, mul_one, hH_toA, cl_apply, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]
    exact congrArg (hcl D.e) (Units.ext ((D7.unitsMap_val _ u).trans hv.symm))
  art_d := fun u hu => by
    have h1 := D.art_ps_one hH u (hu.of_dvd (dvd_mul_left _ _)) (by simp)
    have h2 := D.art_snd_one hH u (hu.of_dvd (dvd_mul_right _ _))
    rw [h1, map_one] at h2
    rcases Int.units_eq_one_or (D.art hH u).1.2 with h3 | h3
    · exact Or.inl (Prod.ext (Prod.ext h1 h3) h2)
    · exact Or.inr (Prod.ext (Prod.ext h1 h3) h2)
  art_q := fun u hu => by
    have h2 := D.art_snd_one hH u (hu.of_dvd (dvd_mul_right _ _))
    refine Prod.ext (Prod.ext (Int.units_sq _) (Int.units_sq _)) ?_
    show (D.art hH u).2 ^ 2 = 1
    rw [h2, sq, w_mul_self]
  art_ch := D.art_ch hH
def host : HostRaw D.frame := (D.charData hH hc he hs).toHostRaw
end Host
end ModData
end Formalism.HC
end


