-- Prove2me | Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
-- name    : Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:17:11.932054+00:00
-- url     : https://prove2.me/theorems/7093ff63-3100-50c3-aaa4-ea9a26397c7d
-- title:
--   Intermediate Map Witt Quadratic
-- statement:
--   Definitions and structural lemmas for Intermediate Map Witt Quadratic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/IntermediateMapWittQuadratic.lean

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
namespace Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem IsLocalRing IntermediateField Polynomial
variable (p : ℕ) [hp : Fact p.Prime]
instance instCharZeroWW : CharZero (WW p) := by
  obtain ⟨q, hq⟩ := CharP.exists (WW p)
  rcases CharP.char_is_prime_or_zero (WW p) q with h | h
  · exfalso
    have h0 : ((q : ℕ) : WW p) = 0 := CharP.cast_eq_zero _ q
    have h1 : ((q : ℕ) : kb p) = 0 := by
      have := congrArg (WittVector.constantCoeff (p := p) (R := kb p)) h0
      rwa [map_natCast, map_zero] at this
    have h2 : p ∣ q := (CharP.cast_eq_zero_iff (kb p) p q).1 h1
    have h3 : p = q := (Nat.prime_dvd_prime_iff_eq hp.out h).1 h2
    exact (WittVector.irreducible p (k := kb p)).ne_zero (h3 ▸ h0)
  · subst h
    exact CharP.charP_to_charZero _
instance charZero_witt_fraction : CharZero (K0 p) :=
  charZero_of_injective_algebraMap (IsFractionRing.injective (WW p) (K0 p))
abbrev Kc : Type := AlgebraicClosure (K0 p)
def Oc : Subring (Kc p) := (integralClosure (WW p) (Kc p)).toSubring
variable (n : ℕ)
def gF : F2 p n →+* kb p := (IsAlgClosed.lift : F2 p n →ₐ[ZMod p] kb p).toRingHom
def gW : W2 p n →+* Kc p := (algebraMap (WW p) (Kc p)).comp (WittVector.map (gF p n))
theorem gW_injective : Function.Injective (gW p n) := by
  have h1 : Function.Injective (algebraMap (WW p) (Kc p)) := by
    rw [IsScalarTower.algebraMap_eq (WW p) (K0 p) (Kc p)]
    exact (algebraMap (K0 p) (Kc p)).injective.comp (IsFractionRing.injective (WW p) (K0 p))
  exact h1.comp (WittVector.map_injective _ (gF p n).injective)
def rtP : Kc p := (IsAlgClosed.exists_pow_nat_eq (p : Kc p) (n := 2) (by norm_num)).choose
theorem sqrtPrime_sq : rtP p ^ 2 = (p : Kc p) := by
  unfold rtP
  exact (IsAlgClosed.exists_pow_nat_eq (p : Kc p) (n := 2) (by norm_num)).choose_spec
def gO : OO p n →+* Kc p where
  toFun z := gW p n z.re + gW p n z.im * rtP p
  map_one' := by
    show gW p n (1 : OO p n).re + gW p n (1 : OO p n).im * rtP p = 1
    rw [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero, zero_mul, add_zero]
  map_zero' := by
    show gW p n (0 : OO p n).re + gW p n (0 : OO p n).im * rtP p = 0
    rw [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero, zero_mul, add_zero]
  map_add' x y := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]; ring
  map_mul' x y := by
    have h : rtP p * rtP p = (p : Kc p) := by rw [← sq, sqrtPrime_sq]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, map_natCast, zero_mul,
      add_zero]
    linear_combination (gW p n x.im * gW p n y.im) * (-h)
theorem gO_apply (z : OO p n) : gO p n z = gW p n z.re + gW p n z.im * rtP p := rfl
theorem gO_injective : Function.Injective (gO p n) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  rw [gO_apply] at hz
  by_cases hb : z.im = 0
  · have ha : gW p n z.re = 0 := by rw [hb, map_zero, zero_mul, add_zero] at hz; exact hz
    have ha' : z.re = 0 := gW_injective p n (by rw [ha, map_zero])
    ext <;> simp [ha', hb]
  · exfalso
    have hbK : gW p n z.im ≠ 0 := fun h => hb (gW_injective p n (by rw [h, map_zero]))
    have hr : rtP p = -gW p n z.re / gW p n z.im := by
      rw [eq_div_iff hbK]
      linear_combination hz
    have hcr : algebraMap (K0 p) (Kc p) (-(algebraMap (WW p) (K0 p) (WittVector.map (gF p n) z.re)) /
        algebraMap (WW p) (K0 p) (WittVector.map (gF p n) z.im)) = rtP p := by
      rw [hr]
      simp [gW, IsScalarTower.algebraMap_apply (WW p) (K0 p) (Kc p)]
    set c : K0 p := -(algebraMap (WW p) (K0 p) (WittVector.map (gF p n) z.re)) /
        algebraMap (WW p) (K0 p) (WittVector.map (gF p n) z.im) with hc
    have hc2 : c ^ 2 = (p : K0 p) := by
      apply (algebraMap (K0 p) (Kc p)).injective
      rw [map_pow, hcr, sqrtPrime_sq, map_natCast]
    have hci : IsIntegral (WW p) c :=
      ⟨Polynomial.X ^ 2 - Polynomial.C (p : WW p), Polynomial.monic_X_pow_sub_C _ two_ne_zero, by simp [hc2]⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hci
    have hy2 : y * y = (p : WW p) :=
      IsFractionRing.injective (WW p) (K0 p) (by rw [map_mul, hy, ← sq, hc2, map_natCast])
    rcases (WittVector.irreducible p).isUnit_or_isUnit hy2.symm with h | h
    · have hpu : IsUnit (p : WW p) := by rw [← hy2]; exact h.mul h
      exact (WittVector.irreducible p).not_isUnit hpu
    · have hpu : IsUnit (p : WW p) := by rw [← hy2]; exact h.mul h
      exact (WittVector.irreducible p).not_isUnit hpu
def gK : KO p n →+* Kc p := IsFractionRing.lift (gO_injective p n)
variable {p n}
def gL (L : IntermediateField (KO p n) (Om p n)) : L →+* Kc p :=
  letI : Algebra (KO p n) (Kc p) := (gK p n).toAlgebra
  (IsAlgClosed.lift : L →ₐ[KO p n] Kc p).toRingHom
def gWW (p : ℕ) [Fact p.Prime] (n : ℕ) : W2 p n →+* WW p := WittVector.map (gF p n)
end Formalism.L2.G


