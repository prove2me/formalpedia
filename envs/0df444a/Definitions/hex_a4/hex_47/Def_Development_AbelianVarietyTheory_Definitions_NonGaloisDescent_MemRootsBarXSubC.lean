-- Prove2me | Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T17:25:49.361678+00:00
-- url     : https://prove2.me/theorems/a4472d3a-cf68-4d61-b715-166b7044f6ee
-- title:
--   Mem Roots Bar XSub C
-- statement:
--   Definitions and structural lemmas for Mem Roots Bar XSub C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemRootsBarXSubC.lean

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
namespace GlobalTheory.GLq.Model
open Polynomial Formalism.CyclotomicNorms
abbrev ZC : Type := integralClosure ℤ ℂ
variable (g : ℕ) [hg : Fact g.Prime]
theorem exists_red : Nonempty (ZC →+* Fbar g) := by

  have hgZ : Prime (g : ℤ) := Nat.prime_iff_prime_int.mp hg.out
  have : (Ideal.span {(g : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hgZ.irreducible
  have hinj : Function.Injective (algebraMap ℤ ZC) := by
    intro a b hab
    have := congrArg (fun z : ZC => (z : ℂ)) hab
    simpa using this
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := ZC)
    (Ideal.span {(g : ℤ)}) (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  let _ : Field (ZC ⧸ Q) := Ideal.Quotient.field Q
  have hg0 : ((g : ℕ) : ZC ⧸ Q) = 0 := by
    have hmem : (g : ℤ) ∈ Q.comap (algebraMap ℤ ZC) := by
      rw [hQP]; exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_comap] at hmem
    have := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    simpa using this
  have : CharP (ZC ⧸ Q) g := (CharP.charP_iff_prime_eq_zero hg.out).mpr hg0
  let _ : Algebra (ZMod g) (ZC ⧸ Q) := ZMod.algebra' (ZC ⧸ Q) g (dvd_refl g)
  have : Algebra.IsIntegral (ZMod g) (ZC ⧸ Q) := by
    constructor
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hb : IsIntegral ℤ b := Algebra.IsIntegral.isIntegral b
    have h1 : IsIntegral ℤ (Ideal.Quotient.mk Q b) := by
      simpa using hb.map (Ideal.Quotient.mkₐ ℤ Q)
    exact h1.tower_top
  exact ⟨(IsAlgClosed.lift : (ZC ⧸ Q) →ₐ[ZMod g] Fbar g).toRingHom.comp (Ideal.Quotient.mk Q)⟩
def red : ZC →+* Fbar g := (exists_red g).some
theorem N_pos {d : ℕ} (hd : 0 < d) : 0 < g ^ d - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hd.ne' hg.out.one_lt)
theorem N_ne {d : ℕ} (hd : 0 < d) : ((g ^ d - 1 : ℕ) : Fbar g) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff (Fbar g) g] at h
  have h2 : g ∣ (g ^ d - 1) + 1 := by
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hg.out.pos)]
    exact dvd_pow_self g hd.ne'
  exact hg.out.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h).mp h2))
theorem exp_int (n : ℕ) : IsIntegral ℤ (Complex.exp (2 * Real.pi * Complex.I / n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, div_zero, Complex.exp_zero]
    exact isIntegral_one
  · exact (Complex.isPrimitiveRoot_exp n hn.ne').isIntegral hn
def ez (n : ℕ) : ZC := ⟨Complex.exp (2 * Real.pi * Complex.I / n), exp_int n⟩
theorem ez_prim {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (ez n) n := by
  have h : IsPrimitiveRoot ((integralClosure ℤ ℂ).val (ez n)) n :=
    Complex.isPrimitiveRoot_exp n hn.ne'
  exact h.of_map_of_injective (fun a b hab => Subtype.ext hab)
theorem gen_prim {d : ℕ} (hd : 0 < d) : IsPrimitiveRoot (red g (ez (g ^ d - 1))) (g ^ d - 1) := by
  have hN : 0 < g ^ d - 1 := N_pos g hd
  have hz := ez_prim hN

  have hmon : (X ^ (g ^ d - 1) - C (1 : ZC)).Monic := monic_X_pow_sub_C 1 hN.ne'
  have hdeg : (X ^ (g ^ d - 1) - C (1 : ZC)).natDegree = g ^ d - 1 := natDegree_X_pow_sub_C
  have hcard : Multiset.card (X ^ (g ^ d - 1) - C (1 : ZC)).roots =
      (X ^ (g ^ d - 1) - C (1 : ZC)).natDegree := by
    rw [hdeg]; exact hz.card_nthRoots_one
  have hsplit : (((X ^ (g ^ d - 1) - C (1 : ZC)).roots).map fun a => X - C a).prod =
      X ^ (g ^ d - 1) - C 1 := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rwa [hmon.leadingCoeff, C_1, one_mul] at this

  have hsep : (X ^ (g ^ d - 1) - C (1 : Fbar g)).Separable :=
    separable_X_pow_sub_C 1 (N_ne g hd) one_ne_zero
  have hmap' : ((((X ^ (g ^ d - 1) - C (1 : ZC)).roots).map (red g)).map fun b => X - C b).prod =
      X ^ (g ^ d - 1) - C 1 := by
    have hmap := congrArg (Polynomial.map (red g)) hsplit
    rw [Polynomial.map_multiset_prod, Multiset.map_map] at hmap
    rw [Multiset.map_map]
    simpa [Function.comp_def] using hmap
  have hnodup := nodup_roots hsep
  rw [← hmap', roots_multiset_prod_X_sub_C] at hnodup
  refine IsPrimitiveRoot.mk_of_lt _ hN ?_ ?_
  · rw [← map_pow, hz.pow_eq_one, map_one]
  · intro l hl hlN hred
    have hmem1 : ez (g ^ d - 1) ^ l ∈ (X ^ (g ^ d - 1) - C (1 : ZC)).roots := by
      rw [← nthRoots, mem_nthRoots hN, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hmem2 : (1 : ZC) ∈ (X ^ (g ^ d - 1) - C (1 : ZC)).roots := by
      rw [← nthRoots, mem_nthRoots hN, one_pow]
    have := Multiset.inj_on_of_nodup_map hnodup _ hmem1 _ hmem2 (by rw [map_pow, hred, map_one])
    exact hz.pow_ne_one_of_pos_of_lt hl.ne' hlN this
theorem ez_pow {m n : ℕ} (hn : 0 < n) (h : m ∣ n) : ez n ^ (n / m) = ez m := by
  obtain ⟨k, rfl⟩ := h
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  have hk : k ≠ 0 := by rintro rfl; simp at hn
  rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hm)]
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  show Complex.exp (2 * Real.pi * Complex.I / ((m * k : ℕ) : ℂ)) ^ k =
    Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  rw [← Complex.exp_nat_mul]
  congr 1
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  push_cast
  field_simp
theorem N_dvd (d e : ℕ) : g ^ d - 1 ∣ g ^ (d * e) - 1 := by
  simpa [pow_mul] using Nat.sub_dvd_pow_sub_pow (g ^ d) 1 e
def Lifts (x : Fbar g) (ω : ZC) : Prop := (∃ d, 0 < d ∧ ω ^ (g ^ d - 1) = 1) ∧ red g ω = x
theorem lifts_unique {x : Fbar g} {ω ω' : ZC} (h : Lifts g x ω) (h' : Lifts g x ω') : ω = ω' := by
  obtain ⟨⟨d, hd, hω⟩, hx⟩ := h
  obtain ⟨⟨d', hd', hω'⟩, hx'⟩ := h'
  have hD : 0 < d * d' := Nat.mul_pos hd hd'
  have hN := N_pos g hD

  have e1 : ω ^ (g ^ (d * d') - 1) = 1 := by
    obtain ⟨c, hc⟩ := N_dvd g d d'
    rw [hc, pow_mul, hω, one_pow]
  have e2 : ω' ^ (g ^ (d * d') - 1) = 1 := by
    obtain ⟨c, hc⟩ := N_dvd g d' d
    rw [Nat.mul_comm d d', hc, pow_mul, hω', one_pow]
  have : NeZero (g ^ (d * d') - 1) := ⟨hN.ne'⟩
  have hz := ez_prim hN
  obtain ⟨i, hi, rfl⟩ := hz.eq_pow_of_pow_eq_one e1
  obtain ⟨j, hj, rfl⟩ := hz.eq_pow_of_pow_eq_one e2
  have hij : red g (ez (g ^ (d * d') - 1)) ^ i = red g (ez (g ^ (d * d') - 1)) ^ j := by
    rw [← map_pow, ← map_pow, hx, hx']
  rw [(gen_prim g hD).pow_inj hi hj hij]
theorem exists_level {x : Fbar g} (hx : x ≠ 0) : ∃ d, 0 < d ∧ x ^ (g ^ d - 1) = 1 := by

  let K := IntermediateField.adjoin (ZMod g) ({x} : Set (Fbar g))
  have : FiniteDimensional (ZMod g) K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : Finite K := Module.finite_of_finite (ZMod g)
  let _ : Fintype K := Fintype.ofFinite K
  refine ⟨Module.finrank (ZMod g) K, Module.finrank_pos, ?_⟩
  have hcard : Fintype.card K = g ^ Module.finrank (ZMod g) K := by
    rw [Module.card_eq_pow_finrank (K := ZMod g), ZMod.card]
  have hxK : (⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩ : K) ≠ 0 := by
    intro h0; apply hx; simpa using congrArg Subtype.val h0
  have := FiniteField.pow_card_sub_one_eq_one _ hxK
  rw [hcard] at this
  simpa using congrArg Subtype.val this
theorem exists_lifts {x : Fbar g} (hx : x ≠ 0) : ∃ ω, Lifts g x ω := by
  obtain ⟨d, hd, hxd⟩ := exists_level g hx
  have : NeZero (g ^ d - 1) := ⟨(N_pos g hd).ne'⟩
  obtain ⟨i, -, hi⟩ := (gen_prim g hd).eq_pow_of_pow_eq_one hxd
  refine ⟨ez (g ^ d - 1) ^ i, ⟨d, hd, ?_⟩, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, (ez_prim (N_pos g hd)).pow_eq_one, one_pow]
  · rw [map_pow, hi]
theorem lifts_mul {x y : Fbar g} {ω ω' : ZC} (h : Lifts g x ω) (h' : Lifts g y ω') :
    Lifts g (x * y) (ω * ω') := by
  obtain ⟨⟨d, hd, hω⟩, hx⟩ := h
  obtain ⟨⟨d', hd', hω'⟩, hy⟩ := h'
  refine ⟨⟨d * d', Nat.mul_pos hd hd', ?_⟩, by rw [map_mul, hx, hy]⟩
  have e1 : ω ^ (g ^ (d * d') - 1) = 1 := by
    obtain ⟨c, hc⟩ := N_dvd g d d'
    rw [hc, pow_mul, hω, one_pow]
  have e2 : ω' ^ (g ^ (d * d') - 1) = 1 := by
    obtain ⟨c, hc⟩ := N_dvd g d' d
    rw [Nat.mul_comm d d', hc, pow_mul, hω', one_pow]
  rw [mul_pow, e1, e2, one_mul]
open Classical in

def tf (x : Fbar g) : ZC := if h : x ≠ 0 then (exists_lifts g h).choose else 0
theorem tf_spec {x : Fbar g} (hx : x ≠ 0) : Lifts g x (tf g x) := by
  unfold tf
  rw [dif_pos hx]
  exact (exists_lifts g hx).choose_spec
theorem tf_zero : tf g 0 = 0 := by
  unfold tf
  exact dif_neg (fun h => h rfl)
def teichM : Fbar g →* ℂ where
  toFun x := (tf g x : ℂ)
  map_one' := by
    have : tf g 1 = 1 := lifts_unique g (tf_spec g one_ne_zero) ⟨⟨1, one_pos, one_pow _⟩, map_one _⟩
    rw [this]; rfl
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx, tf_zero]
    by_cases hy : y = 0
    · simp [hy, tf_zero]
    rw [lifts_unique g (tf_spec g (mul_ne_zero hx hy)) (lifts_mul g (tf_spec g hx) (tf_spec g hy))]
    rfl
theorem teichM_inj (x y : Fbar g) (hx : x ≠ 0) (hy : y ≠ 0) (h : teichM g x = teichM g y) : x = y := by
  have h1 : tf g x = tf g y := Subtype.ext h
  rw [← (tf_spec g hx).2, ← (tf_spec g hy).2, h1]
def datumOf (t : Fbar g →* ℂ) (ht : ∀ x y, x ≠ 0 → y ≠ 0 → t x = t y → x = y) : LabelDatum g where
  teich := t
  teich_inj := ht
  gen d := red g (ez (g ^ d - 1))
  gen_order d hd := ((gen_prim g hd).eq_orderOf).symm
  gen_norm d e hd he := by
    rw [← map_pow, ez_pow (N_pos g (Nat.mul_pos hd he)) (N_dvd g d e)]
def datum : LabelDatum g := datumOf g (teichM g) (teichM_inj g)
instance : Nonempty (LabelDatum g) := ⟨datum g⟩
open Formalism.MainNotions.ArithmeticCylinders
variable {g}
end GlobalTheory.GLq.Model


