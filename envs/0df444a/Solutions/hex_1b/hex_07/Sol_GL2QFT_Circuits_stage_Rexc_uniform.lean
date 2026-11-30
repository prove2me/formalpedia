-- Prove2me | solution 1 for GL2QFT.Circuits.stage_Rexc_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T02:47:59.143131+00:00
-- url     : https://prove2.me/submissions/76c1db48-5329-4a6c-90dc-5b7bc7303cf9

import Definitions.hex_69.hex_3a.Def_GL2QFT_Circuits_ExceptionalReflections
import Theorems.hex_79.hex_ee.Thm_GL2QFT_Circuits_excColumns_gram
import Theorems.hex_7c.hex_1c.Thm_GL2QFT_Circuits_excSlot_uniform
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq

-- Character identities and elementary matrix norm facts adapt dmitry’s earlier
-- Prove2Me proofs of theorem_6_27 and totalA_hard_out_uniform (Apache-2.0).
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.FieldData
  GL2QFT.Circuits.Exceptional GL2QFT.Supplement.AGammaGates QAlgorithms
open scoped Matrix ComplexConjugate
namespace ExceptionalSynthesis

private lemma finrank_fq (D : FieldData) : Module.finrank (ZMod D.p) D.Fq = D.r := by
  have h := (AdjoinRoot.powerBasis' D.f_monic).finrank
  rwa [AdjoinRoot.powerBasis'_dim, D.f_deg] at h

private lemma finrank_fq2 (D : FieldData) : Module.finrank D.Fq D.Fq2 = 2 := by
  have h := (AdjoinRoot.powerBasis' D.F_monic).finrank
  rwa [AdjoinRoot.powerBasis'_dim, D.F_deg] at h

private lemma card_fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod D.p) (V := D.Fq),
    Nat.card_zmod, finrank_fq, FieldData.q]

private lemma natCard_fq (D : FieldData) : Nat.card D.Fq = D.q := by
  rw [← Fintype.card_eq_nat_card, card_fq]

private lemma algebraMap_nrm (D : FieldData) (z : D.Fq2) :
    algebraMap D.Fq D.Fq2 (D.nrm z) = z ^ (D.q + 1) := by
  have h := FiniteField.algebraMap_norm_eq_pow_sum D.Fq D.Fq2 z
  rw [finrank_fq2, natCard_fq, Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [FieldData.nrm, add_comm] using h

private lemma algebraMap_gen (D : FieldData) :
    algebraMap D.Fq D.Fq2 D.gen = D.h ^ (D.q + 1) := by
  simpa [FieldData.gen, FieldData.nrm] using algebraMap_nrm D D.h

private lemma orderOf_gen (D : FieldData) : orderOf D.gen = D.q - 1 := by
  have hinj : Function.Injective (algebraMap D.Fq D.Fq2) :=
    FaithfulSMul.algebraMap_injective D.Fq D.Fq2
  have h1 : orderOf D.gen = orderOf ((algebraMap D.Fq D.Fq2).toMonoidHom D.gen) :=
    (orderOf_injective (algebraMap D.Fq D.Fq2).toMonoidHom hinj D.gen).symm
  rw [h1, RingHom.toMonoidHom_eq_coe, RingHom.coe_monoidHom_mk]
  change orderOf (algebraMap D.Fq D.Fq2 D.gen) = D.q - 1
  rw [algebraMap_gen, orderOf_pow' D.h (by omega), D.h_order]
  change (D.q ^ 2 - 1) / Nat.gcd (D.q ^ 2 - 1) (D.q + 1) = D.q - 1
  have hfac : D.q ^ 2 - 1 = (D.q + 1) * (D.q - 1) := by
    have hq := D.one_lt_q
    zify [hq.le, show 1 ≤ D.q ^ 2 by nlinarith]
    ring
  rw [hfac, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by omega)]

private lemma gen_ne_zero (D : FieldData) : D.gen ≠ 0 := by
  intro hz
  have h1 := orderOf_gen D
  rw [hz, orderOf_zero] at h1
  have hq := D.one_lt_q
  omega

private lemma exists_gen_pow (D : FieldData) {x : D.Fq} (hx : x ≠ 0) :
    ∃ n : ℕ, D.gen ^ n = x := by
  let gu : D.Fqˣ := Units.mk0 D.gen (gen_ne_zero D)
  let xu : D.Fqˣ := Units.mk0 x hx
  have hord : orderOf gu = D.q - 1 := by
    rw [← orderOf_units, show (gu : D.Fq) = D.gen from rfl, orderOf_gen]
  have hcard : Nat.card D.Fqˣ = D.q - 1 := by
    rw [Nat.card_units, natCard_fq]
  have htop : Subgroup.zpowers gu = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
  have hmem : xu ∈ Subgroup.zpowers gu := htop ▸ Subgroup.mem_top xu
  obtain ⟨k, hk⟩ := hmem
  have hq : 1 < D.q := D.one_lt_q
  have hpos : (0 : ℤ) < orderOf gu := by rw [hord]; omega
  let m : ℕ := Int.toNat (k % (orderOf gu : ℤ))
  have hm : (m : ℤ) = k % (orderOf gu : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')
  refine ⟨m, ?_⟩
  have hn : gu ^ m = xu := by
    rw [← zpow_natCast, hm]
    calc gu ^ (k % (orderOf gu : ℤ))
        = gu ^ (k % (orderOf gu : ℤ)) * (gu ^ (orderOf gu : ℤ)) ^ (k / (orderOf gu : ℤ)) := by
            rw [zpow_natCast, pow_orderOf_eq_one gu, one_zpow, mul_one]
      _ = gu ^ (k % (orderOf gu : ℤ) + (orderOf gu : ℤ) * (k / (orderOf gu : ℤ))) := by
            rw [← zpow_mul, ← zpow_add]
      _ = gu ^ k := by rw [Int.emod_add_mul_ediv]
      _ = xu := hk
  exact congrArg Units.val hn

private lemma gen_pow_dlog (D : FieldData) {x : D.Fq} (hx : x ≠ 0) :
    D.gen ^ D.dlog x = x := by
  have h := exists_gen_pow D hx
  simpa [FieldData.dlog, dif_pos h] using Nat.find_spec h

private lemma dlog_modEq_of_pow (D : FieldData) {x : D.Fq} (hx : x ≠ 0) {n : ℕ}
    (hn : D.gen ^ n = x) : D.dlog x ≡ n [MOD (D.q - 1)] := by
  let gu : D.Fqˣ := Units.mk0 D.gen (gen_ne_zero D)
  have hpow : gu ^ D.dlog x = gu ^ n := by
    ext; simp [gu, gen_pow_dlog D hx, hn]
  have hord : orderOf gu = D.q - 1 := by
    rw [← orderOf_units, show (gu : D.Fq) = D.gen from rfl, orderOf_gen]
  rwa [pow_eq_pow_iff_modEq, hord] at hpow

private lemma dlog_one (D : FieldData) : D.dlog 1 = 0 := by
  have h := exists_gen_pow D (one_ne_zero : (1 : D.Fq) ≠ 0)
  simp only [FieldData.dlog, dif_pos h]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h (pow_zero D.gen))

private lemma exp_two_pi_I_div_eq_of_modEq {n a b : ℕ} (hn : n ≠ 0) (h : a ≡ b [MOD n]) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (n : ℂ)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp h
  have hbc : (b : ℂ) = (a : ℂ) + (k : ℂ) * (n : ℂ) := by
    have := congrArg (fun t : ℤ => (t : ℂ)) hk
    push_cast at this
    linear_combination this
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-k, ?_⟩
  rw [hbc]
  field_simp
  push_cast
  ring

private lemma chi_zero_right (D : FieldData) (α : D.Lab) : D.chi α 0 = 0 := by
  simp [FieldData.chi]

private lemma chi_one_right (D : FieldData) (α : D.Lab) : D.chi α 1 = 1 := by
  simp [FieldData.chi, dlog_one]

private lemma chi_mul (D : FieldData) (α : D.Lab) (x y : D.Fq) :
    D.chi α (x * y) = D.chi α x * D.chi α y := by
  by_cases hx : x = 0
  · subst hx; simp [chi_zero_right]
  by_cases hy : y = 0
  · subst hy; simp [chi_zero_right]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [FieldData.chi, if_neg hx, if_neg hy, if_neg hxy, ← Complex.exp_add]
  have hmod : D.dlog (x * y) ≡ D.dlog x + D.dlog y [MOD (D.q - 1)] :=
    dlog_modEq_of_pow D hxy (by rw [pow_add, gen_pow_dlog D hx, gen_pow_dlog D hy])
  have hmod' : α.val * D.dlog (x * y) ≡ α.val * D.dlog x + α.val * D.dlog y [MOD (D.q - 1)] := by
    simpa [mul_add] using hmod.mul_left α.val
  have hq : D.q - 1 ≠ 0 := by have := D.one_lt_q; omega
  rw [exp_two_pi_I_div_eq_of_modEq hq hmod']
  congr 1
  push_cast
  ring

private lemma chi_neg_one_sq (D : FieldData) (α : D.Lab) :
    D.chi α (-1) ^ 2 = 1 := by
  rw [sq, ← chi_mul, neg_mul_neg, one_mul, chi_one_right]

private lemma eO_apply {D : FieldData} {U : Type} (μ μ' : D.Irr ⊕ U) :
    eO D μ μ' = if μ' = μ then 1 else 0 := by
  simp [eO]

private lemma dotProduct_star_d (D : FieldData) (U : Type) [Fintype U]
    (α : D.Lab) (v : D.Irr ⊕ U → ℂ) :
    star (eO D (.inl (.inl α))) ⬝ᵥ v = v (.inl (.inl α)) := by
  simp only [dotProduct, Pi.star_apply]
  refine (Finset.sum_eq_single (.inl (.inl α)) ?_
    (fun h => False.elim (h (Finset.mem_univ _)))).trans ?_
  · intro o _ ho
    simp [eO_apply, ho]
  · simp [eO_apply]

private lemma dotProduct_star_a_d (D : FieldData) (γ : D.Lab) (U : Type) [Fintype U]
    (α' α : D.Lab) :
    star (fun o => AGammaExt D γ U o (some α')) ⬝ᵥ eO D (.inl (.inl α)) = 0 := by
  simp only [dotProduct, Pi.star_apply]
  refine (Finset.sum_eq_single (.inl (.inl α)) ?_
    (fun h => False.elim (h (Finset.mem_univ _)))).trans ?_
  · intro o _ ho
    simp [eO_apply, ho]
  · simp [AGammaExt, FieldData.AGamma, Matrix.of_apply]

private lemma dotProduct_star_d_a (D : FieldData) (γ : D.Lab) (U : Type) [Fintype U]
    (α' α : D.Lab) :
    star (eO D (.inl (.inl α'))) ⬝ᵥ (fun o => AGammaExt D γ U o (some α)) = 0 := by
  rw [dotProduct_star_d]
  simp [AGammaExt, FieldData.AGamma, Matrix.of_apply]

lemma norm_mulVec_le_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (Φ : Matrix Y X ℂ) (hiso : Φ.conjTranspose * Φ = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))‖ ≤ ‖ψ‖ := by
  have hsq : ‖WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := by
      intro z
      rw [RCLike.star_def, mul_comm, Complex.mul_conj]
      norm_cast
      exact (Complex.normSq_eq_norm_sq z).symm
    have h_lhs : (∑ i : Y, ‖(WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))) i‖ ^ 2) =
        ∑ i : Y, (star ((Φ.mulVec (WithLp.ofLp ψ)) i) * (Φ.mulVec (WithLp.ofLp ψ)) i).re :=
      Finset.sum_congr rfl fun i _ => hnorm _
    have h_rhs : (∑ j : X, ‖ψ j‖ ^ 2) = ∑ j : X, (star (ψ j) * ψ j).re :=
      Finset.sum_congr rfl fun j _ => hnorm _
    rw [h_lhs, h_rhs]
    have hsum : (∑ i : Y, star ((Φ.mulVec (WithLp.ofLp ψ)) i) * (Φ.mulVec (WithLp.ofLp ψ)) i) =
        ∑ j : X, star (ψ j) * ψ j := by
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ x : X, ∑ y : Y, ∑ z : X, star (ψ z) * star (Φ y z) * (Φ y x * ψ x)
          = ∑ x : X, ∑ z : X, (∑ y : Y, star (Φ y z) * Φ y x) * (star (ψ z) * ψ x) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro z _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro y _
            ring
        _ = ∑ x : X, ∑ z : X, (if z = x then (1 : ℂ) else 0) * (star (ψ z) * ψ x) := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro z _
            have hm : (∑ y : Y, star (Φ y z) * Φ y x) = if z = x then 1 else 0 := by
              have h := congrFun (congrFun hiso z) x
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
            rw [hm]
        _ = ∑ x : X, star (ψ x) * ψ x := by
            apply Finset.sum_congr rfl; intro x _
            simp
    have hre := congrArg Complex.re hsum
    simpa [Complex.re_sum] using hre
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq.le

lemma slot_unique (D : FieldData) (γ α β : D.Lab) (ha : 2*α=γ) (hb : 2*β=γ)
    (hslot : slot D α = slot D β) : α=β := by
  let n := D.q-1
  have hn : 0 < n := by dsimp [n]; have := D.one_lt_q; omega
  have hval (α : D.Lab) (h : 2*α=γ) : (2*α.val)%n=γ.val := by
    have hv : ((2*α.val : ℕ) : D.Lab) = γ := by push_cast; simpa using h
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hv
  have hx := hval α ha
  have hy := hval β hb
  have hltx : α.val < n := ZMod.val_lt _
  have hlty : β.val < n := ZMod.val_lt _
  change decide (n ≤ 2*α.val) = decide (n ≤ 2*β.val) at hslot
  have he : n ≤ 2*α.val ↔ n ≤ 2*β.val := by by_cases hx : n ≤ 2*α.val <;> by_cases hy : n ≤ 2*β.val <;> simp_all <;> omega
  apply ZMod.val_injective
  by_cases hax : n ≤ 2*α.val
  · have hay := he.mp hax
    rw [Nat.mod_eq_sub_mod hax,Nat.mod_eq_of_lt (by omega)] at hx
    rw [Nat.mod_eq_sub_mod hay,Nat.mod_eq_of_lt (by omega)] at hy
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hx
    rw [Nat.mod_eq_of_lt (by omega)] at hy
    omega

lemma root_cases (D : FieldData) (γ : D.Lab) (b : Bool) :
    roots D γ b = ∅ ∨ ∃ α : D.Lab, roots D γ b = {α} ∧ 2*α=γ ∧ slot D α=b := by
  by_cases he : (roots D γ b).Nonempty
  · obtain ⟨α,ha⟩ := he
    have hp : 2*α=γ ∧ slot D α=b := (Finset.mem_filter.mp ha).2
    right; refine ⟨α,?_,hp⟩
    ext β; simp only [Finset.mem_singleton]
    constructor
    · intro hb; have h := (Finset.mem_filter.mp hb).2
      exact slot_unique D γ β α h.1 hp.1 (h.2.trans hp.2.symm)
    · rintro rfl; exact ha
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp he)

lemma coeffs (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    ((signed D α : ℝ) : ℂ) = D.chi α (-1) / (Real.sqrt D.q : ℂ) ∧
    (plus D α)^2 = (1+signed D α)/2 ∧ (minus D α)^2 = (1-signed D α)/2 ∧
    2*plus D α*minus D α = Real.sqrt (((D.q : ℝ)-1)/D.q) := by
  have hqR : 2 < (D.q : ℝ) := by exact_mod_cast hq
  have hsqr := Real.sq_sqrt (by positivity : (0:ℝ) ≤ D.q)
  have hroot : 1 ≤ Real.sqrt (D.q : ℝ) := by nlinarith [Real.sqrt_nonneg (D.q : ℝ)]
  have hroot0 : 0 < Real.sqrt (D.q : ℝ) := by linarith
  have hc := (sq_eq_one_iff.mp (chi_neg_one_sq D α))
  have hsign : ((signed D α : ℝ) : ℂ) = D.chi α (-1)/(Real.sqrt D.q : ℂ) := by
    rcases hc with h|h <;> simp [signed,h]
  have hbound : -1 ≤ signed D α ∧ signed D α ≤ 1 := by
    rcases hc with h|h <;> simp only [signed,h,Complex.one_re,Complex.neg_re] <;>
      constructor <;> first | apply (le_div_iff₀ hroot0).mpr; linarith | apply (div_le_iff₀ hroot0).mpr; linarith
  have hsq : (signed D α)^2*D.q=1 := by
    rcases hc with h|h <;> simp only [signed,h,Complex.one_re,Complex.neg_re,div_pow,hsqr] <;>
      field_simp
  have hp : (plus D α)^2=(1+signed D α)/2 := Real.sq_sqrt (by linarith [hbound.1])
  have hm : (minus D α)^2=(1-signed D α)/2 := Real.sq_sqrt (by linarith [hbound.2])
  refine ⟨hsign,hp,hm,?_⟩
  have hsc : (signed D α)^2 = 1/(D.q : ℝ) := (eq_div_iff (by linarith)).mpr hsq
  have hval : (2*plus D α*minus D α)^2 = ((D.q:ℝ)-1)/D.q := by
    rw [mul_pow,mul_pow,hp,hm]
    field_simp at hsc ⊢
    nlinarith
  have hnon : 0 ≤ 2*plus D α*minus D α := by unfold plus minus; positivity
  exact (Real.sqrt_sq hnon) ▸ congrArg Real.sqrt hval

lemma normal_gram (D : FieldData) (hq : 2 < D.q) (γ α β : D.Lab)
    (ha : 2*α=γ) (hb : 2*β=γ) :
    star (normal D γ α) ⬝ᵥ normal D γ β = if α=β then 1 else 0 := by
  have haa := excColumns_gram D hq γ α β ha hb
  have had : star (target D γ α) ⬝ᵥ det D β = 0 := dotProduct_star_a_d D γ D.Irr α β
  have hda : star (det D α) ⬝ᵥ target D γ β = 0 := dotProduct_star_d_a D γ D.Irr α β
  have hdd : star (det D α) ⬝ᵥ det D β = if α=β then 1 else 0 := by
    rw [det,dotProduct_star_d]; simp [det,eO,eq_comm]
  have hstar (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [normal,star_add,star_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    star_neg,hstar,smul_eq_mul,haa,had,hda,hdd]
  by_cases h : α=β
  · subst β
    obtain ⟨_,hp,hm,_⟩ := coeffs D hq α
    have hp1 : (plus D α)^2+(minus D α)^2=1 := by linarith
    simp [hstar]
    exact_mod_cast (by nlinarith [hp1] : plus D α*plus D α+minus D α*minus D α=1)
  · simp [h]

lemma outer_star {ι : Type} (v : ι → ℂ) : (outer v)ᴴ = outer v := by
  simp [outer,Matrix.conjTranspose_vecMulVec]

lemma outer_mul_self {ι : Type} [Fintype ι] (v : ι → ℂ) (h : star v ⬝ᵥ v = 1) :
    outer v * outer v = outer v := by simp [outer,Matrix.vecMulVec_mul_vecMulVec,h]

lemma outer_mul_disjoint {ι : Type} [Fintype ι] (u v : ι → ℂ) (h : star u ⬝ᵥ v = 0) :
    outer u * outer v = 0 := by simp [outer,Matrix.vecMulVec_mul_vecMulVec,h]

lemma projector_cases (D : FieldData) (γ : D.Lab) (b : Bool) :
    projector D γ b = 0 ∨ ∃ α : D.Lab, 2*α=γ ∧ slot D α=b ∧
      projector D γ b = outer (normal D γ α) := by
  rcases root_cases D γ b with h | ⟨α,h,hr,hs⟩
  · left; simp [projector,h]
  · right; exact ⟨α,hr,hs,by simp [projector,h]⟩

lemma projector_props (D : FieldData) (hq : 2 < D.q) (γ : D.Lab) (b : Bool) :
    (projector D γ b)ᴴ = projector D γ b ∧
    projector D γ b * projector D γ b = projector D γ b := by
  rcases projector_cases D γ b with h | ⟨α,hr,_,h⟩
  · simp [h]
  · rw [h]
    exact ⟨outer_star _,outer_mul_self _ (by simpa using normal_gram D hq γ α α hr hr)⟩

lemma projector_cross (D : FieldData) (hq : 2 < D.q) (γ : D.Lab) :
    projector D γ true * projector D γ false = 0 := by
  rcases projector_cases D γ true with h | ⟨α,ha,hsa,h⟩
  · simp [h]
  rcases projector_cases D γ false with h' | ⟨β,hb,hsb,h'⟩
  · simp [h']
  have hne : α ≠ β := by rintro rfl; simp_all
  rw [h,h']
  exact outer_mul_disjoint _ _ (by simpa [hne] using normal_gram D hq γ α β ha hb)

lemma reflect_double (D : FieldData) (γ : D.Lab) (b : Bool) :
    reflect D γ b = 1-(projector D γ b+projector D γ b) := by
  simp [reflect, ← one_add_one_eq_two,add_smul]

lemma reflect_iso (D : FieldData) (hq : 2 < D.q) (γ : D.Lab) (b : Bool) :
    (reflect D γ b)ᴴ * reflect D γ b = 1 := by
  obtain ⟨hs,hp⟩ := projector_props D hq γ b
  rw [reflect_double,Matrix.conjTranspose_sub,Matrix.conjTranspose_add,Matrix.conjTranspose_one,hs]
  simp only [sub_mul,mul_sub,one_mul,mul_one,add_mul,mul_add,hp]
  abel

lemma block_mul {A X : Type} [Fintype A] [Fintype X] [DecidableEq A]
    (F G : A → Matrix X X ℂ) :
    subMat F * subMat G = subMat (fun a => F a * G a) := by
  classical
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single b]
  · by_cases h : a=b
    · subst b; simp [subMat,Matrix.mul_apply]
    · simp [subMat,h]
  · intro c _ hc; simp [subMat,hc]
  · simp

lemma block_star {A X : Type} [DecidableEq A] (F : A → Matrix X X ℂ) :
    (subMat F)ᴴ = subMat (fun a => (F a)ᴴ) := by
  ext ⟨a,i⟩ ⟨b,j⟩; by_cases h : a=b
  · subst b; simp [subMat,Matrix.conjTranspose_apply]
  · simp [subMat,Matrix.conjTranspose_apply,h,Ne.symm h]

lemma block_one {A X : Type} [DecidableEq A] [DecidableEq X] :
    subMat (fun _ : A => (1 : Matrix X X ℂ)) = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a=b
  · subst b; simp [subMat,Matrix.one_apply]
  · simp [subMat,Matrix.one_apply,h]

lemma gate_iso (D : FieldData) (hq : 2 < D.q) (b : Bool) :
    (gate D b)ᴴ * gate D b = 1 := by
  unfold gate
  rw [block_star,block_mul]
  simp_rw [reflect_iso D hq]
  exact block_one

lemma outer_sum {ι : Type} (p r : ℝ) (a d : ι → ℂ) :
    (-2:ℂ) • outer ((-(p:ℂ)) • a + (r:ℂ) • d) =
      ((-2*(p:ℂ)^2) • Matrix.vecMulVec a (star a) +
      (2*(p:ℂ)*(r:ℂ)) • Matrix.vecMulVec a (star d) +
      (2*(p:ℂ)*(r:ℂ)) • Matrix.vecMulVec d (star a) +
      (-2*(r:ℂ)^2) • Matrix.vecMulVec d (star d)) := by
  ext i j
  simp [outer,Matrix.vecMulVec_apply,star_add,star_neg,star_mul,Complex.conj_ofReal]
  ring

lemma rexc_block (D : FieldData) (hq : 2 < D.q) (γ : D.Lab) :
    reflect D γ true * reflect D γ false = Rexc D γ D.Irr := by
  let R := Finset.univ.filter (fun α : D.Lab => 2*α = γ)
  have hroot : roots D γ true ∪ roots D γ false = R := by
    ext α; cases h : slot D α <;> simp [roots,R,h]
  have hdis : Disjoint (roots D γ true) (roots D γ false) := by
    apply Finset.disjoint_left.mpr
    intro α ht hf
    have h := (Finset.mem_filter.mp ht).2.2
    have h' := (Finset.mem_filter.mp hf).2.2
    simp_all
  have hc (α : D.Lab) :
      (-2:ℂ) • outer (normal D γ α) =
      ((-(D.chi α (-1) / (Real.sqrt D.q : ℂ)) - 1) •
          Matrix.vecMulVec (target D γ α) (star (target D γ α)) +
       (Real.sqrt (((D.q:ℝ)-1)/D.q) : ℂ) • Matrix.vecMulVec (target D γ α) (star (det D α)) +
       (Real.sqrt (((D.q:ℝ)-1)/D.q) : ℂ) • Matrix.vecMulVec (det D α) (star (target D γ α)) +
       ((D.chi α (-1) / (Real.sqrt D.q : ℂ)) - 1) •
          Matrix.vecMulVec (det D α) (star (det D α))) := by
    obtain ⟨hs,hp,hm,hc⟩ := coeffs D hq α
    have hp' : (-2:ℝ)*(plus D α)^2 = -signed D α-1 := by linarith
    have hm' : (-2:ℝ)*(minus D α)^2 = signed D α-1 := by linarith
    have hpC : (-2:ℂ)*(plus D α : ℂ)^2 = -(signed D α:ℂ)-1 := by exact_mod_cast hp'
    have hmC : (-2:ℂ)*(minus D α : ℂ)^2 = (signed D α:ℂ)-1 := by exact_mod_cast hm'
    have hcC : (2:ℂ)*(plus D α : ℂ)*(minus D α : ℂ) =
        (Real.sqrt (((D.q:ℝ)-1)/D.q) : ℂ) := by exact_mod_cast hc
    unfold normal
    rw [outer_sum,hpC,hmC,hcC,hs]
  have hcorr : Rexc D γ D.Irr = 1+(-2:ℂ) • (projector D γ true + projector D γ false) := by
    rw [projector,projector,← Finset.sum_union hdis,hroot,Finset.smul_sum]
    unfold Rexc
    congr 1
    exact Finset.sum_congr rfl fun α _ => (hc α).symm
  rw [hcorr,reflect_double,reflect_double]
  simp only [sub_mul,mul_sub,one_mul,mul_one,add_mul,mul_add,projector_cross D hq γ,
    add_zero,zero_add,neg_smul,← one_add_one_eq_two,add_smul,one_smul]
  abel

theorem main : UniformlyImplementsOn (fun D => 2 < D.q) (fun D => gammaExtCode D)
    (fun D => gammaExtCode D) (fun D => subMat (fun γ => Rexc D γ D.Irr)) := by
  have h := uniformlyImplementsOn_seq (excSlot_uniform false) (excSlot_uniform true)
    (fun D hq => norm_mulVec_le_of_iso _ (gate_iso D hq false))
  apply uniformlyImplementsOn_eq h
  intro D hq
  unfold gate
  rw [block_mul]
  simp_rw [rexc_block D hq]

end ExceptionalSynthesis

theorem solution : UniformlyImplementsOn (fun D => 2 < D.q) (fun D => gammaExtCode D) (fun D => gammaExtCode D) (fun D => subMat (fun γ => Rexc D γ D.Irr)) := ExceptionalSynthesis.main
