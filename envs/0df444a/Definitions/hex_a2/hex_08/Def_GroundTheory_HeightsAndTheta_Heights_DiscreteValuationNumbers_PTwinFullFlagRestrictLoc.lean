-- Prove2me | Definitions.hex_a2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T11:24:31.043389+00:00
-- url     : https://prove2.me/theorems/a20832a4-553f-5e96-be34-07083b7b7672
-- title:
--   PTwin Full Flag Restrict Loc
-- statement:
--   Definitions and structural lemmas for PTwin Full Flag Restrict Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFullFlagRestrictLoc.lean

import Mathlib
import Definitions.hex_72.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsLocFrac
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_1c.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomog_iff_c75df70a60fa
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
namespace FlagRestrict
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
section Forms
open Classical
variable {R : Type*} [CommRing R]
def blkWt : (Σ k, ι k) → K → ℕ := fun p => Pi.single p.1 1
theorem weight_blkWt_apply (m : (Σ k, ι k) →₀ ℕ) (k : K) :
    Finsupp.weight (blkWt (ι := ι)) m k = ∑ i, m ⟨k, i⟩ := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_apply, Fintype.sum_sigma,
    Finset.sum_eq_single k]
  · simp [blkWt]
  · intro b _ hb
    simp [blkWt, Ne.symm hb]
  · simp
theorem isMultiHomog_iff (s : MRingOver R ι) (a : K → ℕ) :
    IsMultiHomog s a ↔ IsWeightedHomogeneous (blkWt (ι := ι)) s a := by
  constructor
  · intro h m hm
    funext k
    rw [weight_blkWt_apply]
    exact h m (mem_support_iff.mpr hm) k
  · intro h m hm k
    rw [← weight_blkWt_apply, h (mem_support_iff.mp hm)]
theorem isMultiHomog_mul {f g : MRingOver R ι} {a b : K → ℕ} (hf : IsMultiHomog f a)
    (hg : IsMultiHomog g b) : IsMultiHomog (f * g) (a + b) :=
  (isMultiHomog_iff _ _).2 (((isMultiHomog_iff _ _).1 hf).mul ((isMultiHomog_iff _ _).1 hg))
theorem isMultiHomog_add {f g : MRingOver R ι} {a : K → ℕ} (hf : IsMultiHomog f a)
    (hg : IsMultiHomog g a) : IsMultiHomog (f + g) a :=
  (isMultiHomog_iff _ _).2 (((isMultiHomog_iff _ _).1 hf).add ((isMultiHomog_iff _ _).1 hg))
theorem isMultiHomog_sub {f g : MRingOver R ι} {a : K → ℕ} (hf : IsMultiHomog f a)
    (hg : IsMultiHomog g a) : IsMultiHomog (f - g) a := by
  rw [isMultiHomog_iff] at *
  exact (weightedHomogeneousSubmodule R _ a).sub_mem hf hg
theorem isMultiHomog_C (c : R) : IsMultiHomog (C c : MRingOver R ι) 0 :=
  (isMultiHomog_iff _ _).2 (isWeightedHomogeneous_C _ _)
theorem isMultiHomog_one : IsMultiHomog (1 : MRingOver R ι) 0 := by
  simpa using isMultiHomog_C (R := R) (ι := ι) 1
def segForm (s : ∀ k, ι k) : MRingOver R ι := ∏ k, X ⟨k, s k⟩
theorem mcMap_of_isMultiHomog {Ω : Type*} [CommRing Ω] [Algebra R Ω] (x : (Σ k, ι k) → Ω)
    {H : MRingOver R ι} {α : K → ℕ} (hH : IsMultiHomog H α) :
    mcMap R x H = MvPolynomial.C (aeval x H) * ∏ k, X k ^ α k := by
  classical
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mcMap, aeval_monomial, MvPolynomial.algebraMap_apply, map_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
  rw [mul_assoc]
  congr 2
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← hH m hm k, ← Finset.prod_pow_eq_pow_sum]
theorem mem_mcIdeal_iff {Ω : Type*} [Field Ω] [Algebra R Ω] (x : (Σ k, ι k) → Ω)
    {H : MRingOver R ι} {α : K → ℕ} (hH : IsMultiHomog H α) :
    H ∈ mcIdeal R x ↔ aeval x H = 0 := by
  rw [mcIdeal, RingHom.mem_ker, mcMap_of_isMultiHomog x hH, mul_eq_zero, MvPolynomial.C_eq_zero]
  have : (∏ k, X k ^ α k : MvPolynomial K Ω) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (X_ne_zero k)
  simp [this]
end Forms
section GenPt
variable {F : Type*} [Field F] (Q : Ideal (MRingOver F ι)) [Q.IsPrime]
theorem aeval_genPt (H : MRingOver F ι) :
    aeval (genPt F Q) H = algebraMap (MRingOver F ι ⧸ Q) (FractionRing (MRingOver F ι ⧸ Q))
      (Ideal.Quotient.mk Q H) := by
  have h : (aeval (genPt F Q) : MRingOver F ι →ₐ[F] FractionRing (MRingOver F ι ⧸ Q)) =
      (IsScalarTower.toAlgHom F (MRingOver F ι ⧸ Q) (FractionRing (MRingOver F ι ⧸ Q))).comp
        (Ideal.Quotient.mkₐ F Q) := by
    refine MvPolynomial.algHom_ext fun p => ?_
    simp [genPt]
  exact congrArg (fun φ : MRingOver F ι →ₐ[F] FractionRing (MRingOver F ι ⧸ Q) => φ H) h
theorem aeval_genPt_eq_zero_iff (H : MRingOver F ι) : aeval (genPt F Q) H = 0 ↔ H ∈ Q := by
  rw [aeval_genPt, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
end GenPt
section Loc
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
abbrev red : MRingOver O ι →+* MRingOver (kap O) ι := MvPolynomial.map (IsLocalRing.residue O)
variable {O}
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
theorem aeval_ne_zero (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {G : MRingOver O ι} {α : K → ℕ}
    (hG : IsMultiHomog G α) (hGQ : red O G ∉ Q) : aeval x G ≠ 0 := fun h =>
  hGQ (hPQ (Ideal.mem_map_of_mem _ ((mem_mcIdeal_iff x hG).2 h)))
theorem aeval_genPt_red_ne_zero {G : MRingOver O ι} (hGQ : red O G ∉ Q) :
    aeval (genPt (kap O) Q) (red O G) ≠ 0 := fun h => hGQ ((aeval_genPt_eq_zero_iff Q _).1 h)
variable (O Q) in

def resOf (F G : MRingOver O ι) : FractionRing (MRingOver (kap O) ι ⧸ Q) :=
  aeval (genPt (kap O) Q) (red O F) / aeval (genPt (kap O) Q) (red O G)
theorem isLocFrac_mul {F G F' G' : MRingOver O ι} (h1 : IsLocFrac O Q F G) (h2 : IsLocFrac O Q F' G') :
    IsLocFrac O Q (F * F') (G * G') := by
  obtain ⟨α, hF, hG, hGQ⟩ := h1
  obtain ⟨β, hF', hG', hG'Q⟩ := h2
  refine ⟨α + β, isMultiHomog_mul hF hF', isMultiHomog_mul hG hG', ?_⟩
  rw [map_mul]
  exact fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hGQ hG'Q
theorem isLocFrac_add {F G F' G' : MRingOver O ι} (h1 : IsLocFrac O Q F G) (h2 : IsLocFrac O Q F' G') :
    IsLocFrac O Q (F * G' + G * F') (G * G') := by
  obtain ⟨α, hF, hG, hGQ⟩ := h1
  obtain ⟨β, hF', hG', hG'Q⟩ := h2
  refine ⟨α + β, isMultiHomog_add (isMultiHomog_mul hF hG') (isMultiHomog_mul hG hF'),
    isMultiHomog_mul hG hG', ?_⟩
  · rw [map_mul]
    exact fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hGQ hG'Q
theorem isLocFrac_C (c : O) : IsLocFrac O Q (C c) 1 := by
  refine ⟨0, isMultiHomog_C c, isMultiHomog_one, ?_⟩
  rw [map_one]
  exact fun h => ‹Q.IsPrime›.ne_top ((Ideal.eq_top_iff_one Q).2 h)
theorem resOf_congr (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {F G F' G' : MRingOver O ι}
    (h1 : IsLocFrac O Q F G) (h2 : IsLocFrac O Q F' G')
    (h : aeval x F / aeval x G = aeval x F' / aeval x G') : resOf O Q F G = resOf O Q F' G' := by
  obtain ⟨α, hF, hG, hGQ⟩ := h1
  obtain ⟨β, hF', hG', hG'Q⟩ := h2
  rw [div_eq_div_iff (aeval_ne_zero hPQ hG hGQ) (aeval_ne_zero hPQ hG' hG'Q)] at h
  have hH : IsMultiHomog (F * G' - F' * G) (α + β) := by
    refine isMultiHomog_sub (isMultiHomog_mul hF hG') ?_
    rw [add_comm]
    exact isMultiHomog_mul hF' hG
  have h0 : aeval x (F * G' - F' * G) = 0 := by
    rw [map_sub, map_mul, map_mul, h, sub_self]
  have hmem : red O (F * G' - F' * G) ∈ Q :=
    hPQ (Ideal.mem_map_of_mem _ ((mem_mcIdeal_iff x hH).2 h0))
  rw [← aeval_genPt_eq_zero_iff, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, sub_eq_zero] at hmem
  unfold resOf
  rw [div_eq_div_iff (aeval_genPt_red_ne_zero hGQ) (aeval_genPt_red_ne_zero hG'Q)]
  exact hmem
variable (x Q) in

def locAlg : Subalgebra O Ω where
  carrier := {z | ∃ F G : MRingOver O ι, IsLocFrac O Q F G ∧ aeval x G ≠ 0 ∧ z = aeval x F / aeval x G}
  mul_mem' := by
    rintro _ _ ⟨F, G, h1, hx, rfl⟩ ⟨F', G', h2, hx', rfl⟩
    exact ⟨F * F', G * G', isLocFrac_mul h1 h2, by rw [map_mul]; exact mul_ne_zero hx hx',
      by rw [map_mul, map_mul, mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨F, G, h1, hx, rfl⟩ ⟨F', G', h2, hx', rfl⟩
    exact ⟨F * G' + G * F', G * G', isLocFrac_add h1 h2, by rw [map_mul]; exact mul_ne_zero hx hx',
      by rw [div_add_div _ _ hx hx', map_add, map_mul, map_mul, map_mul]⟩
  algebraMap_mem' c := ⟨C c, 1, isLocFrac_C c, by simp, by simp⟩
theorem mem_locAlg_iff {z : Ω} : z ∈ locAlg x Q ↔
    ∃ F G : MRingOver O ι, IsLocFrac O Q F G ∧ aeval x G ≠ 0 ∧ z = aeval x F / aeval x G := Iff.rfl
theorem mem_locAlg (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {F G : MRingOver O ι} (h : IsLocFrac O Q F G) :
    aeval x F / aeval x G ∈ locAlg x Q :=
  ⟨F, G, h, aeval_ne_zero hPQ h.choose_spec.2.1 h.choose_spec.2.2, rfl⟩
open Classical in
variable (x Q) in

def rs (z : Ω) : FractionRing (MRingOver (kap O) ι ⧸ Q) :=
  if h : z ∈ locAlg x Q then resOf O Q (mem_locAlg_iff.1 h).choose (mem_locAlg_iff.1 h).choose_spec.choose else 0
theorem rs_eq (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {z : Ω} {F G : MRingOver O ι} (hFG : IsLocFrac O Q F G)
    (hz : z = aeval x F / aeval x G) : rs x Q z = resOf O Q F G := by
  have hm : z ∈ locAlg x Q := hz ▸ mem_locAlg hPQ hFG
  rw [rs, dif_pos hm]
  obtain ⟨h1, _, h2⟩ := (mem_locAlg_iff.1 hm).choose_spec.choose_spec
  exact resOf_congr hPQ h1 hFG (h2.symm.trans hz)
theorem rs_frac (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {F G : MRingOver O ι} (hFG : IsLocFrac O Q F G) :
    rs x Q (aeval x F / aeval x G) = resOf O Q F G :=
  rs_eq hPQ hFG rfl
theorem rs_algebraMap (hPQ : redIdeal O (mcIdeal O x) ≤ Q) (c : O) :
    rs x Q (algebraMap O Ω c) = algebraMap (kap O) _ (IsLocalRing.residue O c) := by
  rw [rs_eq hPQ (isLocFrac_C c) (by simp)]
  simp [resOf]
theorem rs_mul (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {a b : Ω} (ha : a ∈ locAlg x Q) (hb : b ∈ locAlg x Q) :
    rs x Q (a * b) = rs x Q a * rs x Q b := by
  obtain ⟨F, G, h1, hx, rfl⟩ := ha
  obtain ⟨F', G', h2, hx', rfl⟩ := hb
  rw [rs_frac hPQ h1, rs_frac hPQ h2, rs_eq hPQ (isLocFrac_mul h1 h2)
    (by rw [map_mul, map_mul, mul_div_mul_comm])]
  simp only [resOf, map_mul, mul_div_mul_comm]
theorem rs_add (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {a b : Ω} (ha : a ∈ locAlg x Q) (hb : b ∈ locAlg x Q) :
    rs x Q (a + b) = rs x Q a + rs x Q b := by
  obtain ⟨F, G, h1, hx, rfl⟩ := ha
  obtain ⟨F', G', h2, hx', rfl⟩ := hb
  rw [rs_frac hPQ h1, rs_frac hPQ h2, rs_eq hPQ (isLocFrac_add h1 h2)
    (by rw [div_add_div _ _ hx hx', map_add, map_mul, map_mul, map_mul])]
  simp only [resOf, map_add, map_mul]
  rw [div_add_div _ _ (aeval_genPt_red_ne_zero h1.choose_spec.2.2)
    (aeval_genPt_red_ne_zero h2.choose_spec.2.2)]
end Loc
section Chart
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
variable (x Q) in

def goodSub (hPQ : redIdeal O (mcIdeal O x) ≤ Q) (s : ∀ k, ι k) : Subalgebra O Ω where
  carrier := {a | a ∈ locAlg x Q ∧ rs x Q a ∈ chartRing (kap O) (mseg (genPt (kap O) Q)) s}
  mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨mul_mem ha hb, by rw [rs_mul hPQ ha hb]; exact mul_mem ha' hb'⟩
  add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨add_mem ha hb, by rw [rs_add hPQ ha hb]; exact add_mem ha' hb'⟩
  algebraMap_mem' c := ⟨Subalgebra.algebraMap_mem _ c, by
    rw [rs_algebraMap hPQ]; exact Subalgebra.algebraMap_mem _ _⟩
end Chart
end FlagRestrict
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles


