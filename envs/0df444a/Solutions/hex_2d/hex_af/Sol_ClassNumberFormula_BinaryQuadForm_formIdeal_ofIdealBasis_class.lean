-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.formIdeal_ofIdealBasis_class
-- status  : ACCEPTED   (disprove)
-- author  : @HaZeLnU7
-- created : 2026-12-07T14:32:38.162993+00:00
-- url     : https://prove2.me/submissions/c3ebafac-256a-4c50-bb9e-cde8b4850b3f

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace ClassNumberFormula.AuxM23

open Polynomial

theorem no_rat_sq (b : ℚ) : b ^ 2 ≠ -23 := by
  intro h; nlinarith [sq_nonneg b]

instance factM : Fact (Irreducible (X ^ 2 - C ((-23:ℤ) : ℚ))) := ⟨by
  have := X_pow_sub_C_irreducible_of_prime (K := ℚ) Nat.prime_two (a := ((-23:ℤ):ℚ))
    (fun b => by push_cast; exact no_rat_sq b)
  simpa using this⟩

abbrev K := AdjoinRoot (X ^ 2 - C ((-23:ℤ) : ℚ))

theorem root_sq : (AdjoinRoot.root (X ^ 2 - C ((-23:ℤ) : ℚ))) ^ 2 = (-23 : K) := by
  have h := AdjoinRoot.mk_self (f := X ^ 2 - C ((-23:ℤ) : ℚ))
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  rw [sub_eq_zero.mp h]
  simp only [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]

theorem finrankK : Module.finrank ℚ K = 2 := by
  rw [(AdjoinRoot.powerBasis (Irreducible.ne_zero factM.out)).finrank]
  rw [AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]

theorem trace_root : Algebra.trace ℚ K (AdjoinRoot.root (X ^ 2 - C ((-23:ℤ) : ℚ))) = 0 := by
  have hne := Irreducible.ne_zero factM.out
  have := PowerBasis.trace_gen_eq_nextCoeff_minpoly (AdjoinRoot.powerBasis hne)
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hne] at this
  erw [this]
  have hl : (X ^ 2 - C ((-23:ℤ) : ℚ)).leadingCoeff = 1 := by
    apply Polynomial.Monic.leadingCoeff
    exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
  rw [hl]
  simp [Polynomial.nextCoeff]

theorem trace_const (q : ℚ) : Algebra.trace ℚ K (algebraMap ℚ K q) = 2 * q := by
  rw [Algebra.trace_algebraMap, finrankK]; simp

theorem root_not_rat (q : ℚ) : AdjoinRoot.root (X ^ 2 - C ((-23:ℤ) : ℚ)) ≠ algebraMap ℚ K q := by
  intro h
  have h8 := root_sq
  rw [h, ← map_pow] at h8
  have : q ^ 2 = -23 := by
    apply (algebraMap ℚ K).injective
    rw [h8]; simp
  exact no_rat_sq _ this

theorem li_one_root : LinearIndependent ℚ ![(1 : K), AdjoinRoot.root (X ^ 2 - C ((-23:ℤ) : ℚ))] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    simp only [zero_smul, add_zero] at hst
    rw [Algebra.smul_def, mul_one] at hst
    exact ⟨(algebraMap ℚ K).injective (hst.trans (map_zero _).symm), rfl⟩
  · exfalso
    apply root_not_rat (-(s / t))
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
    have htK : algebraMap ℚ K t ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap ℚ K).injective]; exact ht
    calc AdjoinRoot.root (X ^ 2 - C ((-23:ℤ) : ℚ))
        = (algebraMap ℚ K t)⁻¹ * (algebraMap ℚ K t * AdjoinRoot.root (X ^ 2 - C ((-23:ℤ) : ℚ))) := by
          rw [← mul_assoc, inv_mul_cancel₀ htK, one_mul]
      _ = (algebraMap ℚ K t)⁻¹ * (- algebraMap ℚ K s) := congrArg (fun z => (algebraMap ℚ K t)⁻¹ * z) (eq_neg_of_add_eq_zero_right hst)
      _ = algebraMap ℚ K (-(s / t)) := by rw [map_neg, map_div₀]; ring

noncomputable def BK : Module.Basis (Fin 2) ℚ K :=
  basisOfLinearIndependentOfCardEqFinrank li_one_root (by simp [finrankK])

theorem BK_apply (i : Fin 2) : BK i = ![(1 : K), AdjoinRoot.root (X ^ 2 - C ((-23:ℤ) : ℚ))] i := by
  simp [BK]

theorem BK_repr (a c : ℚ) (i : Fin 2) :
    BK.repr (a • BK 0 + c • BK 1) i = ![a, c] i := by
  fin_cases i <;> simp

theorem normK (p q : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K p + algebraMap ℚ K q * AdjoinRoot.root (X ^ 2 - C ((-23:ℤ) : ℚ)))
      = p ^ 2 + 23 * q ^ 2 := by
  set r := AdjoinRoot.root (X ^ 2 - C ((-23:ℤ) : ℚ)) with hr
  have h0 : BK 0 = 1 := by rw [BK_apply]; rfl
  have h1 : BK 1 = r := by rw [BK_apply]; rfl
  have hx : algebraMap ℚ K p + algebraMap ℚ K q * r = p • BK 0 + q • BK 1 := by
    rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one]; rfl
  have hxr : (algebraMap ℚ K p + algebraMap ℚ K q * r) * BK 1 = (-23 * q) • BK 0 + p • BK 1 := by
    rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul]
    have := root_sq; rw [← hr] at this
    rw [show (algebraMap ℚ K p + algebraMap ℚ K q * r) * r = algebraMap ℚ K p * r + algebraMap ℚ K q * r ^ 2 by ring, this]
    rw [map_neg, map_ofNat]; ring_nf; rw [mul_comm]; rfl
  have hx0 : (algebraMap ℚ K p + algebraMap ℚ K q * r) * BK 0 = p • BK 0 + q • BK 1 := by
    rw [h0, mul_one, hx, h0]
  rw [Algebra.norm_eq_matrix_det BK, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, hx0, hxr, BK_repr]
  simp; ring

theorem traceK (p q : ℚ) :
    Algebra.trace ℚ K (algebraMap ℚ K p + algebraMap ℚ K q * AdjoinRoot.root (X ^ 2 - C ((-23:ℤ) : ℚ)))
      = 2 * p := by
  rw [map_add, trace_const, mul_comm, ← Algebra.smul_def, LinearMap.map_smul, trace_root, smul_zero, add_zero]

theorem hx_form (p q : ℚ) : algebraMap ℚ K p + algebraMap ℚ K q * AdjoinRoot.root (X ^ 2 - C ((-23:ℤ) : ℚ))
    = p • BK 0 + q • BK 1 := by
  have h0 : BK 0 = 1 := by rw [BK_apply]; rfl
  have h1 : BK 1 = AdjoinRoot.root (X ^ 2 - C ((-23:ℤ) : ℚ)) := by rw [BK_apply]; rfl
  rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one]; rfl

theorem coords (z : K) : z = algebraMap ℚ K (BK.repr z 0)
    + algebraMap ℚ K (BK.repr z 1) * AdjoinRoot.root (X ^ 2 - C ((-23:ℤ) : ℚ)) := by
  rw [hx_form]
  conv_lhs => rw [← BK.sum_repr z]
  rw [Fin.sum_univ_two]

theorem coord_eq {a c a' c' : ℚ}
    (h : algebraMap ℚ K a + algebraMap ℚ K c * AdjoinRoot.root (X ^ 2 - C ((-23:ℤ) : ℚ))
      = algebraMap ℚ K a' + algebraMap ℚ K c' * AdjoinRoot.root (X ^ 2 - C ((-23:ℤ) : ℚ))) :
    a = a' ∧ c = c' := by
  rw [hx_form, hx_form] at h
  have h0 := congrArg (fun z => BK.repr z 0) h
  have h1 := congrArg (fun z => BK.repr z 1) h
  simp only [BK_repr] at h0 h1
  exact ⟨h0, h1⟩


local notation "rr" => AdjoinRoot.root (X ^ 2 - C ((-23:ℤ) : ℚ))

theorem hh : 2 * algebraMap ℚ K (1/2) = 1 := by
  rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]; norm_num

noncomputable def omg : K := algebraMap ℚ K (1/2) + algebraMap ℚ K (1/2) * rr

theorem omg_sq : omg ^ 2 = omg - 6 := by
  unfold omg
  have h1 := hh
  have h2 := root_sq
  linear_combination (algebraMap ℚ K (1/2)) ^ 2 * h2 +
    (-(11 * algebraMap ℚ K (1/2) + 6) + rr * algebraMap ℚ K (1/2)) * h1

theorem omg_integral : IsIntegral ℤ omg := by
  refine ⟨X ^ 2 - X + C 6, ?_, ?_⟩
  · monicity!
  · have := omg_sq
    simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    rw [this]; simp

noncomputable def w : 𝓞 K := ⟨omg, omg_integral⟩

theorem w_coe : ((w : 𝓞 K) : K) = omg := rfl

theorem w_sq : w * w = w - 6 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_mul, map_sub,
    map_ofNat, ← RingOfIntegers.coe_eq_algebraMap, w_coe, ← pow_two, omg_sq]

theorem omg_form (s t : ℚ) : algebraMap ℚ K s + algebraMap ℚ K t * omg
    = algebraMap ℚ K (s + t / 2) + algebraMap ℚ K (t / 2) * rr := by
  unfold omg
  have e1 : algebraMap ℚ K (s + t / 2) = algebraMap ℚ K s + algebraMap ℚ K t * algebraMap ℚ K (1/2) := by
    rw [← map_mul, ← map_add]; congr 1; ring
  have e2 : algebraMap ℚ K (t / 2) = algebraMap ℚ K t * algebraMap ℚ K (1/2) := by
    rw [← map_mul]; congr 1; ring
  rw [e1, e2]; ring

theorem int_form (s t : ℤ) : ((s : K) + (t : K) * omg)
    = algebraMap ℚ K ((s:ℚ) + (t:ℚ) / 2) + algebraMap ℚ K ((t:ℚ) / 2) * rr := by
  rw [← omg_form]
  have e1 : algebraMap ℚ K (s:ℚ) = (s:K) := map_intCast _ _
  have e2 : algebraMap ℚ K (t:ℚ) = (t:K) := map_intCast _ _
  rw [e1, e2]

theorem ints_unique {s t s' t' : ℤ} (h : (s : K) + (t : K) * omg = (s' : K) + (t' : K) * omg) :
    s = s' ∧ t = t' := by
  rw [int_form, int_form] at h
  obtain ⟨h1, h2⟩ := coord_eq h
  have ht : t = t' := by
    have : (t:ℚ) = t' := by linarith
    exact_mod_cast this
  subst ht
  refine ⟨?_, rfl⟩
  have : (s:ℚ) = s' := by linarith
  exact_mod_cast this

theorem int_of_integral {x : ℚ} (hx : IsIntegral ℤ x) : ∃ n : ℤ, (n : ℚ) = x := by
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  exact ⟨n, by rw [← hn]; simp⟩

theorem decomp (x : 𝓞 K) : ∃ s t : ℤ, (x : K) = (s : K) + (t : K) * omg := by
  set y : K := (x : K) with hydef
  have hyint : IsIntegral ℤ y := RingOfIntegers.isIntegral_coe x
  set p := BK.repr y 0
  set q := BK.repr y 1
  have hy : y = algebraMap ℚ K p + algebraMap ℚ K q * rr := coords y
  obtain ⟨A, hA⟩ := int_of_integral (Algebra.isIntegral_trace (L := ℚ) hyint)
  obtain ⟨N, hN⟩ := int_of_integral (Algebra.isIntegral_norm ℚ hyint)
  rw [hy, traceK] at hA
  rw [hy, normK] at hN
  -- u = 46 q is an integer
  have hu2 : ((46 * q) ^ 2 : ℚ) = ((23 * (4 * N - A ^ 2) : ℤ) : ℚ) := by
    push_cast; rw [hN, hA]; ring
  obtain ⟨U, hU⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := ℤ) (K := ℚ)
    (x := 46 * q) (n := 2) two_pos (by rw [hu2]; exact isIntegral_algebraMap)
  simp only [algebraMap_int_eq, eq_intCast] at hU
  have hUsq : U ^ 2 = 23 * (4 * N - A ^ 2) := by
    have : ((U ^ 2 : ℤ) : ℚ) = ((23 * (4 * N - A ^ 2) : ℤ) : ℚ) := by push_cast; rw [hU, hu2]; push_cast; ring
    exact_mod_cast this
  have h23 : (23 : ℤ) ∣ U := by
    have hp : Prime (23 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    exact hp.dvd_of_dvd_pow (n := 2) ⟨_, hUsq⟩
  obtain ⟨B, hB⟩ := h23
  have hBq : (B : ℚ) = 2 * q := by
    have : ((U:ℤ):ℚ) = 23 * B := by rw [hB]; push_cast; ring
    rw [hU] at this; linarith
  have hABN : A ^ 2 + 23 * B ^ 2 = 4 * N := by
    have : ((A ^ 2 + 23 * B ^ 2 : ℤ) : ℚ) = ((4 * N : ℤ) : ℚ) := by
      push_cast; rw [hA, hBq, hN]; ring
    exact_mod_cast this
  have h2 : (2 : ℤ) ∣ A - B := by
    have hp : Prime (2 : ℤ) := Int.prime_two
    apply hp.dvd_of_dvd_pow (n := 2)
    exact ⟨2 * N - 12 * B ^ 2 - B * (A - B), by linear_combination hABN⟩
  obtain ⟨s, hs⟩ := h2
  refine ⟨s, B, ?_⟩
  rw [hy, int_form]
  have hp' : p = (s:ℚ) + (B:ℚ) / 2 := by
    have : ((A - B : ℤ) : ℚ) = 2 * s := by rw [hs]; push_cast; ring
    push_cast at this; linarith
  have hq' : q = (B:ℚ) / 2 := by linarith
  rw [hp', hq']

abbrev O := 𝓞 K

theorem coeO_int (s : ℤ) : (((s : O)) : K) = (s : K) := map_intCast (algebraMap O K) s

theorem coe_form (s t : ℤ) : (((s : O) + (t : O) * w : O) : K) = (s : K) + (t : K) * omg := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, ← RingOfIntegers.coe_eq_algebraMap,
    ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap, coeO_int, coeO_int, w_coe]

theorem decompO (x : O) : ∃ s t : ℤ, x = (s : O) + (t : O) * w := by
  obtain ⟨s, t, h⟩ := decomp x
  exact ⟨s, t, RingOfIntegers.ext (by rw [coe_form]; exact h)⟩

theorem uniqueO {s t s' t' : ℤ} (h : (s : O) + (t : O) * w = (s' : O) + (t' : O) * w) :
    s = s' ∧ t = t' := by
  apply ints_unique
  rw [← coe_form, ← coe_form, h]

theorem normO (s t : ℤ) : Algebra.norm ℤ ((s : O) + (t : O) * w) = s ^ 2 + s * t + 6 * t ^ 2 := by
  have h := Algebra.coe_norm_int (K := K) ((s : O) + (t : O) * w)
  rw [coe_form, int_form, normK] at h
  have : ((Algebra.norm ℤ ((s : O) + (t : O) * w) : ℤ) : ℚ) = ((s ^ 2 + s * t + 6 * t ^ 2 : ℤ) : ℚ) := by
    rw [h]; push_cast; ring
  exact_mod_cast this

theorem liO : LinearIndependent ℤ ![(1 : O), w] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at hst
  have := uniqueO (s := s) (t := t) (s' := 0) (t' := 0) (by rw [hst]; simp)
  exact this

theorem spO : ⊤ ≤ Submodule.span ℤ (Set.range ![(1 : O), w]) := by
  rintro x -
  obtain ⟨s, t, rfl⟩ := decompO x
  have e : (s : O) + (t : O) * w = s • ![(1 : O), w] 0 + t • ![(1 : O), w] 1 := by
    simp [zsmul_eq_mul]
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

noncomputable def bO : Module.Basis (Fin 2) ℤ O := Module.Basis.mk liO spO

theorem bO0 : bO 0 = 1 := by simp [bO]
theorem bO1 : bO 1 = w := by simp [bO]

noncomputable def PP : Ideal O := Ideal.span {(2 : O), w}
noncomputable def QQ : Ideal O := Ideal.span {(3 : O), w}

theorem w_memP : w ∈ PP := Ideal.subset_span (by simp)
theorem two_memP : (2 : O) ∈ PP := Ideal.subset_span (by simp)
theorem w_memQ : w ∈ QQ := Ideal.subset_span (by simp)
theorem three_memQ : (3 : O) ∈ QQ := Ideal.subset_span (by simp)

theorem two_ne : (2 : O) ≠ 0 := by
  intro h
  have := uniqueO (s := 2) (t := 0) (s' := 0) (t' := 0) (by push_cast; simp [h])
  omega

theorem three_ne : (3 : O) ≠ 0 := by
  intro h
  have := uniqueO (s := 3) (t := 0) (s' := 0) (t' := 0) (by push_cast; simp [h])
  omega

theorem P_ne : PP ≠ 0 := by
  intro h
  have := two_memP
  rw [h, Submodule.zero_eq_bot, Ideal.mem_bot] at this
  exact two_ne this

theorem Q_ne : QQ ≠ 0 := by
  intro h
  have := three_memQ
  rw [h, Submodule.zero_eq_bot, Ideal.mem_bot] at this
  exact three_ne this

noncomputable def vP : Fin 2 → PP := ![⟨w, w_memP⟩, ⟨2, two_memP⟩]

theorem liP : LinearIndependent ℤ vP := by
  apply LinearIndependent.of_comp (PP.subtype.restrictScalars ℤ)
  have : (PP.subtype.restrictScalars ℤ) ∘ vP = ![w, (2 : O)] := by
    funext i; fin_cases i <;> rfl
  rw [this, LinearIndependent.pair_iff]
  intro s t hst
  rw [zsmul_eq_mul, zsmul_eq_mul] at hst
  have := uniqueO (s := 2 * t) (t := s) (s' := 0) (t' := 0) (by
    push_cast; linear_combination hst)
  omega

theorem spP : ⊤ ≤ Submodule.span ℤ (Set.range vP) := by
  rintro ⟨x, hx⟩ -
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hx
  obtain ⟨a1, a2, rfl⟩ := decompO a
  obtain ⟨b1, b2, rfl⟩ := decompO b
  have key : x = ((2 * a2 + b1 + b2 : ℤ) : O) * w + ((a1 - 3 * b2 : ℤ) : O) * 2 := by
    rw [← hab]; push_cast
    linear_combination (b2 : O) * w_sq
  have e : (⟨x, hx⟩ : PP) = (2 * a2 + b1 + b2) • vP 0 + (a1 - 3 * b2) • vP 1 := by
    have hs : ∀ (r : ℤ) (y : PP), ((r • y : PP) : O) = r • (y : O) :=
      fun r y => (PP.subtype.restrictScalars ℤ).map_smul r y
    apply Subtype.ext
    rw [Submodule.coe_add, hs, hs, zsmul_eq_mul, zsmul_eq_mul]
    exact key
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

noncomputable def eP : Module.Basis (Fin 2) ℤ PP := Module.Basis.mk liP spP

theorem eP0 : ((eP 0 : PP) : O) = w := by simp [eP, vP]
theorem eP1 : ((eP 1 : PP) : O) = 2 := by simp [eP, vP]

theorem absP : Ideal.absNorm PP = 2 := by
  rw [← Ideal.natAbs_det_basis_change bO PP eP, Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, Function.comp_apply, eP0, eP1]
  have r1 : bO.repr w = Finsupp.single 1 1 := by rw [← bO1, Module.Basis.repr_self]
  have r2 : bO.repr (2 : O) = Finsupp.single 0 2 := by
    rw [show (2 : O) = (2 : ℤ) • bO 0 by rw [bO0]; simp, LinearEquiv.map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [r1, r2]
  simp

theorem nw : Algebra.norm ℤ w = 6 := by
  have h := normO 0 1
  have e : ((0:ℤ) : O) + ((1:ℤ) : O) * w = w := by simp
  rw [e] at h; rw [h]; norm_num

theorem n2 : Algebra.norm ℤ (2 : O) = 4 := by
  have h := normO 2 0
  have e : ((2:ℤ) : O) + ((0:ℤ) : O) * w = 2 := by simp
  rw [e] at h; rw [h]; norm_num

theorem nw2 : Algebra.norm ℤ (w + 2 : O) = 12 := by
  have h := normO 2 1
  have e : ((2:ℤ) : O) + ((1:ℤ) : O) * w = w + 2 := by push_cast; ring
  rw [e] at h; rw [h]; norm_num

theorem fa : (BinaryQuadForm.ofIdealBasis (-23) eP).a = 3 := by
  show Algebra.norm ℤ ((eP 0 : PP) : O) / ((Ideal.absNorm PP : ℕ) : ℤ) = 3
  rw [eP0, nw, absP]; norm_num

theorem fb : (BinaryQuadForm.ofIdealBasis (-23) eP).b = 1 := by
  show (Algebra.norm ℤ (((eP 0 : PP) : O) + ((eP 1 : PP) : O)) - Algebra.norm ℤ ((eP 0 : PP) : O)
    - Algebra.norm ℤ ((eP 1 : PP) : O)) / ((Ideal.absNorm PP : ℕ) : ℤ) = 1
  rw [eP0, eP1, nw2, nw, n2, absP]; norm_num

theorem fc : (BinaryQuadForm.ofIdealBasis (-23) eP).c = 2 := by
  show Algebra.norm ℤ ((eP 1 : PP) : O) / ((Ideal.absNorm PP : ℕ) : ℤ) = 2
  rw [eP1, n2, absP]; norm_num

theorem hdisc : (BinaryQuadForm.ofIdealBasis (-23) eP).disc = quadDisc (-23) := by
  rw [BinaryQuadForm.disc, fa, fb, fc, quadDisc, if_pos (by decide)]; norm_num

theorem fI : (BinaryQuadForm.ofIdealBasis (-23) eP).formIdeal (-23) hdisc = QQ := by
  have h1 : (((BinaryQuadForm.ofIdealBasis (-23) eP).a : ℤ) : O) = 3 := by rw [fa]; norm_num
  have h2 : (BinaryQuadForm.ofIdealBasis (-23) eP).betaSub (-23) hdisc = w := by
    apply RingOfIntegers.ext
    show (((BinaryQuadForm.ofIdealBasis (-23) eP).b : K) + quadSqrtD (-23)) / 2 = omg
    rw [fb, quadSqrtD, if_pos (by decide), omg]
    have : (2:K)⁻¹ = algebraMap ℚ K (1/2) := by rw [one_div, map_inv₀, map_ofNat]
    rw [div_eq_mul_inv, this, Int.cast_one]
    ring
  unfold BinaryQuadForm.formIdeal
  rw [h1, h2]; rfl

theorem PQ_eq : PP * QQ = Ideal.span {w} := by
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro x hx y hy
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hx
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hy
    rw [Ideal.mem_span_singleton']
    exact ⟨a * c * (1 - w) + 2 * a * d + 3 * b * c + b * d * w, by
      linear_combination (-(a * c)) * w_sq⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have : w = w * 3 - 2 * w := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mul_mem_mul w_memP three_memQ) (Ideal.mul_mem_mul two_memP w_memQ)

theorem absPP : Ideal.absNorm (PP * PP) = 4 := by
  rw [map_mul, absP]

theorem class_ne : ClassGroup.mk0 (⟨QQ, mem_nonZeroDivisors_iff_ne_zero.mpr Q_ne⟩ : (Ideal O)⁰)
    ≠ ClassGroup.mk0 (⟨PP, mem_nonZeroDivisors_iff_ne_zero.mpr P_ne⟩ : (Ideal O)⁰) := by
  intro h
  set p : (Ideal O)⁰ := ⟨PP, mem_nonZeroDivisors_iff_ne_zero.mpr P_ne⟩
  set q : (Ideal O)⁰ := ⟨QQ, mem_nonZeroDivisors_iff_ne_zero.mpr Q_ne⟩
  have hpq : ClassGroup.mk0 (p * q) = 1 := by
    show ClassGroup.mk0 (⟨PP * QQ, (p * q).2⟩ : (Ideal O)⁰) = 1
    rw [ClassGroup.mk0_eq_one_iff, PQ_eq]
    exact ⟨⟨w, rfl⟩⟩
  have hpp : ClassGroup.mk0 (p * p) = 1 := by
    rw [map_mul] at hpq ⊢
    rw [← h] at hpq ⊢
    exact hpq
  have hprin : (PP * PP).IsPrincipal := by
    have := hpp
    exact (ClassGroup.mk0_eq_one_iff (p * p).2).mp this
  obtain ⟨z, hz⟩ := hprin
  have hz' : PP * PP = Ideal.span {z} := hz
  have hn := absPP
  rw [hz', Ideal.absNorm_span_singleton] at hn
  obtain ⟨s, t, rfl⟩ := decompO z
  rw [normO] at hn
  have hpos : 0 ≤ s ^ 2 + s * t + 6 * t ^ 2 := by nlinarith [sq_nonneg (2 * s + t), sq_nonneg t]
  have h4 : s ^ 2 + s * t + 6 * t ^ 2 = 4 := by omega
  have ht : t = 0 := by
    have : t * t < 1 := by nlinarith [sq_nonneg (2 * s + t)]
    have h1 : t < 1 := by nlinarith
    have h2 : -1 < t := by nlinarith
    omega
  subst ht
  have hs : s * s = 4 := by nlinarith
  have hmem : w * w ∈ PP * PP := Ideal.mul_mem_mul w_memP w_memP
  rw [hz', Ideal.mem_span_singleton', w_sq] at hmem
  obtain ⟨y, hy⟩ := hmem
  obtain ⟨s', t', rfl⟩ := decompO y
  have := uniqueO (s := s' * s) (t := t' * s) (s' := -6) (t' := 1) (by
    push_cast
    linear_combination hy)
  have hs2 : s = 2 ∨ s = -2 := by
    have : (s - 2) * (s + 2) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hs2 with rfl | rfl <;> omega

end ClassNumberFormula.AuxM23

open ClassNumberFormula ClassNumberFormula.AuxM23 in
theorem solution : ¬ (∀ (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (hI : I ≠ 0) (e : Module.Basis (Fin 2) ℤ I)
    (hfdisc : (BinaryQuadForm.ofIdealBasis m e).disc = quadDisc m)
    (hfnz : (BinaryQuadForm.ofIdealBasis m e).formIdeal m hfdisc ≠ 0),
    ClassGroup.mk0 ⟨(BinaryQuadForm.ofIdealBasis m e).formIdeal m hfdisc,
      mem_nonZeroDivisors_iff_ne_zero.mpr hfnz⟩ =
    ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩) := by
  intro H
  have hnz : (BinaryQuadForm.ofIdealBasis (-23) eP).formIdeal (-23) hdisc ≠ 0 := by
    rw [fI]; exact Q_ne
  have h := @H (-23) factM bO PP P_ne eP hdisc hnz
  have hc : ∀ {J J' : Ideal O} (hJ : J ∈ (Ideal O)⁰) (hJ' : J' ∈ (Ideal O)⁰), J = J' →
      ClassGroup.mk0 (⟨J, hJ⟩ : (Ideal O)⁰) = ClassGroup.mk0 (⟨J', hJ'⟩ : (Ideal O)⁰) := by
    intro J J' hJ hJ' hJJ; subst hJJ; rfl
  apply class_ne
  rw [← hc _ (mem_nonZeroDivisors_iff_ne_zero.mpr Q_ne) fI]
  exact h
