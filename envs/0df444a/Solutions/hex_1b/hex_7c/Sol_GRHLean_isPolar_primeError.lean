-- Prove2me | solution 1 for GRHLean.isPolar_primeError
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T13:45:19.167345+00:00
-- url     : https://prove2.me/submissions/d6f8131a-fd6e-426f-92d3-58bb1d266dad

import Mathlib
import Definitions.hex_22.hex_43.Def_GRHLeanT001
import Definitions.hex_37.hex_75.Def_GRHLeanT002

-- vendored from Solutions.Lib.GRHLean.Lib.General.Analysis.ZpowSum
section Solutions_Lib_GRHLean_Lib_General_Analysis_ZpowSum

section
-- module Lib.General.Analysis.ZpowSum
attribute [-instance] _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas (textbook or folklore) of algebraic number theory, commutative algebra and
analysis.

This file: General facts on differents, root discriminants; ramified ideals divide the different.
One-dimensional Sobolev trace inequality, iterated at a cube corner for families. -/

open _root_.Ideal _root_.Set _root_.ENNReal _root_.Fintype _root_.Function _root_.MeasureTheory _root_.Module _root_.NumberField _root_.MeasureTheory.Measure

open scoped _root_.Algebra _root_.Polynomial

variable (K) {L} [Field K] [Field L] [NumberField K] [NumberField L] [IsTotallyComplex K] {x : 𝓞 L}

/-- The number of infinite places of the number field K. -/
noncomputable abbrev numInfPlaces := card (InfinitePlace K)

/-- The degree over ℚ of a totally complex number field is twice its number of infinite places. -/
lemma finrank_eq_two_mul_card_infinitePlace :
  finrank ℚ K = 2 * numInfPlaces K := by simp +arith [← InfinitePlace.sum_mult_eq]


end GRHLean
end

end Solutions_Lib_GRHLean_Lib_General_Analysis_ZpowSum

-- vendored from Solutions.Lib.GRHLean.Lib.Adelic.Adeles.CoprimeValuation
section Solutions_Lib_GRHLean_Lib_Adelic_Adeles_CoprimeValuation

section
-- module Lib.Adelic.Adeles.CoprimeValuation
attribute [-instance] _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

noncomputable section

open _root_.Ideal _root_.IsDedekindDomain _root_.Set _root_.Classical _root_.Filter _root_.IsLocalRing _root_.NumberField _root_.RestrictedProduct _root_.Valued _root_.GRHLean.WithZero _root_.WithZero _root_.WithZeroTopology _root_.Ideal.IsDedekindDomain _root_.IsDedekindDomain.HeightOneSpectrum _root_.UniformSpace.Completion _root_.IsDedekindDomain.HeightOneSpectrum.adicCompletion

/-- The set of finite places of E, that is, nonzero prime ideals of its ring of integers. -/
abbrev FinPlace (E : Type*) [Field E] := HeightOneSpectrum (𝓞 E)

/-- The ring of finite adeles of the number field E. -/
abbrev 𝔸f (E : Type*) [Field E] [NumberField E] := FiniteAdeleRing (𝓞 E) E

variable {E : Type*} [Field E] [NumberField E] (w : FinPlace E) {K L : Type*} [Field K]
  [NumberField K] [Field L] [NumberField L] (f : K →+* L) {w' : FinPlace K} (x : 𝓞 K) (x : K)

instance : Coe E (𝔸f E) := ⟨algebraMap ..⟩

/-- The completion E_w of E at the finite place w. -/
abbrev LocField := w.adicCompletion E

/-- The ring of integers of the completion E_w of E at the finite place w. -/
abbrev LocInt := w.adicCompletionIntegers E

instance : CommSemiring (LocInt w) := CommRing.toCommSemiring

instance : @IsLocalRing (LocInt w) CommRing.toCommSemiring.toSemiring := inferInstance

/-- The absolute norm of the prime ideal w, that is, the order of its residue field. -/
abbrev FinPlace.q := w.1.absNorm

@[simp] lemma FinPlace.one_lt_q : 1 < w.q := HeightOneSpectrum.one_lt_absNorm w

@[simp] lemma FinPlace.q_bounds : 0 < w.q - 1 ∧ w.q ≠ 0 ∧ 1 ≤ w.q ∧ 0 < w.q := by grind [one_lt_q]

instance : MeasurableSpace (LocField w) := borel _

instance : BorelSpace (LocField w) := ⟨rfl⟩

instance : MeasurableSpace (𝔸f E) := borel _

instance : BorelSpace (𝔸f E) := ⟨rfl⟩

/-- The structure of ring with involution on a commutative ring R given by a ring endomorphism
whose square is the identity. -/
abbrev starRingOfInvolution {R} [CommRing R] (star : R →+* R) (star_involutive :
  (⇑star).Involutive) : StarRing R := by refine' { star, .. } <;> grind

@[local simp] lemma v_algebraMap_eq_valuation : v (algebraMap K (LocField w') x) =
  w'.valuation K x := valued_coe ..

lemma mem_LocInt {x} : x ∈ LocInt w' ↔ v x ≤ 1 := .rfl

variable {w : FinPlace K} (x : 𝓞 K)

section

@[local fun_prop] lemma continuous_v : Continuous (v : LocField w → _) :=
    continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective K)

/-- For f: K → L and a finite place w of L, the finite place of K below w: the preimage under f
of the prime ideal w. -/
def FinPlace.comap (w : FinPlace L) : FinPlace K := let := f.toAlgebra; w.under _

variable {u} {w : FinPlace L} (h : w.comap f = u) (x : K) [IsCMField E]

/-- Two continuous maps to a Hausdorff space that agree on the image of a map with dense range
are equal. -/
lemma DenseRange.eq {X Y ι} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {e : ι → X}
  (D : DenseRange e) {f g : X → Y} (h : ∀ a, f (e a) = g (e a) := by aesop) (a : Continuous f := by
  fun_prop) (b : Continuous g := by fun_prop) x : f x = g x := D.induction_on x (isClosed_eq a b) h

/-- For f: K → L and a finite place w of L above u, the continuous ring homomorphism K_u → L_w
extending f. -/
def locMap := let := f.toAlgebra; have := LiesOver.mk congr($h.1).symm
  (equiv L w).symm.toRingHom.comp ((mapRingHom _ (uniformContinuous_algebraMap_liesOver K L
    ..).continuous).comp (equiv K u).toRingHom)

@[fun_prop] lemma continuous_locMap :
    Continuous (locMap f h) := continuous_induced_rng.2 (continuous_map.comp (by fun_prop))

@[simp] lemma locMap_algebraMap : locMap f h (algebraMap K _ x) = algebraMap L _ (f x) := by
  simp [locMap, -mapRingHom_apply]; erw [mapRingHom_coe]; rfl

attribute [irreducible] locMap

lemma exists_v_locMap_eq_pow : ∃ e ≠ 0, ∀ x, v (locMap f h x) = v x ^ e := let := f.toAlgebra
            have := LiesOver.mk congr($h.1).symm
            ⟨_, ramificationIdx'_ne_zero_of_liesOver w.asIdeal u.ne_bot,
              (u.denseRange_algebraMap K).eq (by
                intro a
                simp
                exact (valuation_liesOver L u w a).symm)⟩

@[simp] lemma v_locMap_le_one {x} : v (locMap f h x) ≤ 1 ↔ v x ≤ 1 := by
  grind [exists_v_locMap_eq_pow f h, pow_le_one_iff]

lemma v_locMap_eq_of_isUnit_log (s : ∃ z, IsUnit (v (locMap f h z)).log) x : v (locMap f h x) =
  v x := by cases exists_v_locMap_eq_pow f h; simp_all [Int.isUnit_iff]

lemma v_locMap_eq_of_surjective (s : (⇑f).Surjective) : ∀ x, v (locMap f h x) = v x :=
  v_locMap_eq_of_isUnit_log f h
  (((w.valuation_surjective L).comp s (exp 1)).imp' (algebraMap ..) (by aesop))

lemma tendsto_place_comap_cofinite :
  Tendsto (FinPlace.comap f) cofinite cofinite := let := f.toAlgebra
  .cofinite_of_finite_preimage_singleton (map_ne_bot_of_ne_bot ·.3 |> finite_factors |>.subset
                           fun _ ↦ (· ▸ dvd_iff_le.2 map_comap_le))

/-- For an embedding f: K → L of number fields, the induced ring homomorphism from the finite
adeles of K to those of L; it gives base change and the Galois action. -/
def adeleMap : 𝔸f K →+* 𝔸f L := mapAlongRingHom LocField LocField _ (tendsto_place_comap_cofinite f)
  (fun _ ↦ locMap f rfl) (by simp [MapsTo, mem_LocInt])

variable (K L) in
/-- For an extension of number fields L over K, the inclusion of the finite adeles of K in those
of L. -/
abbrev finAdeleIncl [Algebra K L] := adeleMap (algebraMap K L)

@[fun_prop] lemma continuous_adeleMap : Continuous (adeleMap f) := by apply
  mapAlong_continuous <;> simp [tendsto_place_comap_cofinite, MapsTo, mem_LocInt, continuous_locMap]

@[simp] lemma adeleMap_algebraMap : adeleMap f x = f x := by ext1; apply locMap_algebraMap

instance : StarRing (𝓞 E) :=
  starRingOfInvolution (IsCMField.ringOfIntegersComplexConj E) (by aesop_cat)

@[simp, norm_cast] lemma coe_star_ringOfIntegers (x : 𝓞 E) : star x = star x.val := rfl

@[simp] lemma map_star_complex (φ : E →+* ℂ) x :
    φ (star x) = star (φ x) := IsCMField.complexEmbedding_complexConj ..

instance : InvolutiveStar (FinPlace E) :=
    { star := comap (starRingEnd _) star_involutive.surjective, star_involutive w := by aesop }

variable {u w : FinPlace E} (h : star u = w)

@[simp] lemma mem_star_place {x} : x ∈ (star w).1 ↔ star x ∈ w.1 := .rfl

variable (E) in
/-- The hypothesis on a CM field E, called stably unramified, that E contains a primitive root
of unity of order 5040 = 7!. -/
class StablyUnram [IsCMField E] where exists_primitive_root : ∃ ζ : E, IsPrimitiveRoot ζ 5040

/-- For finite places u, w with ū = w, the homomorphism E_u → E_w of completions induced by
complex conjugation. -/
def conjLoc := locMap (starRingEnd E) (star_eq_iff_star_eq.1 h)

@[simp] lemma v_conjLoc x : v (conjLoc h x) = v x :=
  v_locMap_eq_of_surjective _ _ starRingAut.surjective x

@[simp] lemma valuation_star (w : FinPlace E) x : (star w).valuation E (star x) = w.valuation E
  x := by erw [← v_algebraMap_eq_valuation x, ← v_conjLoc rfl, locMap_algebraMap]; aesop

end

end

end GRHLean
end

end Solutions_Lib_GRHLean_Lib_Adelic_Adeles_CoprimeValuation

-- vendored from Solutions.Lib.GRHLean.Lib.General.NumberTheory.Embeddings
section Solutions_Lib_GRHLean_Lib_General_NumberTheory_Embeddings

section
-- module Lib.General.NumberTheory.Embeddings
attribute [-instance] _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

open _root_.NumberField _root_.Polynomial _root_.NumberField.ComplexEmbedding _root_.NumberField.InfinitePlace _root_.GRHLean.Finset _root_.Finset _root_.NumberField.IsTotallyComplex


variable {E} [Field E] [IsTotallyComplex E]


end GRHLean
end

end Solutions_Lib_GRHLean_Lib_General_NumberTheory_Embeddings

-- vendored from Solutions.Lib.GRHLean.Lib.General.NumberTheory.QuadField
section Solutions_Lib_GRHLean_Lib_General_NumberTheory_QuadField

section
-- module Lib.General.NumberTheory.QuadField
attribute [-instance] _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

noncomputable section

open _root_.NumberField _root_.Complex _root_.Polynomial _root_.NumberField.InfinitePlace _root_.Module _root_.IntermediateField _root_.AddChar


variable {N} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

lemma chiK_eq_legendreSym (n : ℕ) : chiK d n = legendreSym d n := by simp [chiK, legendreSym]

variable (d n : ℕ) [NeZero n] {M : Type} [Field M] [CharZero M] {x y : M}

attribute [local simp] neg_eq_self NeZero.ne NeZero.pos mul_pow RingOfIntegers.ext_iff
attribute [local simp ←] ofReal_pow

/-- The subfield K = ℚ(i√d) of ℂ. -/
def QuadField := ℚ⟮I * √d⟯

namespace QuadField

/-- The generator √−d = i√d of K = ℚ(i√d). -/
@[simps! coe] def sqrtNegD : QuadField d := AdjoinSimple.gen ..

@[local simp] lemma sqrtNegD_sq : sqrtNegD d ^ 2 = -d := by aesop

lemma isIntegral_sqrtNegD : IsIntegral ℚ (I * √d) := .of_pow two_pos (by simp [isIntegral_natCast])

instance : NumberField (QuadField d) where
  to_finiteDimensional := adjoin.finiteDimensional (isIntegral_sqrtNegD d)

variable [h : Fact (d % 4 = 3)]

lemma minpoly_sqrtNegD : X ^ 2 - C (-d : ℚ) = minpoly ℚ (I * √d) :=
  minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime Fact.out
  (sq_nonneg · |>.not_gt <| by simp [·])) (by simp) (by monicity!)

lemma finrank_K : finrank ℚ (QuadField d) = 2 :=
  adjoin.finrank (isIntegral_sqrtNegD d) ▸ minpoly_sqrtNegD d ▸ natDegree_X_pow_sub_C

instance : IsTotallyComplex (QuadField d) := ⟨fun _ ↦ not_isReal_iff_isComplex.1
  (by simpa [← map_pow] using sq_nonneg <| embedding_of_isReal · (sqrtNegD d))⟩

instance : Unique (InfinitePlace (QuadField d)) := ⟨⟨mk (val _).1⟩,
  (Fintype.card_le_one_iff.1 (by grind [finrank_eq_two_mul_card_infinitePlace, finrank_K]) · _)⟩

open _root_.Subalgebra _root_.Int _root_.Algebra _root_.Ideal _root_.NumberField.Ideal _root_.ZMod

instance : IsQuadraticExtension ℚ (QuadField d) := ⟨finrank_K d⟩

instance : IsCMField (QuadField d) := .ofCMExtension ℚ _

@[simp] lemma coe_star_eq_conj (y : QuadField d) : star y = starRingEnd ℂ y :=
  map_star_complex (QuadField d).val y

@[simp] lemma star_sqrtNegD : star (sqrtNegD d) = -sqrtNegD d := by aesop

end QuadField
end

end GRHLean
end

end Solutions_Lib_GRHLean_Lib_General_NumberTheory_QuadField

-- vendored from Solutions.Lib.GRHLean.Lib.General.NumberTheory.QuadFieldSplitting
section Solutions_Lib_GRHLean_Lib_General_NumberTheory_QuadFieldSplitting

section
-- module Lib.General.NumberTheory.QuadFieldSplitting
attribute [-instance] _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic number theory (textbook or folklore).

This file: Primes and residue degrees, Frobenius on quadratic integers, lifting the exponent at 2.
Decomposition of rational primes in Q(√-d) by the Legendre symbol. -/

open _root_.Ideal _root_.FiniteField _root_.Int _root_.NumberField _root_.ZMod _root_.legendreSym _root_.Ideal.Quotient _root_.IsDedekindDomain.HeightOneSpectrum

variable {F} [Field F] [NumberField F] {d p : ℕ} [hp : Fact p.Prime] {R} [CommRing R] [CharP R p]
  [PrimeSevenModEight d] (h2 : p ≠ 2) (φ : 𝓞 (QuadField d) →+* R) (w : FinPlace F)

variable (F p) in
lemma FinPlace.exists_natCast_mem : ∃ w : FinPlace F, ↑p ∈ w.1 :=
  (span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 F).elim
  fun ⟨P, i, ⟨e⟩⟩ ↦ ⟨⟨P, i, (by simp [·, NeZero.ne] at e)⟩, by simpa using e.le⟩

attribute [local instance] Quotient.field

attribute [local instance] ZMod.algebra

variable {q : ℤ} {o s d p : ℕ} [Fact (d % 4 = 3)] [hp : Fact p.Prime] (w : FinPlace (QuadField d))


end GRHLean
end

end Solutions_Lib_GRHLean_Lib_General_NumberTheory_QuadFieldSplitting

-- vendored from Solutions.Lib.GRHLean.Lib.Analytic.Landau.PolarLandau
section Solutions_Lib_GRHLean_Lib_Analytic_Landau_PolarLandau

section
-- module Lib.Analytic.Landau.PolarLandau
attribute [-instance] _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.Set _root_.Filter _root_.MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Nat _root_.Set.Nat _root_.Filter.Nat _root_.Topology _root_.ComplexOrder _root_.AnalyticOnNhd _root_.Real _root_.GRHLean.Calc


variable {N} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/-- For a Dirichlet character χ mod N, a prime d and every integer n, the character `quadTwist` χ d
mod Nd takes at n the value χ(n)·(n/d), where (n/d) is the Legendre symbol. -/
lemma quadTwist_apply (n : ℤ) : quadTwist χ d n = χ n * legendreSym d n :=
  show _ = _ * (chiK d).ringHomComp (algebraMap ..) n by  grind [quadTwist, MulChar.mul_apply,
  changeLevel_eq_cast_of_dvd', apply_eq_zero_iff, IsCoprime.mul_right]

/-- For a Dirichlet character χ mod N and an odd prime d coprime to N, the twist of χ by the
Legendre symbol (·/d), a character mod Nd, is not principal. -/
lemma quadTwist_ne_one (hd : d ≠ 2) (h : N.Coprime d) : quadTwist χ d ≠ 1 :=
  (quadraticChar_exists_neg_one (ZMod.ringChar_zmod_n d ▸ hd)).elim fun a _ e ↦ (chineseRemainder
  h 1 a.val).rec fun n _ ↦ by obtain := quadTwist_apply χ d n, (quadTwist χ d).mul_apply 1 n
                              simp_all [legendreSym, ← ZMod.natCast_eq_natCast_iff, neg_eq_self]

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

lemma integrableOn_laplace_of_abs_le {C} (m : Measurable E) (h : ∀ v ≥ 0, |E v| ≤ C * v.exp) (hs :
  2 < s.re) : IntegrableOn (fun v ↦ E v * ((1 - s) * v).exp) (Ioi 0) := ((integrableOn_exp_mul_Ioi
  (sub_neg.2 hs) 0).const_mul C).mono' (by fun_prop) (ae_restrict_of_forall_mem (by simp) (by
  simp_intro ..; grw [h, mul_assoc, ← Real.exp_add] <;> grind))

/-- Laplace transform of a power: for complex s with re s > 0 and every natural number k, ∫₀^∞
t^k e^{−st} dt = k!/s^{k+1}. -/
lemma laplace_pow (h : (-s).re < 0) k : ∫ t : ℝ in Ioi 0, t ^ k * exp (-s * t) = k ! / s ^ (k + 1)
  := (iteratedDeriv_complexMGF (interior_maximal (@integrableOn_exp_mul_Ioi · · 0) isOpen_Iio h) _ ▸
  EqOn.iteratedDeriv_of_isOpen (@integral_exp_mul_complex_Ioi · · 0) (isOpen_re_lt 0) k h).trans (by
 simp [neg_div, iteratedDeriv_eq_iterate, zpow_sub₀ (h.ne ∘ congr rfl), neg_pow s, pow_succ, field])

lemma entireL_ne_zero (hs : 1 ≤ s.re) : entireL χ s ≠ 0 := by
  rw [entireL]; grind [LFunction_ne_zero_of_one_le_re, LFunctionTrivChar₁_apply_one_ne_zero]

lemma LSeriesHasSum_mul_vonMangoldt (hs : 1 < s.re) :
  LSeriesHasSum (fun n ↦ χ n * Λ n) s (ite (χ = 1) 1 0 / (s - 1) - logDeriv (entireL χ) s) :=
  LSeriesHasSum_iff.2 ⟨χ.LSeriesSummable_twist_vonMangoldt hs, by erw [entireL,
  logDeriv_apply, LSeries_twist_vonMangoldt_eq] <;> grind [LFunction_ne_zero_of_one_le_re, one_re,
  deriv_LFunctionTrivChar₁_apply_of_ne_one, LFunction_eq_LSeries, deriv_LFunction_eq_deriv_LSeries]⟩

lemma tendsto_sub_mul_logDeriv_entireL : (analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0) ∧
  Tendsto (fun z ↦ (z - s) * logDeriv (entireL χ) z) (𝓝[≠] s) (𝓝 (analyticOrderNatAt (entireL χ)
  s + 0)) := have ⟨g, a, b, e⟩ := (analyticAt_entireL ..).analyticOrderAt_ne_top.1 (entireL_ne_zero
    χ le_rfl congr($((analyticOrderAt_eq_top_iff_eq_zero s (by fun_prop)).1 ·) 1))
  ⟨by simp [e.eq_of_nhds, b], .congr' (mem_inf_principal.2 (by
    filter_upwards [e.deriv, e, a.continuousAt.eventually_ne b, a.eventually_analyticAt]
    cases analyticOrderNatAt (entireL χ) s <;> simp +contextual (disch := fun_prop) [logDeriv,
      field]
    grind)) (.const_add _ (.trans_eq (tendsto_inf_left (.mul (.sub_const le_rfl s)
  (a.deriv.div a b).continuousAt)) (by simp)))⟩

/-- Removable singularity: if s ↦ (s − a)Ψ(s), with value 0 at a, is analytic on the disc of
radius ε about z, a ≠ z, and a, σ lie in that disc, then the Taylor series of Ψ at z
converges at σ. -/
lemma summable_taylor_of_removable {Ψ ε} {a z : ℂ} σ (D :
  AnalyticOnNhd ℂ (fun z ↦ (z - a) * Ψ z) (ball z ε)) (u : z ≠ a ∧ a ∈ ball z ε ∧ σ ∈ ball z ε) :
  Summable fun k ↦ (k ! : ℂ)⁻¹ • (σ - z) ^ k • iteratedDeriv k Ψ z := (hasSum_taylorSeries_on_ball
  ((differentiableOn_dslope (isOpen_ball.mem_nhds u.2.1)).2 D.differentiableOn) u.2.2
  ).summable.congr (by erw [(eqOn_dslope_sub_smul ..).iteratedDeriv_of_isOpen isOpen_ne · u.1])

/-- Landau's lemma. Let E satisfy `IsPolar` with residues r, and let β > 0. If re r(x) ≥ 0 for
all real x > β and E(v) ≤ e^{(β−1)v} for large v, then r(ρ) = 0 whenever re ρ > β.

Known result: Landau's lemma on Dirichlet integrals of one sign. -/
lemma IsPolar.landau {r} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β) (hr : ∀ x, β < x → 0 ≤ (r x).re)
    (hw : ∀ᶠ v in atTop, E v ≤ ((β - 1) * v).exp) {ρ} (hρ : β < ρ.re) : r ρ = 0 := by
  obtain ⟨⟨m, C, Φ, M, hC, e, -, h⟩, Y, hY⟩ := h, eventually_atTop.1 hw
  let K := 1 ⊔ |C| * Y.exp ^ 2
  let μ := (volume.restrict (Ioi 0)).withDensity fun v ↦ (K * (β * v).exp - E v * v.exp).toNNReal
  let S := integrableExpSet (-|·|) μ; let Ψ s := K / (s - β) - Φ s
  have e s (u : 2 < s.re) (w : β - s.re < 0) : s.re ∈ S ∧ complexMGF (-|·|) μ s = Ψ s := by
    obtain ⟨i, j⟩ := (@integrableOn_exp_mul_complex_Ioi (β - s) w 0).const_mul K,
      integrableOn_laplace_of_abs_le m hC u
    refine ⟨((integrable_withDensity_iff_integrable_coe_smul (by fun_prop)).2 ((i.sub j).congr ?q)
      ).norm.congr (by simp), (integral_withDensity_eq_integral_smul (by fun_prop) _).trans (
      integral_congr_ae ?q ▸ by simp [integral_sub i j, integral_exp_mul_complex_Ioi, w]; grind)⟩
    filter_upwards [ae_restrict_mem (by simp)] with v u
    rw [coe_toNNReal, abs_of_pos u]
    simp [sub_mul, mul_assoc, ← Complex.exp_add]; rfl
    cases le_total Y v <;> [grw [hY, sub_mul, Real.exp_sub]; grw [le_of_abs_le (hC ..),
      ← one_le_exp]] <;> simp [field, *, u.out.le] <;> bound
  have H ρ u := ((ContinuousWithinAt.tendsto (by fun_prop (disch := aesop))).sub (h ρ
    (hβ.trans u))).congr fun z ↦ (.symm (mul_sub ..) : _ = _ * Ψ z)
  obtain ⟨a, ha⟩ := exists_isLUB (Sᶜ.insert_nonempty β) ⟨2 + β, (by grind [e ⟨·, 0⟩])⟩
  obtain ⟨A, T⟩ := interior_maximal (fun x ↦ (·.not_ge.imp_symm (ha.1 <| .inr ·))) isOpen_Ioi,
    ((hasDerivAt_id' a).ofReal_comp.tendsto_nhdsNE one_ne_zero).mono_left (nhdsGT_le_nhdsNE a)
  obtain ⟨N : Meromorphic Ψ, G⟩ := fun _ ↦ by fun_prop, analyticOnNhd_complexMGF.mono (@A ·.re)
  have I {ρ} hρ := eventuallyEq_iff_sub.2 <| meromorphicOrderAt_eq_top_iff.1 <| ((
   N.meromorphicOn.fun_sub G.meromorphicOn).meromorphicOrderAt_ne_top_of_isPreconnected (x := ρ)
   (convex_halfSpace_re_gt a).isPreconnected hρ (by grind : a < re ⟨a ⊔ β + 3, 0⟩)).mtr <|
   meromorphicOrderAt_eq_top_iff.2 (mem_nhdsWithin.2 ⟨_, isOpen_re_gt (2 + β), by clear hr; grind⟩)
  obtain rfl | p := (ha.1 (.inl rfl)).eq_or_lt
  simpa using tendsto_nhds_unique ((H ρ hρ).congr' (I hρ).mul_left)
    (tendsto_inf_left (.mul (.sub_const le_rfl ρ) (G _ hρ).continuousAt))
  have J := (T.eventually (N a).eventually_analyticAt).mp (mem_inf_of_right
    fun z u B ↦ (B.frequently_eq_iff_eventually_eq (G _ u)).1 (I u).frequently)
  obtain ⟨ε, o, D⟩ := (MeromorphicAt.analyticAt (by fun_prop) (continuousWithinAt_compl_self.1
    ((H a p).trans_eq congr(𝓝 $((ge_of_tendsto ((H a p).comp T) (J.mp (mem_inf_of_right fun z u B ↦
    by simp [B.self_of_nhds, complexMGF_ofReal, mul_nonneg, u.out.le, mgf_nonneg]))).eq_of_not_lt'
    (·.1.not_ge (by simp_all))))))).exists_ball_analyticOnNhd
  obtain ⟨z, J, w, g⟩ := (J.and (Ioo_mem_nhdsGT (by bound : a < ε / 2 + a))).exists
  obtain ⟨⟨σ, n, v⟩, _⟩ := ha.exists_between (max_lt p (sub_left_lt_of_lt_add g)),
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet (A w)
  use n.elim (by order) <| absurd ⟨by fun_prop, (((lintegral_tsum (by fun_prop)).trans (tsum_congr
   fun k ↦ ?_)).trans_lt
    ((summable_taylor_of_removable σ (D.mono (ball_half_subset ↑z ?_)) ?_).mapL reCLM
   ).tsum_ofReal_lt_top).trans_le' <| lintegral_mono fun y ↦ ((NormedSpace.exp_series_hasSum_exp'
   (𝕂 := ℝ) ((σ - z) * -|y|)).mul_right (z * -|y|).exp).tsum_eq.trans ?_ ▸ enorm_tsum_le_tsum_enorm⟩
  rw [EventuallyEq.iteratedDeriv_eq k J, iteratedDeriv_complexMGF]
  simp_rw [← integral_smul, smul_eq_mul, ← ofReal_natCast, mul_pow, mul_assoc]
  rw_mod_cast [← ofReal_integral_norm_eq_lintegral_enorm (by fun_prop)]
  all_goals simp [← mul_pow, ← mul_assoc, ← neg_mul, dist_eq_norm, ← ofReal_sub,
    ← exp_eq_exp_ℝ, ← Real.exp_add]; clear e H; grind


end GRHLean
end

end Solutions_Lib_GRHLean_Lib_Analytic_Landau_PolarLandau

-- vendored from Solutions.Lib.GRHLean.New.Endgame.PrimeError
section Solutions_Lib_GRHLean_New_Endgame_PrimeError

section
-- module New.Endgame.PrimeError
attribute [-instance] _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

noncomputable section

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.GRHLean.Finset _root_.Finset _root_.Filter _root_.MeasureTheory _root_.Nat _root_.Finset.Nat _root_.Filter.Nat _root_.Real _root_.ArithmeticFunction.vonMangoldt


variable (d : ℕ) [Fact d.Prime] (M : ℕ)

lemma lambdaClass_nonneg_and_abs_le ν : 0 ≤ lambdaClass d M ν ∧ |lambdaClass d M ν| ≤ 2 * ν := by
  simp [lambdaClass, chiK, Set.indicator, quadraticCharFun, sub_ite]
  grind [vonMangoldt_nonneg, vonMangoldt_le_log, Real.log_le_self]

lemma abs_lambdaSum_exp_le r v : |lambdaSum d M r (rexp v)| ≤ 2 * rexp v := by
  grw [lambdaSum, abs_div, abs_sum_le_sum_abs, sum_le_card_nsmul _ _ (2 * v.exp ^ r)] <;> simp
    +contextual [abs_div, le_floor_iff, exp_nonneg, mul_le_mul, div_le_of_le_mul₀, field,
    lambdaClass_nonneg_and_abs_le, pow_le_pow_left₀, floor_le]

variable [NeZero M] {d M}

/-- For d ≡ 7 mod 8 prime to M, v ↦ R_M(e^v) is polar (`IsPolar`) with residue at s equal to
∑_ξ (ord_s L̃(ξ) − ord_s L̃(ξ(·/d))) / (φ(M) s(1 − s)), ξ over the characters mod M, L̃ =
`entireL`. -/
lemma isPolar_primeError (hd : d % 8 = 7) (h : M.Coprime d) : IsPolar (primeError d M ·.exp) fun s ↦
    (∑ ξ, (analyticOrderNatAt (@entireL M _ ξ) s - analyticOrderNatAt (entireL (quadTwist ξ d))
  s : ℂ)) / φ M / (s * (1 - s)) := by
  let κ := (logDerivMean d M 1).re
  have A : AnalyticOnNhd ℂ (fun s ↦ logDerivMean d M s / s - κ) {s | 1 ≤ s.re} := fun _ _ ↦ by
    fun_prop (disch := grind [entireL_ne_zero, zero_re]) [logDerivMean, logDeriv]
  refine ⟨by fun_prop [primeError, lambdaSum], |κ| + 5, fun s ↦ (logDerivMean d M s / s - κ) /
    (s - 1), fun _ ↦ by fun_prop [logDerivMean], fun v a ↦ (abs_sub ..).trans ?_, ?q,
  -- real on `(2, ∞)`, hence at `1`
  have := @ext _ 0 (by simp [κ]) ((A.mono (by aesop)
    ).im_ofReal.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici (by simp) (.mono
    (lt_mem_nhds (lt_add_one _)) fun x u ↦ congr(im $((div_eq_iff (by aesop)).1 (?q x u))).trans
    (by norm_cast)) (le_refl (1 : ℝ)))
  ⟨?B, fun ρ _ ↦ have I := (@continuousWithinAt_id _ _ {ρ}ᶜ ρ).sub_const
    if e : 1 = ρ then e ▸ .trans_eq (tendsto_inf_left (?B 1 (by simp)).continuousAt) (by simp) else
    by convert ((((((tendsto_finsetSum ⊤ fun ξ _ ↦ (tendsto_sub_mul_logDeriv_entireL (@quadTwist M ξ
      d _)).2.sub (tendsto_sub_mul_logDeriv_entireL ξ).2).sub (I ρ)).div_const (φ M)).div
      (I 0) ?_).sub ((I ρ).mul_const ↑κ)).div
      (I 1) ?_) using 2 <;> simp [logDerivMean, ← mul_sum] <;> grind [zero_re]⟩⟩
  grw [abs_sub, v.log_exp, ← @NeZero.one_le (φ _), add_mul,
    ← le_mul_of_one_le_right] <;> grind [add_one_le_exp, abs_lambdaSum_exp_le]
  intro s u
  have L := @laplace_pow (s - 1) (by simp [u.trans'])
  have e r : (s + r - 1) * ∫ v in _, lambdaSum d M r (rexp v) * (v - s * v).exp = _ := .trans (by
    congr 1; convert integral_comp_exp_Ioi _ 0 <;> simp [lambdaSum, field, cpow_add, cpow_neg,
      le_of_lt,
    Complex.exp_sub, cpow_def _ s, Complex.log_exp, mul_comm s, pi_pos]) ((@LSeries_eq_mul_integral'
    _ (1 + r) (by bound) _ (by simp; bound) (.of_bound 2 (.mono (Ioi_mem_atTop 0) fun n _ ↦ by
    simpa [lambdaSum, *, div_le_iff₀, abs_div, rpow_add, field, lambdaClass_nonneg_and_abs_le,
      Real.exp_log, abs_of_nonneg] using abs_lambdaSum_exp_le d M r (.log n)))).symm.trans
    (((LSeriesHasSum.sum (S := ⊤) fun ξ _ ↦ (@LSeriesHasSum_mul_vonMangoldt M ξ _ s (by bound)).sub
    (LSeriesHasSum_mul_vonMangoldt (quadTwist ξ d) (by bound))).div_const (φ M)).congr_fun
    fun n ↦ by by_cases n = 0 <;> simp [*, cpow_sub, field, cpow_add, lambdaClass,
    chiK_eq_legendreSym, residueClass_apply, mod_cast (quadTwist_apply · d n), ← sum_mul]).tsum_eq)
  obtain := L 0, L 1, Integrable.of_integral_ne_zero ((L 0).trans_ne (by aesop)),
    Integrable.of_integral_ne_zero ((L 1).trans_ne (by aesop)),
    fun r ↦ integrableOn_laplace_of_abs_le
    (by fun_prop [lambdaSum]) (fun v _ ↦ abs_lambdaSum_exp_le d M r _) u
  simp [primeError, κ, IntegrableOn, sub_mul, div_eq_inv_mul, logDerivMean, mul_assoc,
    quadTwist_ne_one _ d (by lia) h] at *
  simp (disch := fun_prop) [integral_sub, *]
  linear_combination (norm := field (disch := grind [zero_re, one_re])) e 1 / s - e 0 / (s - 1)
  grind [ofReal_one]

end

end GRHLean
end

end Solutions_Lib_GRHLean_New_Endgame_PrimeError

/-!
`GRHLean.isPolar_primeError`, ported from Anthropic's `lsernau/grh-lean` (compact edition,
commit 72fead1, `grh-compact/src/New/Endgame/PrimeError.lean#L69`, Apache-2.0; the proof is
Levent Alpöge's, with Claude).
-/

set_option maxHeartbeats 4000000 in
set_option maxSynthPendingDepth 3 in
open GRHLean ArithmeticFunction DirichletCharacter Complex Finset Filter Nat in
theorem solution {d : ℕ} [Fact d.Prime] {M : ℕ} [NeZero M] (hd : d % 8 = 7) (h : M.Coprime d) :
    IsPolar (primeError d M ·.exp) fun s ↦
      (∑ ξ, (analyticOrderNatAt (@entireL M _ ξ) s - analyticOrderNatAt (entireL (quadTwist ξ d))
        s : ℂ)) / φ M / (s * (1 - s)) :=
  GRHLean.isPolar_primeError hd h
