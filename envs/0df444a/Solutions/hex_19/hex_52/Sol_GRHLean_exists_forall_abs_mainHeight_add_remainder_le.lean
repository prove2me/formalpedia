-- Prove2me | solution 1 for GRHLean.exists_forall_abs_mainHeight_add_remainder_le
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T07:55:01.366231+00:00
-- url     : https://prove2.me/submissions/b789f566-e323-426b-b009-ed218a9f5ef2

import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Tactic
import Definitions.hex_de.hex_ad.Def_GRHLeanT007

/-! The elementary upper bound needed here only concerns the logarithm of the
root discriminant. An embedding into a cyclotomic field supplies it directly. -/
namespace GRHStarred

open NumberField Real

theorem abs_log_rootDiscr_le_conductor_sq (K L : Type*) [Field K] [Field L]
    [NumberField K] [NumberField L] (emb : K →ₐ[ℚ] L) (n : ℕ) [NeZero n]
    [IsCyclotomicExtension {n} ℚ L] : |log (rootDiscr K)| ≤ (n : ℝ)^2 := by
  let : Algebra K L := emb.toRingHom.toAlgebra
  have hdisc : (discr K).natAbs ≤ n ^ n.totient := calc
    _ ≤ (discr L).natAbs := Int.natAbs_le_of_dvd_ne_zero (discr_dvd_discr K L) (discr_ne_zero L)
    _ ≤ _ := by rw [IsCyclotomicExtension.Rat.natAbs_discr n L]; exact Nat.div_le_self _ _
  have hk : (1 : ℕ) ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hk' : (1 : ℝ) ≤ ((|discr K| : ℤ) : ℝ) := by
    simpa only [Nat.cast_natAbs, Nat.cast_one] using (Nat.cast_le (α := ℝ)).2 hk
  have hle : ((|discr K| : ℤ) : ℝ) ≤ (n : ℝ) ^ n.totient := by
    simpa only [Nat.cast_natAbs, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).2 hdisc
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  have ha := Real.log_nonneg hk'
  rw [rootDiscr_def, Real.log_rpow (zero_lt_one.trans_le hk'), abs_of_nonneg (mul_nonneg (by positivity) ha)]
  calc
    _ ≤ Real.log ((|discr K| : ℤ) : ℝ) := mul_le_of_le_one_left ha (inv_le_one_of_one_le₀ hd)
    _ ≤ log ((n : ℝ) ^ n.totient) := Real.log_le_log (zero_lt_one.trans_le hk') hle
    _ = n.totient * log n := Real.log_pow ..
    _ ≤ (n : ℝ) * n := mul_le_mul (by exact_mod_cast Nat.totient_le n) (Real.log_le_self hn.le)
      (Real.log_nonneg (by exact_mod_cast NeZero.one_le)) hn.le
    _ = _ := (sq _).symm

end GRHStarred

/-! Definitions from New.Data.Different, New.Data.AdmissibleData and
New.Endgame.ShortAndEnough at Alpöge–Claude revision 72fead1.
They extend the actual Prove2Me parameter and data records. -/
namespace GRHLean
noncomputable section
open Real NumberField
namespace Parameters
def bigOmega (P : Parameters) (s : ℕ) : ℝ :=
  (chowlaSelbergConst P.d).exp * (2 * Real.pi / rootDiscr (P.E s))
end Parameters
namespace Data
variable {P : Parameters} {κ : ℝ} (D : Data P κ)
def k := D.r + 1 - D.m
def h₂ := D.r ^ 8
def h := 2 * D.h₂
def w (j : ℕ) (σ : D.Φ) := (if σ ∈ D.thick then D.b₁ else D.b₂) + j * D.h + D.h₂
def gProd := D.g 0 * D.g 1
def jetSize (j : ℕ) := log (Nat.factorial j) - j * (P.bigOmega D.s / D.gProd).log
def dirCost := ∑ σ, (D.jetSize (D.w 0 σ) - D.primeSum (D.nominalWeight σ) σ)
def mainHeight := D.m * D.k * D.dirCost
end Data
end
end GRHLean

/-! Parameter and magnitude lemmas from the public Alpöge–Claude GRHLean port.
This selection contains proofs from Prove2Me submission a763d975-16a5-455e-9dd7-bc8d3c5db7cf,
sections New.Data.Different and New.Data.Magnitudes. The open starred theorem is unused.
Upstream grh-compact by Alpöge–Claude, revision 72fead102f663d5c7a407964a13dc0cf9d977207. -/

section
-- module Solutions.GRHLean.New.Data.Different
attribute [-instance] _root_.GRHLean.Data.hasLogBound_add _root_.GRHLean.Data.hasLogBound_mul _root_.GRHLean.Data.hasLogBound_natCast _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.Data.instHasLogBoundCastRealCeilIteEqBoolTrueOfHasLogUpperHAddAbsOfNat _root_.GRHLean.Data.instHasLogBoundCastRealHAddNat _root_.GRHLean.Data.instHasLogBoundCastRealHMulNat _root_.GRHLean.Data.instHasLogBoundCastRealHPowNat _root_.GRHLean.Data.instHasLogBoundExp _root_.GRHLean.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHLean.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHLean.Data.instHasLogBoundHPowRealNatOfNatS _root_.GRHLean.Data.instHasLogBoundLogBLog _root_.GRHLean.Data.instHasLogBoundLogX₁Log _root_.GRHLean.Data.instHasLogBoundOfNatReal _root_.GRHLean.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHLean.Data.instHasLogBoundPiIteRealEqBoolTrueOfNat _root_.GRHLean.Data.instHasLogBoundSqrtHDivRealOfNat _root_.GRHLean.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHLean.Data.instHasLogUpperAbsReal _root_.GRHLean.Data.instHasLogUpperCastRealSLogLogX₁ _root_.GRHLean.Data.instHasLogUpperInvRealNegOfHasLogLower _root_.GRHLean.Data.instHasLogUpperLogHMulRealOfHAddAbs _root_.GRHLean.Data.instHasLogUpperLogHPowRealNatOfHMulCast _root_.GRHLean.Data.instHasLogUpperLogLogB _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.Parameters.coe_galOfPlaceInt _root_.GRHLean.Parameters.frobElem _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: dictionaries between two encodings of the same objects.

This file: Parameters N₀, d; fields K, E; infinite places as a group; CM type. Dictionary between
places, Galois elements and residue classes; counts of all infinite places of E and of those
congruent to 1 modulo N₀. Permutation of infinite
places of E by an automorphism of ℂ over K. Roots of unity of K(ζ) are powers of ζ; the norm to K.
Different of K(ζ) over K and ℚ, monogenicity, imaginary generator, its size. -/

noncomputable section

section

open _root_.NumberField _root_.Polynomial _root_.IsCyclotomicExtension _root_.jacobiSym _root_.NumberField.InfinitePlace _root_.GRHLean.IsAlgClosed _root_.IsAlgClosed _root_.Polynomial.cyclotomic
  _root_.NeZero _root_.IsMulCommutative

namespace Parameters

variable (P : Parameters) (s) {p : ℕ}

attribute [local grind] _root_.GRHLean.Parameters
attribute [local grind! .] _root_.GRHLean.Parameters.instHeegD
lemma lt_d : 64 < P.d := by grind [→ dvd_trans]

end Parameters

open _root_.GRHLean.Finset _root_.Finset _root_.Fintype _root_.IsCoprime _root_.ZMod

attribute [local grind] _root_.GRHLean.Parameters
/-- For a prime p dividing N, the cyclotomic polynomials over any commutative ring satisfy
Φ_N(X^{p^k}) = Φ_{Np^k}(X). -/
lemma Parameters.expand_pow_cyclotomic {p N} (h : p.Prime) (e : p ∣ N) k R [CommRing R] :
    expand R (p ^ k) (cyclotomic N R) = cyclotomic (N * p ^ k) R := by
  induction k <;> simp [*, pow_succ', expand_mul, e.mul_right]; ring

variable {P : Parameters} {s} {ν : ℤ}

lemma Parameters.expand_towerDeg_cyclotomic : expand ℂ (towerDeg s) (cyclotomic P.N₀ ℂ) =
  cyclotomic (P.N₁ s) ℂ := by erw [expand_mul, expand_pow_cyclotomic,
  expand_pow_cyclotomic] <;> norm_num <;> grind [Parameters, towerDeg]

/-- The number of infinite places of E is 3^c 2^s φ(N₀), where 3^c 2^s = `towerDeg` s and φ is
Euler's totient function. -/
lemma Parameters.card_infinitePlace_E s : numInfPlaces (P.E s) =
  towerDeg s * P.N₀.totient := by simp [mul_comm, card_congr (placeMulEquiv ..).1,
  ← natDegree_cyclotomic _ ℂ, ← expand_towerDeg_cyclotomic, natDegree_expand]

end
end
end GRHLean
end

section
-- module Solutions.GRHLean.New.Data.Magnitudes
attribute [-instance] _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi
attribute [-simp] _root_.GRHLean.IsClassFunction _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.norm_fromBlocks _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: size bookkeeping for the data of this proof.

This file: Logarithmic size calculus (upper and lower exponent bounds) for the parameters of the
data. -/

noncomputable section

open _root_.Real _root_.Set _root_.GRHLean.Finset _root_.Finset _root_.Set.Finset _root_.Nat _root_.Set.Nat _root_.Finset.Nat _root_.NeZero

namespace Data

variable {P} {κ : ℝ} (D : Data P κ) {F G l l' c : ℝ} {A B : ℕ} {u}

attribute [local grind!] HasLogBound NeZero exp_pos exp_log exp_zero add_one_le_exp inv_anti₀
  one_le_cast ceil_lt_add_one le_ceil ceil_eq_zero s_le log_mul

lemma placeClass_of_thick : ∀ σ ∈ D.thick, P.placeClass ⟨_, rfl⟩ σ = -1 :=
  D.thick_eq_neg_one_mod _ ⟨_, rfl⟩

lemma HasLogBound.pos [D.HasLogLower F l] : 0 < F := by grind

section

variable {D} [HasLogBound D u F l] [HasLogBound D u G l']

lemma HasLogBound.of_mem_Icc {l} (G H := F) [D.HasLogLower G l] [D.HasLogUpper H l'] (e :
  F ∈ Icc G H := by simp) (a : ite u (l' ≤ c)
  (c ≤ l) := by cases u <;> grind [D.scale, D.c_ge]) : HasLogBound D u F c := by grind [=_ exp_le_exp]

variable [D.HasLogUpper F l]

variable (D) [D.HasLogUpper A l] [D.HasLogLower G l'] [D.HasLogLower B l']
  (e : l < l' := by clear_aux_decl; clear * - D; (repeat clear ‹_›); grind (splits := 99) [D.scale, D.c_ge])

lemma hasLogUpper_of_le : B ≤ A → D.HasLogUpper B l := by grind [cast_le]

lemma hasLogLower_of_le : G ≤ F → D.HasLogLower F l' := by grind

include D e

protected lemma lt_of_hasLogBound : F < G := by grind [=_ exp_lt_exp]

/-- If |F| ≤ exp l, exp l' ≤ G and l < l', then F ≤ G. The exponents are found by instance search,
and l < l' is by default proved from the scale conditions of the data. -/
protected lemma le_of_hasLogBound : F ≤ G := (D.lt_of_hasLogBound e).le

end

instance instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue : HasLogBound D u D.m (D.logX / 2 + ite u 2 0) := .of_mem_Icc _ _ D.m_mem

instance instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue : HasLogBound D u D.r (5 * D.logX + ite u 3 0) := .of_mem_Icc _ _ D.r_mem

instance instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue : HasLogBound D u D.t (5 * D.logX + ite u 8 0) := t.eq_1 D ▸ .of_mem_Icc

instance instHasLogBoundCastRealTowerDegSHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB : HasLogBound D u (towerDeg D.s) (11 * D.logX + ite u (D.logB.log / 5) 0) := by
  have := D.hasLogUpper_of_le (pow_log_le_add_one 3 D.s); rw [towerDeg, pow_add]; exact .of_mem_Icc

/-- `x¹¹ ≤ f ≤ e^c x¹¹ (log b)^{1/5}`. -/
@[instance] theorem hasLogBound_f : HasLogBound D u D.f (11 * D.logX + ite u (D.logB.log / 5 + κ) 0) :=
  f.eq_1 D ▸ P.card_infinitePlace_E _ ▸ .of_mem_Icc

instance instHasLogUpperCastRealCardΦOfF {S : Finset D.Φ} [D.HasLogUpper D.f l] : D.HasLogUpper #S l :=
  D.hasLogUpper_of_le (card_le_univ _)

instance instHasLogBoundCastRealGHMulIteEqBoolTrueOfNatLogB (i) : HasLogBound D u (D.g i) (ite u 11 10 * D.logB) := .of_mem_Icc _ _ (g_mem ..)

/-- If the real number F satisfies exp(l) ≤ F for some real l, so that F > 0, then the rounded
value N₁⌈F/N₁⌉ (`Data.roundUp`) lies in the closed interval [F, F + N₁]. -/
lemma roundUp_mem_Icc [D.HasLogLower F l] : ↑(D.roundUp F) ∈ Icc F (F + D.N₁) := by
  simp [roundUp]; grw [ceil_lt_add_one (HasLogBound.pos D).le, ← le_ceil]
  simp [mul_add, mul_div_cancel₀, ne]

instance instHasLogBoundCastRealAHAddLogBLogXIteEqBoolTrueOfNat : HasLogBound D u D.a (D.logB + D.logX + ite u 1 0) := .of_mem_Icc _ _ D.roundUp_mem_Icc

instance instHasLogBoundCastRealB₁HAddLogBIteEqBoolTrueOfNatNeg : HasLogBound D u D.b₁ (D.logB + ite u 2 (-2)) := .of_mem_Icc _ _ D.roundUp_mem_Icc

instance instHasLogBoundCastRealB₂HAddHSubLogBLogX₁LogXIteEqBoolTrueOfNat : HasLogBound D u D.b₂ (D.logB - D.logX₁ + D.logX + ite u 2 0) :=
  .of_mem_Icc _ _ D.roundUp_mem_Icc

attribute [grind] t

end Data
end

end GRHLean
end

/-! Size estimates for the genuine mission data. The logarithmic arithmetic
and prime-sum bound are adapted from the compact source's New.Data.Magnitudes,
New.Data.Weights and New.Endgame.ShortAndEnough. -/
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
namespace GRHLean
noncomputable section
open _root_.Real _root_.Finset _root_.Set _root_.NeZero

section
open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter
lemma lambdaClass_nonneg_and_abs_le (d : ℕ) [Fact d.Prime] (M ν : ℕ) :
    0 ≤ lambdaClass d M ν ∧ |lambdaClass d M ν| ≤ 2 * ν := by
  simp [lambdaClass, chiK, Set.indicator, quadraticCharFun, sub_ite]
  grind [vonMangoldt_nonneg, vonMangoldt_le_log, Real.log_le_self]
end

namespace Data
variable {P : Parameters} {κ : ℝ} (D : Data P κ) {F G l l' : ℝ}
attribute [local grind!] HasLogBound NeZero exp_pos exp_log exp_zero add_one_le_exp inv_anti₀
  Nat.one_le_cast Nat.ceil_lt_add_one Nat.le_ceil Nat.ceil_eq_zero s_le log_mul

lemma hasLogUpper_of_abs_le [h : D.HasLogUpper F l] (hle : |G| ≤ F) : D.HasLogUpper G l := by grind
lemma hasLogUpper_of_le_of_nonneg [h : D.HasLogUpper F l] (hle : G ≤ F)
    (hG : 0 ≤ G := by positivity) : D.HasLogUpper G l := by grind

instance star_sub [D.HasLogUpper F l] [D.HasLogUpper G l'] :
    D.HasLogUpper (F - G) (max l l' + 1) :=
  D.hasLogUpper_of_abs_le (abs_sub ..)

instance (priority := low) star_log [D.HasLogUpper F l] [D.HasLogLower F l'] :
    D.HasLogUpper F.log (max (99 + D.logB.log) (max l (-l') - 99 * D.logB) + 1) :=
  D.hasLogUpper_of_abs_le (F := 99 * D.logB + exp _) (by grind [exp_le_exp])

instance star_sum {ι : Type*} {S : Finset ι} {v : ι → ℝ} [D.HasLogUpper (#S : ℝ) l]
    [g : ∀ y, D.HasLogUpper (v y) l'] :
    D.HasLogUpper (∑ y ∈ S, v y) (l + l') :=
  D.hasLogUpper_of_abs_le (by simpa using norm_sum_le_of_le S (f := v) fun y _ ↦ (g y).1)

instance star_log_factorial {A : ℕ} [D.HasLogUpper ((A : ℝ) * log A) l] :
    D.HasLogUpper (log (Nat.factorial A)) l :=
  D.hasLogUpper_of_le_of_nonneg (by grw [Nat.factorial_le_pow, Nat.cast_pow])

instance star_k [D.HasLogUpper (↑(D.r + 1) : ℝ) l] : D.HasLogUpper (D.k : ℝ) l :=
  D.hasLogUpper_of_le (A := D.r + 1) (Nat.sub_le _ _)

instance star_w_upper (σ : D.Φ) [D.HasLogUpper (↑(D.b₁ + D.b₂ + D.r ^ 8) : ℝ) l] :
    D.HasLogUpper (D.w 0 σ : ℝ) l :=
  D.hasLogUpper_of_le (A := D.b₁ + D.b₂ + D.r ^ 8) (by
    simp only [w, h₂, zero_mul, add_zero]; split <;> omega)

instance star_w_lower (σ : D.Φ) : D.HasLogLower (D.w 0 σ : ℝ) 0 := by
  have hr : 0 < D.r := by obtain ⟨e, he⟩ := D.r_pow; rw [he]; positivity
  have hh : 1 ≤ D.r ^ 8 := pow_pos hr _
  refine ⟨?_⟩
  change exp 0 ≤ (D.w 0 σ : ℝ)
  rw [Real.exp_zero]
  exact_mod_cast (show 1 ≤ D.w 0 σ by simp only [w, h₂, zero_mul, add_zero]; omega)

lemma star_nominal_mem (σ : D.Φ) :
    D.nominalWeight σ ∈ Set.Icc (D.a / D.x₁) (D.a / D.x) := by
  simp [nominalWeight, Set.mem_Icc]; split <;> simp_all <;> use D.le_of_hasLogBound
instance star_nominal (u : Bool) (σ : D.Φ) :
    HasLogBound D u (D.nominalWeight σ) (D.logB + ite u 1 (-D.logX₁)) :=
  .of_mem_Icc _ _ (star_nominal_mem ..)

@[simp] lemma nominalWeight_nonneg (σ : D.Φ) : 0 ≤ D.nominalWeight σ := (HasLogBound.pos D).le

instance star_primeSum {σ : D.Φ} {y : ℝ} [h : D.HasLogUpper (D.a * (2 * y)) l] :
    D.HasLogUpper (D.primeSum y σ) l :=
  ⟨h.1.trans' (by grw [primeSum, abs_sum_le_sum_abs, sum_le_card_nsmul _ _ |2 * y|] <;>
    simp [posPart, abs_of_nonneg]; grw [(lambdaClass_nonneg_and_abs_le ..).2,
    ← nominalWeight_nonneg, le_abs_self y]; simp_all [field])⟩

lemma log_omega_div_gProd (D : Data P κ) :
    log (P.bigOmega D.s / (D.gProd : ℝ)) =
    chowlaSelbergConst P.d + log (2 * π) - log (NumberField.rootDiscr (P.E D.s)) - log (D.gProd : ℝ) := by
  have hr : 0 < NumberField.rootDiscr (P.E D.s) := by
    rw [NumberField.rootDiscr_def]; apply Real.rpow_pos_of_pos
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero _)
  have hg : (D.gProd : ℝ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (D.g_prime 0).ne_zero (D.g_prime 1).ne_zero
  have hp : (2 : ℝ) * π ≠ 0 := by positivity
  rw [Parameters.bigOmega, Real.log_div (mul_ne_zero (Real.exp_pos _).ne' (div_ne_zero hp hr.ne')) hg,
    Real.log_mul (Real.exp_pos _).ne' (div_ne_zero hp hr.ne'), Real.log_exp, Real.log_div hp hr.ne']
  ring
end Data
end
end GRHLean

/-! The crude bound in New.Endgame.ShortAndEnough, adapted to the explicit
parameter κ in Prove2Me. The fixed Chowla–Selberg constant determines a
single threshold for all admissible data. -/
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
namespace GRHLean
open _root_.Real _root_.Finset
namespace Data

private theorem weakenUpper {P : Parameters} {κ F l L : ℝ} (D : Data P κ)
    [h : D.HasLogUpper F l] (hle : l ≤ L) : D.HasLogUpper F L :=
  ⟨h.out.trans (Real.exp_le_exp.mpr hle)⟩

theorem abs_mainHeight_add_remainder_le {P : Parameters} {κ : ℝ} (D : Data P κ)
    (hκ : |chowlaSelbergConst P.d| ≤ κ) :
    |D.mainHeight| + D.m * |D.remainder| ≤ D.b ^ 2 * D.x ^ 99 := by
  have hCS : D.HasLogUpper (chowlaSelbergConst P.d) D.logB.log := D.hasLogUpper_of_abs_le hκ
  have hN : D.HasLogUpper (P.N₀ : ℝ) D.logB.log := D.hasLogUpper_of_le_of_nonneg D.c_ge.2.1
  have hd : D.HasLogUpper (P.d : ℝ) D.logB.log := D.hasLogUpper_of_le_of_nonneg D.c_ge.2.2.1
  let : NeZero (D.N₁ * P.d) := ⟨Nat.mul_ne_zero (NeZero.ne _) P.d_prime.ne_zero⟩
  have hrd := GRHStarred.abs_log_rootDiscr_le_conductor_sq (P.E D.s) (cycloField (D.N₁ * P.d))
    (@Parameters.toCycloField P D.s) (D.N₁ * P.d)
  have := D.hasLogUpper_of_abs_le hrd
  have perPlace (σ : D.Φ) :
      D.HasLogUpper (D.jetSize (D.w 0 σ) - D.primeSum (D.nominalWeight σ) σ)
        (2 * D.logB + 2 * D.logX) := by
    simp only [jetSize, log_omega_div_gProd]
    simp only [gProd, Nat.cast_mul]
    apply weakenUpper D
    clear * - D
    have hs := D.scale
    have hk := D.c_ge
    norm_num
    grind (splits := 200)
  have hcost : D.HasLogUpper D.dirCost _ :=
    D.star_sum (S := Finset.univ) (g := perPlace)
  simp only [mainHeight, remainder, mainAsk]
  exact D.le_of_hasLogBound

end Data

theorem starredUniformHeightAux (P : Parameters) :
    ∃ c₀ : ℝ, ∀ κ, c₀ ≤ κ → ∀ D : Data P κ,
      |D.mainHeight| + D.m * |D.remainder| ≤ D.b ^ 2 * D.x ^ 99 :=
  ⟨|chowlaSelbergConst P.d|, fun _ hκ D ↦ D.abs_mainHeight_add_remainder_le hκ⟩

end GRHLean

noncomputable section
open scoped Classical

theorem solution (P : GRHLean.Parameters) :
    ∃ c₀ : ℝ, ∀ κ, c₀ ≤ κ → ∀ D : GRHLean.Data P κ,
      let Ω := (GRHLean.chowlaSelbergConst P.d).exp *
        (2 * Real.pi / NumberField.rootDiscr (P.E D.s))
      let k := D.r + 1 - D.m
      let w (j : ℕ) (σ : D.Φ) :=
        (if σ ∈ D.thick then D.b₁ else D.b₂) + j * (2 * D.r ^ 8) + D.r ^ 8
      let jet (j : ℕ) := Real.log j.factorial -
        j * Real.log (Ω / ((D.g 0 * D.g 1 : ℕ) : ℝ))
      let cost := ∑ σ : D.Φ, (jet (w 0 σ) - D.primeSum (D.nominalWeight σ) σ)
      let mainHeight := D.m * k * cost
      |mainHeight| + D.m * |D.remainder| ≤ D.b ^ 2 * D.x ^ 99 :=
  GRHLean.starredUniformHeightAux P

#print axioms solution
end
