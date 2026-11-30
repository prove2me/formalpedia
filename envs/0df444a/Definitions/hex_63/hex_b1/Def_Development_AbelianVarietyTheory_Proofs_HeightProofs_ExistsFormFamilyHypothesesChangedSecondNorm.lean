-- Prove2me | Definitions.hex_63.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFormFamilyHypothesesChangedSecondNorm
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFormFamilyHypothesesChangedSecondNorm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:39:28.016127+00:00
-- url     : https://prove2.me/theorems/63b1cc27-7178-5bd1-9c27-ca381c7e0c28
-- title:
--   Exists Form Family Hypotheses Changed Second Norm
-- statement:
--   Definitions and structural lemmas for Exists Form Family Hypotheses Changed Second Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsFormFamilyHypothesesChangedSecondNorm.lean

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin GlobalTheory.RunIn GlobalTheory.FinalJoin
namespace GlobalTheory.NormMove
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (n : SecNorm B) {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
abbrev xT (X : PJ D B P j) : PJ D n.base P j := PJ.tol2NormAlt n.N n.h0 n.h1 n.h2 n.h3 n.h4 X
abbrev sT (S : Scal B) : Scal n.base := scalarsWithNorm n.N n.h0 n.h1 n.h2 n.h3 n.h4 S
def gT (G : GlobalFamilyData X ka wL wF) : GlobalFamilyData (xT n X) ka wL wF where
  N := G.N
  w := G.w
  del := G.del
  th' := G.th'
  rz := G.rz
  alz := G.alz
  th0 := G.th0
  zc := G.zc
  rq := G.rq
  th := G.th
  iet := G.iet
  et := G.et
  mx := G.mx
section Structural
set_option linter.auxLemma false in
set_option allowUnsafeReducibility true in
attribute [local irreducible]
  _root_.NumberField.RingOfIntegers _root_.CommRing.toCommSemiring _root_.NumberField.instCommRingRingOfIntegers _root_.AddCommGroup.toAddCommMonoid
  _root_.Submodule.span _root_.Set.range _root_.Submodule.map _root_.RingHom.id
  _root_.Semiring.toNonAssocSemiring _root_.instHSMul _root_.LinearMap.instSMul _root_.DistribMulAction.toDistribSMul
  _root_.CommRing.toCommMonoid _root_.LinearMap.id _root_.SetLike.instMembership _root_.Submodule.setLike
  _root_.Real.instLE _root_.Real.log _root_.Nat.cast _root_.Real.instNatCast
  _root_.instHMul _root_.Real.instMul _root_.instHSub _root_.Real.instSub
  Formalism.MainNotions.WeightFamilies.Wt.size _root_.One.toOfNat1 _root_.Real.instOne _root_.Semifield.toDivisionSemiring
  _root_.Field.toSemifield _root_.Complex.instSemiring _root_.instHDiv _root_.Real.instDivInvMonoid
  _root_.Finset.sum _root_.Real.instAddCommMonoid _root_.Finset.univ _root_.NumberField.Embeddings.instFintypeRingHom
  _root_.Complex.instField _root_.Fintype.card _root_.instHPow _root_.NPow.toPow
  _root_.Ring.toAddGroupWithOne _root_.instMulNat _root_.instOfNatNat _root_.Fin.instOfNat
  Formalism.BasicNotions.Ranks.f Formalism.BasicNotions.Ranks.r _root_.instLTNat Formalism.MainNotions.Gaps.EtaleWeightGaps.etWt
  _root_.Zero.toOfNat0 _root_.SubNegZeroMonoid.toNegZeroClass _root_.SubtractionMonoid.toSubNegZeroMonoid _root_.AddCommGroup.toDivisionAddCommMonoid
  _root_.instDistribOfSemiring _root_.Algebra.toModule _root_.LinearMap.instFunLike _root_.instMulZeroClassOfSemiring
  Formalism.MainNotions.WeightFamilies.PPv _root_.instHAdd _root_.Real.instAdd _root_.Set.instMembership
  _root_.Set.instInsert _root_.Set.instSingletonSet _root_.instOfNatAtLeastTwo Formalism.BasicNotions.Scale.L
  _root_.Real.instMax _root_.Module.finrank _root_.Rat.semiring _root_.Rat.commSemiring
  _root_.DivisionRing.toRatAlgebra _root_.Field.toDivisionRing _root_.abs _root_.Real.lattice
  _root_.Real.instAddGroup _root_.Int.cast _root_.Real.instIntCast _root_.NumberField.discr
  _root_.IntermediateField.toField _root_.Rat.instField
  _root_.IntermediateField.module' _root_.instSMulOfMul _root_.Rat.instMul Formalism.MainNotions.WeightAlgebra.lamStar
  Formalism.MainNotions.WeightAlgebra.Zb Formalism.MainNotions.Gaps.EtaleWeightGaps.PageGq Formalism.MainNotions.Gaps.EtaleWeightGaps.ShareRd _root_.Submodule.addCommMonoid
  _root_.Submodule.module _root_.FractionRing _root_.Localization.AtPrime _root_.MvPolynomial
  Formalism.MainNotions.Gaps.EtaleWeightGaps.Idx _root_.NumberField.RingOfIntegers.instAlgebra_1 _root_.IsFractionRing _root_.IsDedekindDomain.HeightOneSpectrum.adicCompletion.instField
  _root_.ValuationSubring.instSetLike _root_.IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers _root_.SubsemiringClass.toCommSemiring _root_.NonAssocRing.toNonAssocSemiring
  _root_.CommRing.toNonAssocCommRing _root_.AddMonoidAlgebra.commSemiring _root_.Nat.instMulZeroClass _root_.Finsupp.instAddCommMonoid
  _root_.Nat.instAddCommMonoid Formalism.DV.gaussIdeal _root_.ValuationSubring.instCommRingSubtypeMem _root_.Ideal
  _root_.AddMonoidAlgebra.semiring _root_.Finsupp.instAddMonoid _root_.Nat.instAddMonoid _root_.AddMonoidAlgebra.commRing
  _root_.Ideal.primeCompl _root_.OreLocalization.oreSetComm _root_.CommSemiring.toCommMonoid _root_.Semiring.toModule
  _root_.Semiring.toMonoidWithZero _root_.MulZeroOneClass.toMulZeroClass _root_.MonoidWithZero.toMulZeroOneClass _root_.Monoid.toMulAction
  _root_.NSMul.toSMul _root_.instAddNat _root_.OreLocalization.smul _root_.Monoid.toMulOneClass
  _root_.OreLocalization.npow _root_.Nat.unaryCast _root_.OreLocalization _root_.OreLocalization.instMonoidWithZero
  _root_.OreLocalization.instAddCommMonoidOreLocalization _root_.AddGroupWithOne.toAddGroup _root_.SubNegMonoid.sub' _root_.OreLocalization.instAddMonoid
  _root_.OreLocalization.instNegOreLocalization _root_.ZSMul.toSMul _root_.instOfNat _root_.instNatCastInt
  _root_.Int.castDef _root_.OreLocalization.instSemiring _root_.OreLocalization.instAddGroupOreLocalization _root_.TensorProduct
  _root_.IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion _root_.Algebra.id _root_.nonZeroDivisors _root_.DivInvMonoid.div'
  _root_.OreLocalization.inv' _root_.zpowRec _root_.npowRec _root_.ZPow.toPow
  _root_.NNRat.castRec _root_.OreLocalization.instRing _root_.GroupWithZero.toDivInvMonoid _root_.OreLocalization.instGroupWithZeroNonZeroDivisors
  _root_.NNRat _root_.Rat.castRec _root_.NNRat.cast _root_.NNRat.num
  _root_.NNRat.den _root_.OreLocalization.instDivisionRingNonZeroDivisors _root_.Rat.cast _root_.TensorProduct.addCommMonoid
  _root_.RingHom.toAlgebra _root_.IsFractionRing.lift _root_.ValuationSubring.instAlgebraSubtypeMem _root_.RingHom.comp
  _root_.OreLocalization.numeratorRingHom _root_.RingHom.instFunLike _root_.AddMonoidAlgebra.algebra _root_.TensorProduct.leftModule
  _root_.instAddTensorProduct._aux_1 _root_.Algebra.TensorProduct.instCommSemiring _root_.Algebra.TensorProduct.leftAlgebra _root_.instZeroTensorProduct._aux_1
  _root_.TensorProduct.leftHasSMul _root_.Nat.instMonoid _root_.Nat.instSemiring _root_.AddCommMonoid.toNatModule
  _root_.TensorProduct.instModule _root_.LinearMap.addCommMonoid _root_.LinearMap.module _root_.TensorProduct.tmul
  _root_.AddCommMonoidWithOne.toAddCommMonoid _root_.NonAssocSemiring.toAddCommMonoidWithOne _root_.npowRecAuto _root_.NonAssocSemiring.toMulZeroOneClass
  _root_.Algebra.TensorProduct.instNonAssocSemiring _root_.Ring.toAddCommGroup _root_.TensorProduct.Neg.aux _root_.TensorProduct.neg
  _root_.Int.instMonoid _root_.Int.instSemiring _root_.AddCommGroup.toIntModule _root_.AddCommGroupWithOne.toAddCommMonoidWithOne
  _root_.NonAssocRing.toAddCommGroupWithOne _root_.Ring.toNonAssocRing _root_.AddCommGroupWithOne.toAddGroupWithOne _root_.Algebra.TensorProduct.instSemiring
  _root_.Algebra.TensorProduct.includeLeftRingHom _root_.Set.ofPred Formalism.MainNotions.WeightFamilies.dimY Formalism.MainNotions.WeightAlgebra.wadd
  Formalism.MainNotions.WeightAlgebra.wsmul _root_.Fin.fintype Formalism.MainNotions.Gaps.EtaleWeightGaps.a0 _root_.Finset.prod
  _root_.MvPolynomial.X _root_.Algebra.TensorProduct.includeRight _root_.Algebra.TensorProduct.instAlgebra _root_.Fin.succ
  _root_.Real.instMonoid Formalism.MainNotions.Gaps.EtaleWeightGaps.ShareRhoP _root_.Submodule.hasQuotient _root_.Submodule.addCommGroup
  _root_.Submodule.comap _root_.Submodule.subtype _root_.Submodule.restrictScalars _root_.AddMonoid.toAddZeroClass
  _root_.iInf _root_.Submodule.instInfSet Formalism.MainNotions.WeightFamilies.rho _root_.Pi.addCommMonoid
  _root_.Pi.Function.module Formalism.MainNotions.WeightFamilies.dualZ _root_.Pi.instZero _root_.ZeroMemClass.zero
  _root_.IntermediateField.instSetLike Formalism.MainNotions.WeightFamilies.trF Formalism.MainNotions.WeightFamilies.hform Formalism.MainNotions.WeightFamilies.c1
  _root_.LinearMap.ker _root_.Submodule.Quotient.addCommMonoid _root_.Submodule.Quotient.module Formalism.MainNotions.WeightAlgebra.cc
  _root_.Real.instZero Formalism.MainNotions.WeightFamilies.PP0v _root_.Real.instPow Formalism.MainNotions.WeightFamilies.RRv
  Formalism.BasicNotions.Host.rdE Formalism.MainNotions.WeightAlgebra.PO _root_.LinearIndependent _root_.Localization.Away
  _root_.Submonoid.powers _root_.Subalgebra.instSetLike _root_.Algebra.adjoin Formalism.MainNotions.Gaps.EtaleWeightGaps.addL
  _root_.IsLocalization.Away.invSelf _root_.IsLocalization.Away Formalism.MainNotions.Gaps.EtaleWeightGaps.wt0 _root_.Subalgebra.toSemiring
  _root_.Subalgebra.moduleLeft _root_.Subalgebra.toRing _root_.Submodule.instSMul _root_.Submodule.smul
  _root_.Ideal.span Formalism.MainNotions.Gaps.EtaleWeightGaps.frMap _root_.Submodule.instTop _root_.Submodule.Quotient.addMonoid._aux_1
  _root_.Subalgebra.instMulActionSubtypeMem _root_.Quotient.mk'' _root_.Submodule.quotientRel _root_.Submodule.Quotient.instSMul'
  _root_.Submodule.Quotient.addCommGroup._aux_1 _root_.Submodule.Quotient.addCommGroup._aux_3 _root_.Quotient.map' _root_.Submodule.module'
  _root_.Subalgebra.algebra _root_.Subalgebra.instSMulSubtypeMem _root_.AddCommSemigroup.toAddCommMagma _root_.AddCommMonoid.toAddCommSemigroup
  _root_.LinearMap.comp _root_.LinearMap.restrictScalars _root_.Submodule.mkQ _root_.LinearMap.codRestrict
  _root_.LinearMap.domRestrict _root_.Submodule.instPartialOrder _root_.Set.image _root_.Set.instUnion
  _root_.instSubNat _root_.EReal _root_.instPartialOrderEReal _root_.instZeroEReal
  _root_.instTopEReal _root_.instInfSetEReal _root_.Real.toEReal _root_.EReal.toReal
  _root_.instLENat _root_.FiniteDimensional _root_.Ideal.instHasQuotient_1 _root_.Subalgebra.toCommRing
  _root_.Ideal.Quotient.ring._aux_1 _root_.Submodule.Quotient.mk _root_.Ideal.Quotient.ring._aux_6 _root_.Ideal.Quotient.ring._aux_14
  _root_.Ideal.Quotient.ring._aux_23 _root_.Ideal.instHasQuotient _root_.Ideal.Quotient.ring _root_.Ideal.Quotient.mk
  Formalism.MainNotions.Gaps.EtaleWeightGaps.IsGen _root_.Submodule.Quotient.addCommGroup _root_.AddMonoidHom.instFunLike _root_.QuotientAddGroup.instHasQuotientAddSubgroup
  _root_.Submodule.toAddSubgroup _root_.QuotientAddGroup.Quotient.addGroup _root_.AddMonoidHom.instAddCommGroup _root_.QuotientAddGroup.lift
  _root_.smulAddHom Formalism.MainNotions.Gaps.EtaleWeightGaps.Pts _root_.instBotEReal Formalism.MainNotions.Gaps.EtaleWeightGaps.ep
  _root_.Classical.choose _root_.EReal.instMul _root_.instAddCommMonoidWithOneEReal Formalism.MainNotions.Gaps.EtaleWeightGaps.toE
  Formalism.MainNotions.Gaps.EtaleWeightGaps.ord _root_.AlgHom.funLike _root_.Ideal.Quotient.mkₐ _root_.EReal.instSubNegZeroMonoid
  Formalism.MainNotions.Gaps.EtaleWeightGaps.ordV _root_.WithTop _root_.Module.compHom Formalism.MainNotions.Gaps.EtaleWeightGaps.ballO
  _root_.Submodule.instPowNat _root_.Subalgebra.toCommSemiring _root_.Finsupp.sum _root_.OreLocalization.instModuleOfIsScalarTower
  Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.hs _root_.OreLocalization.instCommRing _root_.OreLocalization.instAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.loc
  _root_.IsLocalization _root_.Localization _root_.OreLocalization.instCommSemiring _root_.Algebra.TensorProduct.instCommRing
  _root_.MvPowerSeries.instSemiring _root_.MvPowerSeries.instAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.tens _root_.IsLocalization.AtPrime
  Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.pol _root_.AddMonoidAlgebra.nonAssocSemiring _root_.Finsupp.instAddZeroClass Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.IsTay
  Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.IsCst _root_.WithTop.instPreorder _root_.ConditionallyCompleteLattice.toConditionallyCompletePartialOrder _root_.Int.instConditionallyCompleteLinearOrder
  _root_.WithTop.some _root_.Int.instNegInt _root_.ENat _root_.Module.length
  _root_.instTopENat _root_.Summable _root_.Real.pseudoMetricSpace _root_.ENat.toNat
  Formalism.BasicNotions.lw _root_.SummationFilter.unconditional _root_.tsum Formalism.MainNotions.Gaps.EtaleWeightGaps.fdeg
  Formalism.MainNotions.WeightAlgebra.g0
def qT {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la) : LocalPointData (gT n G) la where
  y := Q.y
  g0 := Q.g0
  c := Q.c
variable (G : GlobalFamilyData X ka wL wF) (S : Scal B)
variable {G}
end Structural
variable (G : GlobalFamilyData X ka wL wF) (S : Scal B)
end GlobalTheory.NormMove


