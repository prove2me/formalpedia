-- Prove2me | Definitions.hex_2b.hex_b9.Def_GRHReadableT014
-- name    : GRHReadableT014
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-09T21:23:49.273046+00:00
-- url     : https://prove2.me/theorems/2bb974e2-5e8b-5083-99db-bb709e299af8
-- title:
--   Definitions bundle GRHReadableT014 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 171 declarations of that development: 31 definitions, 4 inductive types or structures, 18 instances, 117 theorems and 1 other declaration. The definitions and types are `GRHReadable.New.CMLattice`, `GRHReadable.New.CMLattice.translatedX`, `GRHReadable.New.CMLattice.translatedY`, `GRHReadable.New.HCParam.dsCoeff`, `GRHReadable.New.HCParam.flenstedJensen`, `GRHReadable.New.HCParam.kTypeNormSq`, `GRHReadable.New.IsIntMatrix`, `GRHReadable.New.IsLevel`, `GRHReadable.New.Lift.baseChangePairing`, `GRHReadable.New.Period.GroupOverGp`, `GRHReadable.New.Period.OverGp`, `GRHReadable.New.Period.hodgeFil`, `GRHReadable.New.Period.tPeriod`, `GRHReadable.New.Period.tPeriodAmax`, `GRHReadable.New.Period.tUnit`, `GRHReadable.New.Space.baseLattice`, `GRHReadable.New.Space.vecAtPoint`, `GRHReadable.New.Space.Γ`, `GRHReadable.New.Variety.PadicTest.ProdRing`, `GRHReadable.New.Variety.PadicTest.TiltRing`, `GRHReadable.New.Variety.PadicTest.tiltPiEquiv`, `GRHReadable.New.eulerProd`, `GRHReadable.New.haarK`, `GRHReadable.New.intVectors`, `GRHReadable.New.integralU1`, `GRHReadable.New.locFullIdele`, `GRHReadable.New.pairingMean`, `GRHReadable.New.quadGen`, `GRHReadable.New.quadInt`, `GRHReadable.New.reduceU1`, `GRHReadable.New.stdLevel.map`, `GRHReadable.New.stdLevel.reduceAt`, `GRHReadable.New.taylorAtZero`, `GRHReadable.PeriodPair.weierstrassPMulSq`, `GRHReadable.PeriodPair.σ`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.IdeleModulus`, `Lib.Adelic.Adeles.StrongApproximation`, `Lib.Adelic.Unitary.Defs`, `Lib.CM.Sigma.Basic`, `Lib.ClassField.HeckeCharacter.Basic`, `Lib.ClassField.HeckeL.EulerProduct`, `Lib.ClassField.Places.DecompositionCyclotomic`, `Lib.ClassField.Places.Ideles`, `Lib.Cohomology.Etale.Basic`, `Lib.DiscreteSeries.FlenstedJensen.Defs`, `Lib.DiscreteSeries.Haar.CayleyChart`, `Lib.General.Analysis.HolomorphicIntegrals`, `Lib.General.Groups.CongruenceSubgroups`, `Lib.General.LinearAlgebra.HermitianMatrices`, `Lib.General.LinearAlgebra.IntegralLattices`, `Lib.General.Measure.HaarModulus`, `Lib.PadicComparison.Descent.TestCategory`, `Lib.PadicComparison.Descent.TestCovers`, `Lib.PadicHodge.Crystalline.Basic`, `Lib.PadicHodge.PeriodRings.Ainf`, `Lib.PadicHodge.PeriodRings.CrystallineRings`, `Lib.PadicHodge.PeriodRings.DeRhamPeriods`, `Lib.PadicHodge.TateSen`, `Lib.Shimura.ComplexTheta.DimensionFormula`, `Lib.Weil.Construction.HeisenbergModel`, `Lib.Weil.Construction.WeilOperators`.
--
--   **Imports.** It imports the bundles `GRHReadableT005`, `GRHReadableT006`, `GRHReadableT007` and `GRHReadableT008` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT022`, `GRHReadableT023`, `GRHReadableT024`, `GRHReadableT025`, `GRHReadableT026`, `GRHReadableT027`, `GRHReadableT028`, `GRHReadableT029`, `GRHReadableT030` and `GRHReadableT031`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_7f.hex_8c.Def_GRHReadableT005
import Definitions.hex_35.hex_dd.Def_GRHReadableT006
import Definitions.hex_50.hex_47.Def_GRHReadableT007
import Definitions.hex_8a.hex_89.Def_GRHReadableT008

section
-- module Solutions.GRHReadable.Lib.General.Groups.CongruenceSubgroups
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.compactSpace_LocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousStar𝔸f _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integral, congruence and unitary matrix groups over a ring, with their topology

The file opens with a few general facts on induction, reindexing, compact, open and closed sets, and
integrability.

* `New.intGL`, `New.congruenceGL`: the matrices of `GL n R` that are invertible over a subring `O`,
  and the congruence subgroups among them; `New.intGL.toMatrix` reads such a matrix over `O`, and
  `New.intGL.map` applies a ring map out of `O`.
* `New.U`: the unitary group of a matrix `J`, the `g` in `GL n R` with `gᴴ * J * g = J`, with change
  of ring `New.U.map`, change of basis `New.U.conj` and determinant `New.U.det`.
* `New.U.isClosedEmbedding_coe`: for invertible `J`, `U J` is closed in the space of matrices; with
  the bound on the entries of a unitary matrix, this gives that the complex unitary group of the
  identity matrix is compact.

The file also supplies the Polish and Borel instances on units, the measurable and measure space
structures on matrices, the Polish instance on unitary groups and the Borel instance on complex
ones, local compactness of unitary groups, and the additive Haar measure on matrices.
-/

noncomputable section

attribute [fun_prop] Continuous.mul_const

open _root_.Function _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.MulOpposite _root_.Set _root_.Set.Notation _root_.Topology _root_.Units

variable {X Y : Type _} [TopologicalSpace X] [TopologicalSpace Y] {s K : Set X} {f : Y → X}

variable {E : Type _} [NormedAddCommGroup E] [MeasurableSpace X] [OpensMeasurableSpace X]
  {ν : Measure X} [IsFiniteMeasureOnCompacts ν] {f : X → E}

namespace New

/-! ### Unitary groups -/

section Unitary

variable {m n R S : Type*} [Fintype n] [CommRing R] [CommRing S] [StarRing R] [StarRing S]

variable [DecidableEq n]

variable {J : Matrix n n R}

namespace U

/-- If J is an involution, the inverse of g in the unitary group U(J) is J gᴴ J. -/
lemma coe_inv (hJ : J * J = 1) (g : U J) :
    ((g⁻¹ : U J) : Matrix n n R) = J * (g : Matrix n n R)ᴴ * J := by
  rw [mul_assoc, ← form_mul_inv_eq, ← mul_assoc, hJ, one_mul]

/-- An element g of U(J) preserves the pairing Aᴴ J B of matrices A and B. -/
lemma gram_invariant (g : U J) {a b : Type*} (A : Matrix n a R) (B : Matrix n b R) :
    ((g : Matrix n n R) * A)ᴴ * J * ((g : Matrix n n R) * B) = Aᴴ * J * B := by
  simp [Matrix.mul_assoc, ← form_mul_inv_eq]

end U

end Unitary

/-! ### Topology of unitary groups -/

section Topology

variable {m n R S : Type*} [DecidableEq n] [Fintype n] [CommRing R] [StarRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R]

variable {J : Matrix n n R} [T2Space R]

/-- For invertible J over a Hausdorff topological commutative ring with continuous involution,
the map sending an element of the unitary group U(J) to its matrix is a closed embedding. -/
lemma U.isClosedEmbedding_coe (hJ : IsUnit J) :
    IsClosedEmbedding (fun g : U J ↦ (g : Matrix n n R)) := by
  -- `g ↦ (g, g⁻¹)` is a closed embedding, and on `U J` the inverse is the continuous
  -- function `J⁻¹ * gᴴ * J` of the matrix, so this map factors through the graph of that
  -- function.
  have h_graph : IsEmbedding fun M : Matrix n n R ↦ (M, op (J⁻¹ * Mᴴ * J)) :=
    isEmbedding_graph (by fun_prop)
  have h_inv (g : U J) : J⁻¹ * (g : Matrix n n R)ᴴ * J = (g⁻¹ : U J) := by
    simp [← isUnit_iff_isUnit_det, hJ, ← form_mul_inv_eq, mul_assoc]
  have h_pair :
      IsClosedEmbedding fun g : U J ↦ ((g : Matrix n n R), op (J⁻¹ * (g : Matrix n n R)ᴴ * J)) := by
    simp only [h_inv]
    exact isClosedEmbedding_embedProduct.comp (isClosed_U J).isClosedEmbedding_subtypeVal
  exact .of_comp h_graph h_pair

instance instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUOfNatMatrix : CompactSpace (U (1 : Matrix n n ℂ)) := by
  -- The entries of a unitary matrix lie in the closed unit disc, so the group is the preimage of
  -- a compact set of matrices under a closed embedding.
  have h_compact : IsCompact
      {g : U (1 : Matrix n n ℂ) | (g : Matrix n n ℂ) ∈ (Metric.closedBall 0 1).matrix} :=
    (U.isClosedEmbedding_coe isUnit_one).isCompact_preimage (isCompact_closedBall 0 1).matrix
  simpa [← isCompact_univ_iff, mem_matrix, entry_norm_bound_of_unitary, U_one_mem_unitaryGroup]
    using h_compact

instance instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsInt : CompactSpace (U (signMatrix (n := n) 1)) := signMatrix_one.substr inferInstance

end Topology

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Unitary.Defs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdAddChar_toAdele _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.New.volume_selfAdjointCodifferent_one _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Adelic unitary groups over a CM field: levels, hermitian spaces, lattices and mass

This file defines unitary groups over the adeles of a CM field `E`, with signs `s` at the infinite
places. `New.Gf` is the finite adelic unitary group of the identity form, `New.stdLevel` is its
integral subgroup K_0, and `New.G` is the product G_∞ × G_f. A level is an open subgroup of K_0.
Given a CM type of `E` (`CMType E`, which fixes a complex embedding at each infinite place), a
hermitian space with a point is a form J over E together with an adelic matrix x such that xᴴJx is
diag(s) at the infinite places and 1 at the finite ones; it yields a rational subgroup and a
lattice. The mass is defined for the standard space, where J = 1 and x = 1.

Notions from earlier files:
* `𝔸 E`, `𝔸f E`: the adeles of `E` and its finite adeles; `Ô E`: the integral finite adeles;
  `toAdele : E →+* 𝔸 E` is the embedding of E in its adeles.
* `LocField w`, `LocInt w`: the completion E_w at a finite place w and its ring of integers;
  `evalAt w` takes a finite adele to its component at w.
* `U J`: the group of invertible matrices g with gᴴJg = J.
* `intGL n O`: the matrices in GL_n(R) that, with their inverses, have entries in the subring O;
  `congruenceGL M e`: those of them whose rows e(i) are congruent to rows of 1 modulo M.
* `star w`: the complex conjugate of a finite place w; w is split (`IsSplit`) if `star w ≠ w`.
  `star` on finite adeles is complex conjugation, and `conjLoc h : E_u →+* E_w` is the map it
  induces when `star u = w`.

## Main definitions and results

* `New.Gf`: the finite adelic unitary group G_f.
* `New.G`: the adelic unitary group G = G_∞ × G_f.
* `New.mass`: the mass of the genus of O_E^l.

## Relation to the literature

Known; see `Lib.Adelic.Unitary.WeakApproximation` and `Lib.Adelic.Witt.IwasawaDecomposition` for
sources.
-/

noncomputable section

section SpaceDefs

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.WithZero _root_.Filter _root_.Valued

namespace New

/-! ### The local and adelic groups -/

section SplitPlaces

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} {w : FinPlace E} (hw : w.IsSplit)

/-! ### Conjugate places and split places -/

variable (n) (S : Set (FinPlace E))

/-! ### Supports, levels and reductions -/

/-- For a ring homomorphism f from the integral finite adeles to S, the homomorphism K_0 →
GL_n(S) applying f to each entry. -/
def stdLevel.map {S : Type*} [CommRing S] (f : Ô E →+* S) : stdLevel E n →* GL n S :=
  (intGL.map f).comp ((U 1).subtype.subgroupComap (intGL n (Ô E)))

end SplitPlaces

section Levels

section

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} (g : G E s) {K : Subgroup (Gf E n)}

/-- Reduction modulo w: the homomorphism from K_0 = G_f ∩ GL_n(Ô) to GL_n of the residue field
at w. -/
def stdLevel.reduceAt (w : FinPlace E) : stdLevel E n →* GL n (ResField w) := map n (New.reduceAt w)

/-- The subgroup K of the finite adelic unitary group G_f is a level: it is open and contained
in K_0 = G_f ∩ GL_n(Ô). -/
class IsLevel (K : Subgroup (Gf E n)) : Prop where
  /-- K lies in K_0 = `New.stdLevel`. -/
  le : K ≤ stdLevel E n
  /-- K is open. -/
  isOpen : K.IsOpen

/-! ### The adelic group as a group of adelic matrices; compactness and Haar measure -/

end

attribute [local simp] G.adeleMatrix

variable (E : Type*) [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-! ### Hermitian spaces with a point -/

namespace Space

variable {E} (V : Space E n s)

/-- For a space (J, x), the subgroup x⁻¹ U(J)(E) x of G, the image of the rational unitary
group. -/
def Γ : Subgroup (G E s) := V.ratEmbed.range

/-- For a space (J, x), the adelic vector x⁻¹y attached to a rational vector y in E^n. -/
def vecAtPoint : (n → E) →ₛₗ[(toAdele : E →+* 𝔸 E)] n → 𝔸 E :=
  V.x⁻¹.1.mulVecLin ∘ₛₗ LinearMap.mk (σ := toAdele) ⟨fun y ↦ toAdele ∘ y, by simp⟩
    (by simp [funext_iff])

/-- For a space (J, x), the lattice E^n ∩ x_f Ô^n, as an additive subgroup of E^n. It consists of
the y whose vector x⁻¹y has integral finite part. -/
def baseLattice : AddSubgroup (n → E) where
  carrier := {y : n → E | ∀ i : n, (V.vecAtPoint y i).2 ∈ Ô E}
  add_mem' := by simp_all [add_mem]
  zero_mem' := by simp
  neg_mem' := by simp

end Space

end Levels

end New

end SpaceDefs

/-! ## An element z of a CM field with z − star z invertible -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.StrongApproximation
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.ideleAt_locIdele _root_.GRHReadable.New.ideleAt_locIdele_of_ne _root_.GRHReadable.New.locIdele_apply_of_ne _root_.GRHReadable.New.locIdele_apply_self _root_.GRHReadable.New.mem_idelesUnitOff _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Standard character, self-duality, strong approximation and one-sided Poisson summation

Let `E` be a totally complex field with adele ring `New.𝔸 E`, and let `New.toAdele` be the diagonal
embedding of `E`. `New.stdAddChar` is the standard additive character, and its finite part `New.ψf`
is trivial on the integral adeles `New.Ô`. The file shows that, over a CM field, rational points of
unitary groups are discrete in the adelic group. It treats the conductor and nondegeneracy of the
character, proves that `E` is its own annihilator (also for matrices), and proves strong
approximation for adeles and adelic matrices. It ends with a one-sided Poisson summation inequality
and the compact open group given by the inverse different among self-adjoint finite adeles.

## Main definitions and results

* `New.Space.discreteTopology_Gamma`: `New.Space.Γ` is discrete, because the rational matrices
  `New.ratMatrices` are discrete among the adelic ones. So the image under `New.Space.ratEmbed` of
  any subgroup is discrete.
* `New.stdAddChar_toAdele`, `New.mem_ratAdeles_of_stdAddChar_eq_one`: for `E` totally complex,
  `New.stdAddChar` is trivial on `E`. An adele that pairs trivially with all of `E` lies in `E`. So
  `E` is its own annihilator.
* `New.isDualFamily_ratAdeles`: the characters `x ↦ stdAddChar E (toAdele a * x)`, `a : E`, form a
  dual family for the adeles modulo `E`.
* `New.isDualFamily_ratMatrices`: the same for matrices, with the trace pairing.
* `New.strong_approximation`: strong approximation; `E` plus the adeles supported on a nonempty set
  `S` of finite places is dense in the adeles.
* `New.Exchange.denseRange_rat_matrix_add`: strong approximation for matrices.

Notions from other files:
* `New.𝔸f E`, `New.Ô E`: the finite adeles of `E` and the subring of integral finite adeles.
* `New.PlaceEmbedding.Φ`: a chosen complex embedding `Φ w` of `E` for each infinite place `w`; the
  adele ring `New.𝔸 E` is the product of one copy of `ℂ` for each `w` with `New.𝔸f E`.
* `New.ratAdeles`, `New.ratMatrices`: the images of `E` and of the matrices over `E` under
  `New.toAdele`, as additive subgroups.
* `New.IsDualFamily B₀ χ`: `i ↦ χ i` is an injective homomorphism to the continuous unitary
  characters trivial on `B₀`, and the common kernel of the `χ i` lies in `B₀`.

## Relation to the literature

Known result: Self-duality of a number field in its adeles, strong approximation and a Poisson
inequality. For totally complex fields only, the field is shown to be its own annihilator and the
pairing is shown to be non-degenerate. Strong approximation omits a nonempty set of finite places
and is deduced from duality. Poisson summation is proved only as an inequality, for nonnegative
integrable functions that are lower semicontinuous at the rational points of the sum. Source: J.
Tate, Fourier analysis in number fields and Hecke's zeta-functions, thesis 1950, in Cassels-Fröhlich
ch. XV, Theorem 4.1.4; for strong approximation, Cassels, ch. II §15.

See also `Lib.Adelic.Unitary.WeakApproximation`.
-/

/-!
## Rational points of a space embed injectively and discretely

For a hermitian space `V = (J, x)` (`New.Space`: a matrix `J` over the CM field `E` and an adelic
change of basis `x` that brings it to the standard form), `New.Space.ratEmbed` sends a rational
point `γ` of the unitary group of `J` to `x⁻¹ γ x` in the adelic group `New.G` (its underlying
adelic matrix is `adeleMatrix`), and `New.Space.embFin` is its finite part.
-/

/-!
## The standard adelic additive character: conductor, nondegeneracy, E self-dual

The finite part `New.ψf` sends `a` in `E` to exp(2πi Tr a).

* `New.forall_ψf_mul_eq_one_iff`: the annihilator of `New.Ô` is given by the inverse different.
-/

namespace New

open _root_.NumberField _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.GRHReadable.AddChar _root_.AddChar _root_.FractionalIdeal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Variety _root_.Algebra _root_.Int _root_.Finset.Int _root_.NumberField.InfinitePlace

variable {E : Type*} [Field E] [NumberField E]

/-! ### The finite character -/

/-- The values of the character `ψf E` of the finite adeles are roots of unity. -/
lemma isOfFinOrder_ψf (x : 𝔸f E) : IsOfFinOrder (ψf E x : ℂ) := by
  -- some positive multiple `N * x` is integral, so the `N`-th power of `ψf E x` is one
  obtain ⟨N, hN, h_mem⟩ : ∃ N : ℕ, N ≠ 0 ∧ (N : 𝔸f E) * x ∈ Ô E := by
    simpa using exists_forall_mul_mem_Ô ![x]
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN.bot_lt, ?_⟩
  rw [← Circle.coe_pow, ← map_nsmul_eq_pow, nsmul_eq_mul, ψf_eq_one_of_mem h_mem, Circle.coe_one]

/-- For a CM field `E`, the character `ψf E` is invariant under complex conjugation `star` of finite
adeles. -/
lemma ψf_star [IsCMField E] (x : 𝔸f E) : ψf E (star x) = ψf E x := by
  -- by density it is enough to take `x` in `E`, where conjugation preserves the trace
  have h_trace (a : E) : trace ℚ E (star a) = trace ℚ E a :=
    trace_eq_of_algEquiv starRingAut.toRatAlgEquiv a
  revert x
  exact denseRange_algebraMap_finAdele.eq fun a ↦ by simp [ψf_coe, h_trace]

/-! ### Norm and trace through the chosen embeddings -/

/-! ### The annihilator of the rational points -/

end New

/-! ## A totally complex field is its own annihilator in its adeles, also for matrices -/

section AdeleSelfDual

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Circle

namespace New

variable {E m n : Type*} [Field E] [NumberField E]

/-- For a CM field `E`, the character `ψf E` (the finite part of the standard additive character)
takes the same value at a finite adele `x` and at its self-adjoint part `(x + star x) / 2`. -/
lemma ψf_inv_two_mul_add_star [IsCMField E] (x : 𝔸f E) :
    ψf E ((2⁻¹ : E) * (x + star x)) = ψf E x := by
  have h_star : ψf E ((2⁻¹ : E) * star x) = ψf E ((2⁻¹ : E) * x) := by
    simpa using ψf_star (((2⁻¹ : E) : 𝔸f E) * x)
  have h_add : ((2⁻¹ : E) : 𝔸f E) * x + (2⁻¹ : E) * x = x := by norm_num [← add_mul, ← map_add]
  rw [mul_add, AddChar.map_add_eq_mul, h_star, ← AddChar.map_add_eq_mul, h_add]

/-- For a field `E` with a CM type, the standard additive character `stdAddChar E` takes the same
value at an adele `x` and at its self-adjoint part `(x + star x) / 2`, where `star` is complex
conjugation and `toAdele` the diagonal embedding of `E`. -/
lemma stdAddChar_inv_two_mul_add_star {E : Type*} [Field E] [CMType E] (x : 𝔸 E) :
    stdAddChar E (toAdele 2⁻¹ * (x + star x)) = stdAddChar E x := by
  simp [stdAddChar_eq_mul_ψf, ψf_inv_two_mul_add_star, ← two_mul, map_ofNat]

end New

end AdeleSelfDual

/-!
## Strong approximation for adeles and density of E at infinity

* `New.Exchange.idemAdele`: the idempotent adele that is `1` at the finite places in `S` and `0`
  elsewhere.
-/

/-! ## Strong approximation for adelic matrices -/

/-!
## One-sided Poisson summation on the adeles

The main result is `New.IsDualFamily.sum_le_of_fourier`: a finite sum of a non-negative integrable
function over rational points is at most any bound for the finite sums of the absolute values of its
Fourier transform over `E`. Only lower semicontinuity at these points is needed. The proof smooths
the function by a bump on the compact quotient of the adeles by `E` (`New.ratAdeles`) and applies
Fourier inversion there, with the standard character `New.stdAddChar`.
-/

/-!
## The inverse different in self-adjoint adeles is compact and open

`New.selfAdjointCodifferent E M` is the group of self-adjoint finite adeles `z` (those with
`z̄ = z`) for which `M z` lies in the inverse different. For `M = 1` it normalises the Haar measure
on the self-adjoint finite adeles.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.IntegralLattices
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integral matrices over subrings: Smith normal form, Gelfand's condition and lattices

This file studies matrices over a commutative ring `A` that are integral with respect to a subring
`R`. The model is the ring of integral adeles inside the finite adeles. `New.IsIntMatrix R M` says
that all entries of `M` lie in `R`. The property `New.IsValuationPair R` says that of two elements
of `A` one divides the other over `R`, piece by piece along an idempotent of `R`. The file also
defines column lattices and indices of lattices, and studies principal congruence subgroups of
unitary groups.

## Main definitions and results

* `New.IsValuationPair.smith_normal_form`: a square matrix over `A` is diagonalized by row and
  column operations over a subring `R` that satisfies `New.IsValuationPair`.
* `New.exists_invTransposeGL_inv_eq`: for such a subring `O` of `R`, `gᵀ` lies in the double coset
  `GL n O * g * GL n O`.
* `New.IsHeckeFunction.heckeFun_adjoint`, `New.IsHeckeFunction.heckeFun_comm`: adjoints and
  commutativity of Hecke operators for `K = GL n O`, with `O` a valuation subring of a field.
* `New.submoduleIndex`, `New.denomIndex`: the relative index of two `R`-modules, and the index of
  the denominator of `a`. An infinite index is read as `0`.
* `New.colLattice`, `New.preimageLattice`: the span of the columns of `M`, and the vectors `M` makes
  integral.
* `New.unitaryLevel`: the principal congruence subgroup of the unitary group `New.U J`.

Notions from other files:
* `New.intGL n O`: for a subring `O` of `R`, the subgroup of `GL n R` of matrices that have,
  together with their inverse, all entries in `O`.
* `New.U J`: the unitary group of `J`, the `g` in `GL n R` with `gᴴ * J * g = J`.
* `New.heckeFun π K f`: the operator `∑ f g • π g`, summed over chosen representatives `g` of
  `G ⧸ K` (zero if infinitely many terms are nonzero).
* `New.IsHeckeFunction K f`: `f` is left and right `K`-invariant and supported on finitely many
  cosets `g K`.
* `New.levelSpace π K`: the vectors of the representation `π` that are fixed by `K`.

## Relation to the literature

Known result: Commutativity of the spherical Hecke algebra of GL_n. This file proves the case that
is used, by Gelfand's trick: over a valuation subring of a field the Hecke operators commute on
fixed vectors of a representation. Source: J. Tits, Reductive groups over local fields, Corvallis
1979, 3.3.3; T. Tamagawa, On the zeta functions of a division algebra, Ann. Math. 77 (1963).

Part of a known result: the valuation pairs and integral matrices of this file are groundwork for
Witt's extension theorem for unimodular hermitian lattices and for the Iwasawa decomposition (see
`Lib.Adelic.Witt.IwasawaDecomposition`).
-/

noncomputable section

/-!
## Generalised inverses and matrix factorisations over a field

* `New.exists_mul_add_mul_eq_one`: if the kernel of `x` lies in the column space of `y`, then
  `y * e + b * x = 1` for some matrices `e` and `b`.

`x.mulVecLin.range` is the column space of `x`.
-/

/-!
## Valuation pairs and cutting along idempotents

Cutting along an idempotent `e` of `A` replaces a matrix `g` by `e g + (1 - e)`.
-/

/-! ## Smith normal form over valuation pairs -/

section Smith

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.Fintype _root_.Matrix.GeneralLinearGroup

/-- Let `R ⊆ A` satisfy `New.IsValuationPair`. As `a`, `b` run through the invertible matrices over
`R`, the `R`-modules generated by the `(p, p)` entry of `a * y * b` form a directed family. -/
lemma New.IsValuationPair.directed_span_pivot {A n : Type*} [CommRing A] {R : Subring A}
    [Fintype n] [DecidableEq n] (hR : IsValuationPair R) (y : Matrix n n A) (p : n) :
    Directed (· ≤ ·) fun c : GL n R × GL n R ↦
      R ∙ ((map R.subtype c.fst).val * y * (map R.subtype c.snd).val) p p := by
  -- Patch `c` and `d` to `(1 - e) c + e d` along the idempotent `e` given by `hR`.
  rintro ⟨c, c'⟩ ⟨d, d'⟩
  let B (a b : GL n R) : A := ((map R.subtype a).val * y * (map R.subtype b).val) p p
  obtain ⟨e, he, h_le⟩ : ∃ e : R, e.val * e = e ∧
      R ∙ B c c' ⊔ R ∙ B d d' ≤ R ∙ (B c c' - e * (B c c' - B d d')) := hR _ _
  have he_idem : IsIdempotentElem e := Subtype.ext he
  let patch (a b : GL n R) : GL n R := a * cutGL he_idem (a⁻¹ * b)
  have patch_val (a b : GL n R) : (map R.subtype (patch a b)).val =
      e.val • (map R.subtype b).val + (1 - e.val) • (map R.subtype a).val := by
    ext
    simp only [patch, val_map_apply, val_mul_cutGL_inv_mul]
    simp
  -- The mixed terms carry the factor `e * (1 - e) = 0`.
  have patch_entry : B (patch c d) (patch c' d') = B c c' - e * (B c c' - B d d') := by
    simp only [B, patch_val, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    grind
  rw [← patch_entry, sup_le_iff] at h_le
  exact ⟨(patch c d, patch c' d'), h_le⟩

/-- Existence of a pivot: if `R ⊆ A` satisfies `New.IsValuationPair`, then for suitable invertible
matrices `a`, `b` over `R` every entry of `a * y * b` is an `R`-multiple of its `(p, p)` entry. -/
lemma New.IsValuationPair.exists_pivot_dvd {A n : Type*} [CommRing A] {R : Subring A} [Fintype n]
    [DecidableEq n] (hR : IsValuationPair R) (y : Matrix n n A) (p : n) :
    ∃ a b : GL n R, ∀ i j : n, ∃ w : R,
      w * ((map R.subtype a).val * y * (map R.subtype b).val) p p =
        ((map R.subtype a).val * y * (map R.subtype b).val) i j := by
  let B (c : GL n R × GL n R) : Matrix n n A :=
    (map R.subtype c.fst).val * y * (map R.subtype c.snd).val
  -- Swapping rows and columns brings any entry `y i j` to the place `(p, p)`, so a common upper
  -- bound `R ∙ B c p p` of these finitely many modules contains all entries of `y`.
  obtain ⟨c, hc⟩ : ∃ c : GL n R × GL n R,
      ∀ ij : n × n, R ∙ B (.swap R p ij.fst, .swap R p ij.snd) p p ≤ R ∙ B c p p :=
    (hR.directed_span_pivot y p).finite_le fun ij : n × n ↦ (.swap R p ij.fst, .swap R p ij.snd)
  have y_mem (i j : n) : y i j ∈ R ∙ B c p p := by
    simpa [B, -val_map_apply] using hc (i, j)
  -- The entries of `B c` are `R`-linear combinations of those of `y`, so the pivot divides them.
  refine ⟨c.fst, c.snd, fun i j ↦ mem_span_singleton.1 ?_⟩
  change B c i j ∈ R ∙ B c p p
  rw [show B c i j = ∑ s : n, c.snd s j • ∑ r : n, c.fst i r • y r s by
    simp [B, mul_apply, R.smul_def, mul_comm]]
  exact sum_smul_mem _ _ fun s _ ↦ sum_smul_mem _ _ fun r _ ↦ y_mem r s

/-- Smith normal form: if the subring `R` of `A` satisfies `New.IsValuationPair`, every square
matrix `y` over `A` is `k * diagonal d * k'`, where `d : n → A` and `k`, `k'` and their inverses
have entries in `R`. No divisibility among the entries of `d` is stated. -/
lemma New.IsValuationPair.smith_normal_form {A n : Type*} [CommRing A] {R : Subring A} [Fintype n]
    [DecidableEq n] (hR : IsValuationPair R) (y : Matrix n n A) :
    ∃ᵉ (k ∈ intGL n R) (k' ∈ intGL n R) (d : n → A), y = k.val * diagonal d * k'.val := by
  -- Elimination, by induction on the size: bring a pivot that divides all entries to the place
  -- `(p, p)`, clear its row and column, and diagonalize the smaller block that is left.
  suffices ∃ (k k' : GL n R) (d : n → A),
      y = (map R.subtype k).val * diagonal d * (map R.subtype k').val by
    simpa only [intGL, MonoidHom.mem_range, exists_exists_eq_and]
  induction h : card n generalizing n with
  | zero => exact ⟨1, 1, 0, ext fun i ↦ ((card_eq_zero_iff.1 h).false i).elim⟩
  | succ m ih =>
    obtain ⟨p⟩ : Nonempty n := card_pos_iff.1 (by omega)
    obtain ⟨a, b, pivot_dvd⟩ := hR.exists_pivot_dvd y p
    set M : Matrix n n A := (map R.subtype a).val * y * (map R.subtype b).val with hM
    choose w hw using pivot_dvd
    obtain ⟨k, l, d, h_block⟩ :=
      ih ((M - of fun i : n ↦ w i p • M p).toBlock (· ≠ p) (· ≠ p)) (by simp [h])
    obtain ⟨lower, upper, D, factor⟩ := exists_eq_mul_diagonal_mul_of_pivot_dvd hw h_block
    refine ⟨a⁻¹ * lower, upper * b⁻¹, D, ?_⟩
    simp only [map_mul, map_inv, Units.val_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq]
    simpa only [← mul_assoc, Units.eq_mul_inv_iff_mul_eq, hM] using factor

end Smith

/-!
## The inverse transpose and Gelfand's condition for GL_n at a place

The automorphism `g ↦ (gᵀ)⁻¹` of `GL n R`, written `transposeGL g⁻¹` (here `transposeGL g` is the
transpose `gᵀ` as an element of `GL n R`), preserves `GL n O`. When `O` satisfies
`New.IsValuationPair`, it sends `g⁻¹` into the double coset `GL n O * g * GL n O`. This is Gelfand's
condition for `K = GL n O`, where `O` is a valuation subring of a field.
-/

/-!
## Lattices over adelic pairs: indices, column lattices, unitary levels

* `New.IsAdelic`: the properties of `Ô ⊂ 𝔸f` that are used, as a class on `R ⊂ A`.
-/

section AdelicRingDefs

open _root_.GRHReadable.Matrix _root_.Matrix

namespace New

variable {A : Type*} [CommRing A] (R : Subring A) {l m : Type*} {n : Type*} (M N : Matrix m n A)

/-! ### Integral vectors and matrices -/

/-- The R-module R^n of vectors in A^n with all entries in R. -/
def intVectors (n : Type*) : Submodule R (n → A) where
  carrier := {v : n → A | ∀ i : n, v i ∈ R}
  add_mem' := by aesop
  zero_mem' := by simp
  smul_mem' := by simp_all [mul_mem, R.smul_def]

/-- All entries of the matrix M lie in R. -/
def IsIntMatrix : Prop := ∀ (i : m) (j : n), M i j ∈ R

variable {R M N}

variable [Fintype n]

lemma IsIntMatrix.mulVec {v : n → A} (hM : IsIntMatrix R M) (hv : v ∈ intVectors R n) :
    M *ᵥ v ∈ intVectors R m :=
  fun i ↦ R.sum_mem fun j _ ↦ R.mul_mem (hM i j) (hv j)

/-! ### Adelic pairs, indices, lattices and levels -/

end New

end AdelicRingDefs

namespace New

/-!
## Integral matrices, congruence subgroups of U(J), unimodular forms

`New.unitaryLevel R u J` is the group of integral isometries of `J` congruent to `1` modulo `u`. A
shape `𝔰` gives a number `ϱ` of hyperbolic planes and the index set of a middle space. For a Gram
matrix `T : 𝔰.Form A` of the middle space, `T.splitGram` is the Gram matrix of its orthogonal sum
with the `ϱ` planes.

* `New.IsUnimodular.mem_unitaryLevel`: let `J` be unimodular, let `R` be stable under the
  involution, and let `u` lie in `R`. Then the congruence alone gives membership in the level.
-/

section UnimodularForms

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.BesselIndex

variable {A l n μ : Type*} [CommRing A] {R : Subring A} {M : Matrix l μ A}
  [Fintype n] [DecidableEq n] {𝔰 : Shape} {k : GL n A}

lemma _root_.GRHReadable.Membership.mem.isIntMatrix (hk : k ∈ intGL n R) : IsIntMatrix R k.val :=
  (mem_intGL.1 hk).1

lemma _root_.GRHReadable.Membership.mem.isIntMatrix_inv (hk : k ∈ intGL n R) : IsIntMatrix R k⁻¹.val :=
  (inv_mem hk).isIntMatrix

/-- For `k` in GL_n(R), the vector `k w` has entries in `R` if and only if `w` has. -/
lemma mulVec_mem_intVectors_iff (hk : k ∈ intGL n R) {w : n → A} :
    k *ᵥ w ∈ intVectors R n ↔ w ∈ intVectors R n :=
  ⟨fun hw ↦ by simpa using hk.isIntMatrix_inv.mulVec hw, hk.isIntMatrix.mulVec⟩

/-! ### Congruence subgroups and unimodular forms -/

end UnimodularForms

/-!
## Functions of integral matrices and column lattices

* `New.liftIntegralFn`: a function of matrices over `B`, pulled back along `π : R → B` to integral
  matrices over `A` and extended by zero.
* `New.liftIntegralFn_mul`: multiplying the argument on both sides by invertible matrices over `R`
  corresponds to multiplying the argument of the function by their images under `π`.
-/

section ColumnLattices

open _root_.GRHReadable.Matrix _root_.Matrix

variable {A : Type*} [CommRing A] {R : Subring A} {m n : Type*} [Fintype n] {M : Matrix m n A}

/-- If `R` is open in `A`, then `Rⁿ` is open in `Aⁿ` for the product topology. -/
lemma isOpen_intVectors [TopologicalSpace A] (hR : IsOpen (R : Set A)) :
    IsOpen (intVectors R n : Set (n → A)) := by
  -- `Rⁿ` is the product set of copies of `R`.
  simpa [intVectors, Set.pi] using isOpen_set_pi Set.finite_univ fun (_ : n) _ ↦ hR

end ColumnLattices

end New

/-!
## A duality step for common vectors of two flags

`New.exists_mulVec_eq_of_annihilator`: a duality statement. If every linear form that kills certain
columns of two matrices `P`, `P'` takes the same value on `P X` and `P' Y`, then `X` and `Y` can be
changed in the coordinates of those columns so that the two vectors become equal. It is used to pass
from a vector common to two flags at one level to a common vector one level higher.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Measure.HaarModulus
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instPolishSpace𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.twistedNorm_diagGL _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Pushforward of Haar measures, the modulus of GL_n and the generalised index

This file compares Haar measures under pushforward and computes the factors by which maps scale
them. Mathlib's `distribHaarChar A g` is the factor by which `g` scales Haar measure on the additive
group `A`. For a unit `a`, `New.genIndex a` is the inverse of this factor for multiplication by `a`.
For a pair `R ⊆ A` with `New.IsAdelic R`, the indices of column lattices are expressed through
`genIndex` of determinants.

## Main definitions and results

* `New.measure_smul_map_restrict_eq_smul_inv`: the pushforward under a homomorphism of a
  bi-invariant measure restricted to a set `O`, compared with a left invariant measure on the
  target. The condition on `O` is `New.HasStableLifts`.
* `New.inv_distribHaarChar_eq_relIndex_div`: the inverse of the scaling factor is a ratio of
  relative indices of compact open subgroups.
* `New.genIndex`: the generalised index of `a : R`, for a unit the inverse of the factor by which
  `a` scales Haar measure on `R`, and `0` otherwise. Let `O` be a compact open subring and `a ∈ O`
  a unit of `R`. Then it is the cardinality of `O / a O` (`New.genIndex_eq_card`).
* `New.inv_distribHaarChar_GL_eq_genIndex_det`: `g : GL n R` scales Haar measure on `n → R` as
  `det g` does on `R`, if `R` has a compact open subring with the property `New.IsValuationPair`.
* `New.submoduleIndex_colLattice_div`: the ratio of the two indices between the column lattice of
  an invertible matrix and the standard lattice is `genIndex` of the determinant.
* `New.submoduleIndex_colLattice_intVectors`: if the matrix has entries in `R`, the index of its
  column lattice in the standard lattice is `genIndex` of the determinant.

Notions from other files:
* `New.IsValuationPair O`: any two elements `a`, `b` of the ambient ring are `O`-multiples of
  `(1 - e) a + e b` for some idempotent `e` of the subring `O`.
* `New.IsAdelic R`: the subring `R` of `A` is open, compact, stable under `star` and satisfies
  `New.IsValuationPair`, with further properties that are not used here.
-/

/-!
## Units along non-unital ring maps and invertible matrices from spanning sets

`New.unitsMapNonUnital` maps units along a ring map that need not preserve 1.
`New.exists_GL_col_mem_of_span` picks the columns of an invertible matrix from a spanning set.
-/

/-! ## Haar pushforwards and the modulus of a matrix -/

section HaarModulus

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Set _root_.Pointwise _root_.ENNReal _root_.Function _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.MeasureTheory.AddSubgroup

namespace New

section ScalingFactor

variable {A B G : Type _} [Group G] [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [AddGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [DistribMulAction G A] [ContinuousConstSMul G A] [PolishSpace A]

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace A] [BorelSpace A]

/-- The action of `a : G` pushes a Haar measure `ν` on `A` forward to `ν` divided by
`distribHaarChar A a`, the factor by which `a` scales Haar measure. -/
lemma map_const_smul_eq_inv_distribHaarChar_smul {ν : Measure A} [ν.IsAddHaarMeasure] (a : G) :
    ν.map (fun x : A ↦ a • x) = (distribHaarChar A a)⁻¹ • ν := by
  ext S hS
  rw [map_apply (measurable_const_smul a) hS, preimage_smul, ← distribHaarChar_mul]
  simp

/-- `map_const_smul_eq_inv_distribHaarChar_smul` with the scalar written as `ENNReal.ofReal` of a
real number: `a : G` pushes a Haar measure `ν` on `A` forward to `ν` divided by
`distribHaarChar A a`, the factor by which `a` scales Haar measure. -/
lemma map_smul_eq_inv_distribHaarChar_smul {ν : Measure A} [ν.IsAddHaarMeasure] (a : G) :
    ν.map (fun x : A ↦ a • x) = ENNReal.ofReal (distribHaarChar A a : ℝ)⁻¹ • ν := by
  rw [map_const_smul_eq_inv_distribHaarChar_smul, ← NNReal.coe_inv, ofReal_coe_nnreal,
    ENNReal.smul_def]

end ScalingFactor

variable {n R : Type _} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [LocallyCompactSpace R]

/-- The action of invertible matrices on vectors is jointly continuous. -/
instance instContinuousSMulGeneralLinearGroupForall_solutions : ContinuousSMul (GL n R) (n → R) where
  continuous_smul := by
    -- unfold the action to multiplication of a matrix by a vector
    unfold_projs
    fun_prop

/-- Each invertible matrix acts continuously on vectors. -/
instance instContinuousConstSMulGeneralLinearGroupForall_solutions : ContinuousConstSMul (GL n R) (n → R) := inferInstance

/-! ### The generalised index for a compact open subring -/

variable [PolishSpace R] {O : Subring R}

/-- Let `O` be a compact open subring of `R`. If `V` lies in `intGL n O`, that is, `V` and its
inverse have entries in `O`, then the generalised index `genIndex (det V)` (the inverse of the
factor by which `det V` scales Haar measure on `R`) is `1`. -/
lemma genIndex_det_eq_one (hO_open : _root_.IsOpen (O : Set R)) (hO_compact : IsCompact (O : Set R))
    {V : GL n R} (hV : V ∈ intGL n O) : genIndex V.val.det = 1 := by
  obtain ⟨U, rfl⟩ := hV
  -- the determinant is the image of the unit `det U` of `O`, which generates the unit ideal
  have h_det : (Matrix.GeneralLinearGroup.map O.subtype U).val.det = (U.val.det : O) :=
    (O.subtype.map_det U.val).symm
  rw [h_det, genIndex_eq_card hO_open hO_compact U.val.det.prop (U.det.isUnit.map O.subtype)]
  simp [Nat.card_unique]

/-- Let `O` be a compact open subring of `R`. A matrix `k` that has, like its inverse, entries in
`O` preserves Haar measure on `n → R`. -/
lemma distribHaarChar_eq_one_of_mem_intGL (hO_open : _root_.IsOpen (O : Set R))
    (hO_compact : IsCompact (O : Set R)) {k : GL n R} (hk : k ∈ intGL n O) :
    distribHaarChar (n → R) k = 1 := by
  -- `k` preserves the compact open subgroup `L` of vectors with entries in `O`, so both indices
  -- in `inv_distribHaarChar_eq_relIndex_div` are `1`.
  let L : AddSubgroup (n → R) := (intVectors O n).toAddSubgroup
  have h_stab : k⁻¹ • L = L :=
    AddSubgroup.ext fun v ↦ mem_inv_pointwise_smul_iff.trans (mulVec_mem_intVectors_iff hk)
  have h_div : (distribHaarChar (n → R) k⁻¹ : ℝ)⁻¹ = (k⁻¹ • L).relIndex L / L.relIndex (k⁻¹ • L) :=
    inv_distribHaarChar_eq_relIndex_div L (isOpen_intVectors hO_open)
      (isCompact_pi_infinite fun _ ↦ hO_compact) k⁻¹
  simpa [h_stab] using h_div

/-- The diagonal matrix `diagGL d` with unit entries `d i` scales Haar measure on `n → R` by the
product of the factors by which the `d i` scale Haar measure on `R`. -/
lemma distribHaarChar_diagGL (d : n → Rˣ) :
    distribHaarChar (n → R) (diagGL d) = ∏ i : n, distribHaarChar R (d i) := by
  borelize R
  obtain ⟨C⟩ : Nonempty (TopologicalSpace.PositiveCompacts R) := inferInstance
  -- A diagonal matrix maps the box `B = C ^ n` to the product of the `d i • C`.
  let B : Set (n → R) := univ.pi fun _ : n ↦ (C : Set R)
  have h_box : diagGL d • B = univ.pi fun i : n ↦ d i • (C : Set R) :=
    (image_congr' fun x ↦ funext (Matrix.mulVec_diagonal _ x)).trans (piMap_image_univ_pi _ _)
  -- Compare measures, for the product of the Haar measures that give `C` measure `1`.
  let μ : Measure (n → R) := Measure.pi fun _ : n ↦ addHaarMeasure C
  have h_left : μ (diagGL d • B) = distribHaarChar (n → R) (diagGL d) := by
    simp [μ, B, ← distribHaarChar_mul, addHaarMeasure_self]
  have h_right : μ (univ.pi fun i : n ↦ d i • (C : Set R)) =
      (∏ i : n, distribHaarChar R (d i) : NNReal) := by
    simp [μ, ← distribHaarChar_mul, addHaarMeasure_self]
  rw [← coe_inj, ← h_left, h_box, h_right]

/-- Let `R` be a locally compact Polish commutative ring with a compact open subring `O` satisfying
`New.IsValuationPair` (any `a b : R` are `O`-multiples of `(1 - e) a + e b` for an idempotent `e`
of `O`). Then `g : GL n R` scales Haar measure on `n → R` by the same factor as
`det g` scales Haar measure on `R`; the inverse of the latter factor is `genIndex (det g)`. -/
lemma inv_distribHaarChar_GL_eq_genIndex_det (hO_open : _root_.IsOpen (O : Set R))
    (hO_compact : IsCompact (O : Set R)) (hO_val : IsValuationPair O) (g : GL n R) :
    (distribHaarChar (n → R) g : ℝ)⁻¹ = genIndex g.val.det := by
  -- By Smith normal form `g = k * diagonal d * k'` with `k`, `k'` in `intGL n O`; both sides
  -- are multiplicative, trivial on `intGL n O`, and equal on diagonal matrices.
  obtain ⟨k, hk, k', hk', d, hg⟩ := hO_val.smith_normal_form g.val
  lift d to n → Rˣ using by simpa [hg] using g.det.isUnit
  obtain rfl : g = k * diagGL d * k' := Units.ext hg
  have h_left : distribHaarChar (n → R) (k * diagGL d * k') = ∏ i : n, distribHaarChar R (d i) := by
    simp [distribHaarChar_eq_one_of_mem_intGL hO_open hO_compact, hk, hk', distribHaarChar_diagGL]
  have h_right : genIndex (k * diagGL d * k').val.det = ∏ i : n, genIndex (d i : R) := by
    simp [hg, genIndex_det_eq_one hO_open hO_compact, hk, hk']
  rw [h_left, h_right]
  simp [genIndex_eq_inv_distribHaarChar]

end New

end HaarModulus

/-!
## Integral matrices, the generalised index and indices of lattices

`New.genIndex a = [R : R ∩ a R] / [a R : R ∩ a R]` for a unit `a` of `A` and a pair `R ⊆ A` with
`New.IsAdelic R`.
`New.colLattice R M` is the `R`-span of the columns of `M`. `New.submoduleIndex L L'` is the index
of `L ⊓ L'` in `L'` (`0` if infinite). `New.IsIntMatrix R M` says that `M` has entries in `R`.

* `New.one_le_genIndex`, `New.genIndex_star`: the index is at least `1` on elements of `R` that are
  units of `A`, and it is invariant under `star`.
-/

section GeneralisedIndex

open _root_.Units _root_.GRHReadable.AddSubgroup _root_.AddSubgroup
open scoped _root_.Pointwise

namespace New

variable {A : Type*} [CommRing A] {R : Subring A} {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Integral matrices -/

lemma IsIntMatrix.det_mem {M : Matrix n n A} (hM : IsIntMatrix R M) : M.det ∈ R := by
  let N : Matrix n n R := fun i j ↦ ⟨M i j, hM i j⟩
  have h_det : N.det = M.det := R.subtype.map_det N
  simp [← h_det]

/-! ### The generalised index for an adelic pair -/

/-! ### Indices of lattices -/

end New

end GeneralisedIndex
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.Ideles
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Finite ideles, principal ideles and the class group; finite index of open subgroups

The finite ideles of a number field `K` are the units `(𝔸f K)ˣ` of the finite adeles. They embed in
the units of the adeles `New.𝔸 K`, the pairs of a map `NumberField.InfinitePlace K → ℂ` and a finite
adele, with component `1` at the infinite places. `New.FinPlace K` is the set of finite places, and
`New.LocField v` is the completion at `v`. The file defines principal, local and S-unit ideles and
proves their basic properties. It then relates the finite ideles to fractional ideals and the class
group, and deduces that every open subgroup containing the totally positive elements of `Kˣ` has
finite index.

## Main definitions and results

* `New.principalIdele`, `New.locIdele`, `New.ideleAt`: the principal idele of an element of `Kˣ`,
  the idele with one given component and `1` elsewhere, and the component at a place.
* `New.idelesUnitOff`: the ideles that are units outside `S`; open (`New.isOpen_idelesUnitOff`), and
  compact for `S = ∅` (`New.isCompact_idelesUnitOff_empty`).
* `New.exists_idele_divisor_hom`: the divisor map, with kernel the ideles that are units everywhere.
* `New.exists_idele_classGroup_hom`: a map to the class group whose kernel is `Kˣ` times these
  units.
* `New.exists_sup_idelesUnitOff_eq_top`: for a suitable finite `S`, every idele is a principal idele
  times a unit outside `S`.
* `New.finiteIndex_idele_subgroup_of_isOpen`: an open subgroup that contains the totally positive
  elements of `Kˣ` has finite index.

Notions from other files:
* `New.Ô K`: the integral finite adeles, whose component at every place lies in its ring of
  integers; `New.uniformizer w` is a chosen uniformiser of the completion at `w`.
* `S.unit K` (Mathlib): the `S`-units, the `x` in `Kˣ` of valuation `1` at every finite place
  outside `S`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

/-!
## Finite ideles: principal and local ideles, S-unit ideles, positivity

`New.mem_of_locIdele_mem` and `New.eventually_unramified` rest on
`New.exists_finset_cover_mulSupport_ideleAt`, which comes from the compactness of
`New.idelesUnitOff ∅`.
-/

section Ideles

open _root_.IsDedekindDomain _root_.Set _root_.Units _root_.IsDedekindDomain.FiniteAdeleRing

namespace New

variable {K : Type*} [Field K] [NumberField K]

/-! ### Principal ideles, local ideles, components and ideles that are units outside `S` -/

variable (S : Set (FinPlace K)) (a : (𝔸f K)ˣ) (v : FinPlace K)

/-- For a finite place v, the homomorphism from K_v^× to the units of `New.𝔸 K` placing the element
at v and 1 at all other places, finite and infinite. -/
def locFullIdele : (LocField v)ˣ →* (𝔸 K)ˣ := finIdeleIncl.comp (unitsMapNonUnital (singleAdele v))

/-! ### First properties: membership, openness and compactness -/

/-! ### Approximating an idele by finitely many components -/

/-! ### Totally positive elements -/

end New

end Ideles

/-!
## Ideles, fractional ideals and the class group

Here `v` is `Valued.v`, the multiplicative valuation of a completion, so the order of an element
at a place is `-log (v _)`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.IdeleModulus
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The module of an idele, Haar measure scaling and the norm map on finite adeles

This file studies the module of an idele of a number field `E`, its relation to Haar measure, and
its behaviour under norms. Here `New.𝔸 E` has one copy of `ℂ` for each infinite place. The module
`New.ideleAbs` is therefore the product of the squared norms at the infinite places and of the norms
at the finite places. The generalised index `New.genIndex a` of a finite idele, defined through the
scaling of Haar measure, is the inverse of its module; it is `[Ô : a Ô]` when `a` is integral. For
an extension `L / K` of number fields, the algebra norm `New.adeleNorm` on finite adeles preserves
the module.

## Main definitions and results

* `New.ideleAbs`: the module is multiplicative, and it is a continuous positive character
  (`New.continuous_ideleAbs`, `New.ideleAbs_pos`).
* `New.ideleAbs_toAdele`: the product formula for the diagonal embedding `New.toAdele`, for a
  totally complex `E`.
* `New.finIdeleAbs`: the module `∏ ‖x_w‖` of a finite idele; `New.finIdeleAbs_principalIdele` is the
  finite part of the product formula.
* `New.genIndex_eq_inv_finIdeleAbs`, `New.genIndex_eq_inv_norm`: for a finite idele, or an element
  of `E_wˣ`, the index `New.genIndex` is the inverse of its module.
* `New.map_mulVec_haar_finAdele`, `New.volume_map_mulVec_adele`, `New.volume_map_mul_mul_adele`:
  pushing Haar measure forward along `x ↦ a x` or `x ↦ a x b` divides it by the module of the
  determinant of that map.
* `New.finIdeleAbs_adeleNorm`: the norm keeps the module `New.finIdeleAbs` of a finite idele.

Notions from other files:
* `New.𝔸f E`, `New.Ô E`: the finite adeles of `E`, and the subring of those that are integral at
  every finite place.
* `New.FinPlace E`, `New.LocField w`: the finite places of `E` and the completion `E_w`; `w.q` is
  the order of the residue field at `w`, and `w.below K` is the place of a subfield `K` below `w`.
* `New.locIdele w x`: the finite idele with component `x` at `w` and `1` elsewhere.
* `New.idelesUnitOff S`: the finite ideles that are units at all places outside `S`.
* `New.genIndex a`: the inverse of the factor by which multiplication by a unit `a` scales Haar
  measure, and `0` for a non-unit.

## Relation to the literature

Known result: the module of an idele, the product formula and the scaling of Haar measure.

Part of a known result: functoriality of ideles under the norm map, restricted here to the module
and to supports.
-/

/-!
## The module of an idele and the product formula

* `New.ideleAbs_star`, `New.ideleAbs_eq_one_of_mem_unitary`: for a CM field, the module is invariant
  under conjugation, and unitary ideles have module `1`.
-/

section AdelicAbs

open _root_.NumberField _root_.NumberField.FinitePlace _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.Valued

namespace New

variable {E : Type*} [Field E] [NumberField E] {x : (𝔸 E)ˣ}

/-- The product formula: for a totally complex `E`, the principal idele of an element of `Eˣ` (its
image under the diagonal embedding `toAdele`) has module `1`. The class `PlaceEmbedding E` chooses
a complex embedding for each infinite place. -/
lemma ideleAbs_toAdele [IsTotallyComplex E] [PlaceEmbedding E] (x : Eˣ) :
    ideleAbs (E := E) (x.map (toAdele (E := E))) = 1 :=
  calc
    _ = (∏ w : InfinitePlace E, w x ^ w.mult) * ∏ᶠ w : FinPlace E, ‖algebraMap E (𝔸f E) x w‖ := by
      simp [ideleAbs_apply, ← InfinitePlace.apply]
    _ = 1 := by rw [finprod_norm_algebraMap_apply, prod_abs_eq_one x.ne_zero]

variable [IsCMField E]

/-- For a CM field `E`, a unitary idele `x` (one with `star x * x = 1`) has module `1`. -/
lemma ideleAbs_eq_one_of_mem_unitary (hx : (x : 𝔸 E) ∈ unitary (𝔸 E)) : ideleAbs x = 1 := by
  have h_norm : star x * x = 1 := Units.ext (Unitary.star_mul_self_of_mem hx)
  have h_sq : ideleAbs x ^ 2 = 1 := by simpa [sq] using congrArg ideleAbs h_norm
  exact (pow_eq_one_iff_of_nonneg ideleAbs_pos.le two_ne_zero).1 h_sq

end New

end AdelicAbs

/-!
## Scaling of Haar measure by the module

The index `New.genIndex` is first compared with the module. Both are multiplicative, so at a single
place `w` it is enough, by `New.eq_norm_inv_of_uniformizer`, to treat uniformisers, whose index is
the order `w.q` of the residue field.

Conventions: `v` is the multiplicative valuation, `exp (-1)` on uniformisers.
-/

section AdelicModulus

open _root_.NumberField _root_.Fintype _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.RingHom _root_.GRHReadable.Matrix _root_.Matrix _root_.Prod _root_.Measure _root_.MeasureTheory.Measure _root_.WithZero _root_.Valued _root_.LinearMap _root_.MeasureTheory.Measure.LinearMap _root_.Units _root_.NumberField.Units _root_.Valuation _root_.Valuation.IsUniformizer _root_.Valuation.IsRankOneDiscrete _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.NumberField.FinitePlace _root_.Algebra

namespace New

variable {E n : Type*} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {w : FinPlace E}

/-! ### Valuations and absolute values at a finite place -/

/-- For finite adeles `a`, `b` there is an idempotent `e` of `Ô`, the ring of integral finite
adeles, such that both lie in the `Ô`-module generated by the patch `a - e * (a - b)`
(`New.IsValuationPair`). -/
lemma isValuationPair_Ô : IsValuationPair (Ô E) := by
  -- The idempotent `idem S` is `1` at the places in `S` and `0` elsewhere.
  -- Patch along the places where `v (a w) ≤ v (b w)`: the patch is `b w` there and `a w` elsewhere,
  -- so at each place it has the larger of the two valuations.
  intro a b
  let S : Set (FinPlace E) := {w | v (a w) ≤ v (b w)}
  have h_idem : idem S * idem S = idem S := DFunLike.ext _ _ fun w ↦ by simp [idem_apply]
  have h_le (w : FinPlace E) :
      v (a w) ≤ v ((a - idem S * (a - b)) w) ∧ v (b w) ≤ v ((a - idem S * (a - b)) w) := by
    by_cases hw : v (a w) ≤ v (b w) <;> simp [S, hw, le_of_not_ge]
  refine ⟨⟨idem S, idem_mem_Ô S⟩, h_idem, ?_⟩
  change Ô E ∙ a ⊔ Ô E ∙ b ≤ Ô E ∙ (a - idem S * (a - b))
  simpa [exists_eq_mul_iff_v_le] using forall_and.1 h_le

/-! ### The module of a finite idele -/

/-! ### The generalised index as the inverse of the module -/

/-! ### Linear maps and Haar measure -/

/-- For a finite index type `n` and `a` in `GL_n` of the finite adeles, `x ↦ a x` pushes a Haar
measure `μ` on vectors forward to `μ` divided by the module `New.finIdeleAbs` of the finite idele
`det a`. -/
lemma map_mulVec_haar_finAdele (μ : Measure (n → 𝔸f E)) [IsAddHaarMeasure μ] (a : GL n (𝔸f E)) :
    μ.map (fun x : n → 𝔸f E ↦ a.val *ᵥ x) = ENNReal.ofReal (finIdeleAbs a.det)⁻¹ • μ := by
  -- `a` scales Haar measure on vectors as `det a` does on the finite adeles.
  calc μ.map (fun x : n → 𝔸f E ↦ a • x)
    _ = ENNReal.ofReal (distribHaarChar (n → 𝔸f E) a : ℝ)⁻¹ • μ :=
      map_smul_eq_inv_distribHaarChar_smul a
    _ = ENNReal.ofReal (genIndex a.det.val) • μ := by
      rw [inv_distribHaarChar_GL_eq_genIndex_det isOpen_Ô isCompact_Ô isValuationPair_Ô,
        GeneralLinearGroup.val_det_apply]
    _ = ENNReal.ofReal (finIdeleAbs a.det)⁻¹ • μ := by rw [genIndex_eq_inv_finIdeleAbs]

end New

end AdelicModulus

/-!
## The generalised index of a field element

* `New.genIndex_natCast`: for a natural number `k` and a CM field `E` it is `(k ^ r) ^ 2`, with
  `r` the number of infinite places of `E`.
-/

/-!
## The norm map on finite adeles

For an extension `L / K` of number fields the finite adeles of `L` are a finite free module over
those of `K` (`New.adeleBasis`), so they have an algebra norm `New.adeleNorm`. It is continuous and
extends the field norm, so identities can be checked on the dense field.
-/

/-!
## Preservation of the module by the norm, and local norms

* `New.norm_localNorm`, `New.v_localNorm`: for an idele with one component `y` at `w`
  (`New.locIdele`), the norm at the place below has absolute value `‖y‖` and valuation `v y ^ f`,
  where `f` is the residue degree.

The local statements follow from the global one, which rests on the product formula and the
finiteness of the class group.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Analysis.HolomorphicIntegrals
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Strong operator integrals, analyticity of parameter integrals, and Hua's integral bound

In the strong integral, operator-valued functions are integrated vector by vector, so no
measurability in the operator norm is needed. In the results on analytic families, E is a
finite-dimensional complex normed space, K a compact R₁ space and f : E → K → ℂ a family of
functions on K with parameter in E. The file also contains the Schwarz lemma in normed spaces,
holomorphy of dominated parameter integrals, a uniqueness result for analytic functions along
submersions, and Euler's beta integral together with Hua's bound for negative powers of
determinants.

## Main definitions and results

* `New.strongIntegral`: the operator `x ↦ ∫ y, F y x ∂μ`, when this map is a bounded operator.
* `New.DiscreteSeries.IsAnalyticFamily`: the map x ↦ f(x, ·) into the Banach space C(K, ℂ) is
  analytic at a point.
* `New.DiscreteSeries.IsAnalyticFamily.analyticAt_integral`: then x ↦ ∫ f(x, k) dμ(k) is analytic,
  for a finite Borel measure μ.
* `New.analyticAt_of_eventually_differentiableAt`: a map between finite-dimensional complex spaces
  that is differentiable near p is analytic at p.
* `New.eventually_differentiableAt_integral`: an integral of holomorphic functions of a parameter in
  a finite-dimensional space, dominated by an integrable function, is holomorphic.
* `New.hua_integral_le`: Hua's bound for the integral of a negative power of `|det (M + Yᴴ Y)|`,
  where `Y = X S + A`, over the rows of `X`, one row at a time;
  `New.lintegral_norm_det_add_inv_pow_le` is a cruder form for `Y = S X + c` and at least seven
  columns.

## Relation to the literature

Known result: an upper bound for Hua's determinant integral. The integral is bounded only from
above, with an affine change of the rows, instead of being computed exactly. Source: Hua, Harmonic
Analysis of Functions of Several Complex Variables in the Classical Domains, AMS 1963.
-/

/-! ## The strong integral of a family of bounded operators -/

/-!
## Analytic maps into C(K, ℂ) and analyticity of differentiable maps

The idea is Cauchy's formula in one coordinate at a time, the circle being adjoined to K.
The strong integral `New.strongIntegral` serves here as the functional f ↦ ∫ f dμ on C(K, ℂ)
(`New.strongIntegral_eval`).
-/

namespace New

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Metric _root_.ContinuousMap _root_.MeasureTheory.ContinuousMap _root_.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.AbstractMeasure

variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {p : E} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]
  {f : E → K → ℂ}

/-- Let E be a finite-dimensional complex normed space, K a compact R₁ space and f : E → K → ℂ. If,
for all x near p ∈ E and all k ∈ K, f is jointly continuous at (x, k) and f(·, k) is complex
differentiable at x, then x ↦ f(x, ·) is analytic at p as a map to C(K, ℂ). The two hypotheses of
`New.isAnalyticFamily_of_continuousAt_of_differentiableAt` are here joined in one. -/
lemma isAnalyticFamily_of_differentiable [R1Space K]
    (hf : ∀ᶠ x : E in nhds p, ∀ k : K,
      ContinuousAt f.uncurry (x, k) ∧ DifferentiableAt ℂ (fun z : E ↦ f z k) x) :
    DiscreteSeries.IsAnalyticFamily f p :=
  isAnalyticFamily_of_continuousAt_of_differentiableAt (hf.mono fun _ hx k ↦ (hx k).1)
    (hf.mono fun _ hx k ↦ (hx k).2)

end New

/-! ## The Schwarz lemma, holomorphic parameter integrals, Mellin integrals -/

/-!
## Submodules as complex normed spaces

A submodule of a complex normed space is a normed space over ℂ, for the seminormed group structure
that comes from its normed group structure.
-/

/-! ## Analytic functions vanishing on the image of a submersion -/

/-!
## Euler's beta integral and Hua's integral bound

The integrals are lower Lebesgue integrals with values in `[0, ∞]`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ComplexTheta.DimensionFormula
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.thetaSpace end GRHReadable.New.thetaSpace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta functions on complex tori: dimension formula, base points, multipliers

This file treats Appell–Humbert data `(B, χ)` with positive Riemann form `E` for a full lattice
`L` in a finite-dimensional complex space `V`. It proves the convergence of theta series and the
existence of a nonzero theta function. It proves that the square of the dimension of the space of
theta functions equals the index of `L` in its dual lattice, and that the twisted translations by
the dual lattice act irreducibly. It shows that multiples of a positive type have no base point.
It also defines the canonical multiplier and the normalised translations.

## Main definitions and results

* `New.IsAppellHumbert.finrank_sq_eq_relIndex`: for Appell–Humbert data with positive `E`,
  `(dim thetaSpace)² = [dual : L]`, the dimension is positive, and the twisted translations by the
  dual lattice span all endomorphisms of the space of theta functions; so the space is irreducible
  (`New.IsAppellHumbert.thetaSpace_le_of_thetaShift_mem`, `New.IsAppellHumbert.schur_lemma`).
* `New.IsAppellHumbert.exists_mem_thetaSpace_nsmul_apply_ne_zero`: for Appell–Humbert data with
  positive `E` and `n ≥ 2` the theta functions of type `(n B, χ ^ n)` have no common zero.
* `New.ThetaTori.canonicalMultiplier`, `New.ThetaTori.normalizedShift`: a canonical multiplier
  `exp (πi E(b x, x))` for a linear map `b`, and the twisted translations divided by it, which, for
  Appell–Humbert data and `b` with `E (b u) w = E u w - E u (b w)`, obey a Heisenberg law
  (`New.IsAppellHumbert.normalizedShift_normalizedShift`).

Notions from other files:
* `New.RealComplexForm.thetaSpace`: the entire `f` with
  `f (z + l) = χ l * exp (B l z + B l l / 2) * f z` for `l ∈ L`.
* `New.RealComplexForm.thetaShift`: translation by `a` twisted by `exp (-(B a z + B a a / 2))`.
* `New.RealComplexForm.dualLattice`: the `v` in `V` with `E(v, l)` an integer for all `l` in `L`.

## Relation to the literature

Frobenius' dimension formula and irreducibility of the theta group. Here the statement is
basis-free, with the square of the dimension equal to the index of the lattice in its dual. It is
proved together with irreducibility from a theta kernel on the torus without a symplectic basis, and
the orthogonality relation and the absence of base points follow. Source: G. Frobenius, Über die
Grundlagen der Theorie der Jacobischen Functionen, Crelle 97 (1884); Birkenhake–Lange, Complex
Abelian Varieties, 3.2.7, 4.1.5, 6.4; survey of proofs in D. Bump, A. Pekker, Proc. AMS 130 (2002)
3473–3481.

See also `Lib.Shimura.Uniformisation.AppellHumbert`.
-/

noncomputable section

namespace New

open _root_.FourierTransform _root_.Complex _root_.Module _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.QuotientAddGroup _root_.Fintype _root_.Quotient _root_.Module.Quotient _root_.QuotientAddGroup.Quotient _root_.LinearMap.BilinForm _root_.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.ComplexConjugate _root_.IsZLattice

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L] {B : ThetaTori.LatticeForm L}
  {χ f : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B] (hf : f ∈ B.thetaSpace χ)

include hB hf

omit hp

omit hf

/-! ### Convergence of theta series -/

include hp

/-- For Appell–Humbert data (B, χ) with positive Riemann form (instances `hB`, `hp`), `L` has finite
index in its dual lattice, as both are full lattices. -/
lemma IsAppellHumbert.finite_dualLattice_quotient :
    Finite (B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup) := by
  refine (finiteQuotient_iff _).mpr ?_
  simp [ZLattice.rank ℝ, (submoduleOfEquivOfLe hB.le_dualLattice).finrank_eq]

omit [IsFullRankLattice L] hp in
/-- The integrand `pairingIntegrand s t b` is continuous and periodic under `L`. -/
lemma isContPeriodic_pairingIntegrand {n : ℕ}
    (s t : Fin n → B.thetaSpace χ) (b : V) :
    IsContPeriodic L.toAddSubgroup (pairingIntegrand s t b) := by
  refine ⟨?_, fun l hl x ↦ ?_⟩
  · have shift_cont := continuous_uncurry_thetaShift (B := B) (χ := χ)
    unfold pairingIntegrand
    fun_prop
  -- Translating by `l ∈ L` multiplies every translate of a theta function by one scalar `c`, and
  -- `conj c * c = ‖c‖ ^ 2 = 1`.
  let c : ℂ := exp (-(Real.pi * I * B.riemannForm x l)) * χ l
  have h_shift (f : B.thetaSpace χ) : B.thetaShift (l + x) f = c • B.thetaShift x f := by
    rw [add_comm l x]
    exact hB.thetaShift_add_eq_smul_of_mem f.prop x hl
  have h_norm_c : ‖c‖ = 1 := by simp [c, norm_exp, hB.norm_eq_one l hl]
  have h_conj_mul : conj c * c = 1 := by simp [conj_mul', h_norm_c]
  simp [pairingIntegrand, h_shift, mul_mul_mul_comm _ (conj _), h_conj_mul]

/-- The mean over `V ⧸ L` of `pairingIntegrand s t b`; at `b = 0` it is the inner product of the
tuples `s` and `t` of theta functions. -/
def pairingMean {n : ℕ} (s t : Fin n → B.thetaSpace χ) (b : V) : ℂ :=
  quotMean L.toAddSubgroup (pairingIntegrand s t b)

omit hp in
/-- The mean `pairingMean s t` is holomorphic in `b`. -/
lemma differentiable_pairingMean {n : ℕ} (s t : Fin n → B.thetaSpace χ) :
    Differentiable ℂ (pairingMean s t) := by
  -- `T = linearPartForm B` is symmetric, so `b ↦ T b b` is holomorphic; `fun_prop` below uses
  -- `T_symm` and `shift_cont`.
  have T_symm {u v : V} : linearPartForm B u v = linearPartForm B v u :=
    congrArg (fun z : ℂ ↦ I / 2 * z) (hB.linearPart_symm u v)
  have shift_cont (f : B.thetaSpace χ) : Continuous ↿(fun u : V ↦ B.thetaShift u f) :=
    continuous_uncurry_thetaShift f
  -- By periodicity the integrand does not depend on the representative of a class of `V ⧸ L`.
  have h_out (c x : V) : pairingIntegrand s t c (QuotientAddGroup.mk x : V ⧸ L.toAddSubgroup).out =
      pairingIntegrand s t c x :=
    (isContPeriodic_pairingIntegrand s t c).apply_out_mk x
  -- The integrand at representatives is continuous in `(b, q)` and holomorphic in `b`.
  have h_cont (a : V) (q : V ⧸ L.toAddSubgroup) :
      ContinuousAt
        (Function.uncurry fun (c : V) (q : V ⧸ L.toAddSubgroup) ↦ pairingIntegrand s t c (out q))
        (a, q) := by
    refine ((isQuotientMap_mk _).continuous_lift_prod_right ?_).continuousAt
    simp only [Function.uncurry_apply_pair, h_out]
    simp only [pairingIntegrand]
    fun_prop
  have h_diff (a : V) (q : V ⧸ L.toAddSubgroup) :
      DifferentiableAt ℂ (fun c : V ↦ pairingIntegrand s t c (out q)) a := by
    have t_diff (i : Fin n) := differentiable_of_mem_thetaSpace (t i).prop
    simp only [pairingIntegrand]
    fun_prop
  -- Hence the integrand is an analytic family, and its mean over `V ⧸ L` is analytic.
  exact fun b ↦ ((isAnalyticFamily_of_differentiable
    (.of_forall fun a q ↦ ⟨h_cont a q, h_diff a q⟩)).analyticAt_integral _).differentiableAt

omit hp in
/-- Swapping the tuples and the sign of `b` conjugates `pairingMean`, the mean over `V ⧸ L` of
`pairingIntegrand s t b`. -/
lemma pairingMean_neg {n : ℕ} (s t : Fin n → B.thetaSpace χ) (b : V) :
    pairingMean t s (-b) = conj (pairingMean s t b) := by
  -- After translating the mean by `b`, the integrands agree up to conjugation: the theta values
  -- match, and so do the exponents, written here as they appear after unfolding.
  have h_exponent (x : V) :
      (I / 2 * B (I • b) b + I / 2 * I * B b b) / 2 +
          (-((conj (B x x) + conj (B x b) + (conj (B b x) + conj (B b b))) / 2) +
            (-((B x x + B x b + (B b x + B b b)) / 2) + (B b b + B x b))) =
        (-(I / 2 * conj (B (I • b) b)) + I / 2 * I * conj (B b b)) / 2 +
          (-(B x x / 2) + (-(conj (B x x) / 2) + -conj (B x b))) := by
    apply Complex.ext
    · -- real parts: `Re (B x b) = Re (B b x)`
      simp [hB.re_symm]
      ring
    · -- imaginary parts: `Re (B (I • b) b) = Re (B b (I • b)) = -Im (B b b)`
      simp [hB.re_symm, neg_div]
      ring
  have h_integrand (x : V) :
      pairingIntegrand t s (-b) (x + b) = conj (pairingIntegrand s t b x) := by
    simp [pairingIntegrand, linearPartForm, mul_sum, thetaShift_apply_apply, ← exp_conj,
      ← mul_assoc, mul_right_comm _ (conj _), conj_ofNat, ← exp_add, neg_div, map_sum,
      add_comm b x, h_exponent]
  calc pairingMean t s (-b)
      = quotMean L.toAddSubgroup fun x ↦ pairingIntegrand t s (-b) (x + b) :=
        (quotMean_translate (isContPeriodic_pairingIntegrand t s (-b)) b).symm
    _ = quotMean L.toAddSubgroup fun x ↦ conj (pairingIntegrand s t b x) := by
        simp only [h_integrand]
    _ = conj (pairingMean s t b) := by simp [pairingMean, quotMean, ← integral_conj]

omit hp in
/-- Liouville's theorem applied to the mean `m = pairingMean`: if `m s t 0 = 0`, then `m t s`
vanishes everywhere. -/
lemma pairingMean_eq_zero_of_eq_zero {n : ℕ}
    {s t : Fin n → B.thetaSpace χ} (h_zero : pairingMean s t 0 = 0) (b : V) :
    pairingMean t s b = 0 := by
  -- `exp (-m s t (-b) * m t s b) = exp (-‖m t s b‖ ^ 2)` is entire and bounded by `1`, so it keeps
  -- its value `1` at `b = 0`.
  have h_entire : Differentiable ℂ fun b ↦ exp (-pairingMean s t (-b) * pairingMean t s b) :=
    (((differentiable_pairingMean s t).comp differentiable_id.neg).neg.mul
      (differentiable_pairingMean t s)).cexp
  have h_bound (c : V) : ‖exp (-pairingMean s t (-c) * pairingMean t s c)‖ ≤ 1 := by
    simp [pairingMean_neg, mul_nonneg, conj_mul', sq, norm_exp]
  have h_const : exp (-pairingMean s t (-b) * pairingMean t s b) =
      exp (-pairingMean s t (-0) * pairingMean t s 0) :=
    h_entire.apply_eq_apply_of_bounded
      (isBounded_iff_forall_norm_le.mpr ⟨1, Set.forall_mem_range.mpr h_bound⟩) b 0
  simpa [pairingMean_neg, h_zero, conj_mul', sq, norm_exp] using congrArg norm h_const

/-- Upper bound for the dimension. Let `(B, χ)` be Appell–Humbert data with positive Riemann form
for a full-rank lattice `L` in `V`. If there are `n` linearly independent theta functions `s i` of
type `(B, χ)`, then there is an injective `ℂ`-linear map from `n`-tuples of such theta functions to
the functions on the dual lattice `B.dualLattice` modulo `L`. -/
lemma IsAppellHumbert.exists_injective_to_dual_quotient {n : ℕ} {s : Fin n → B.thetaSpace χ}
    (hs : LinearIndependent ℂ s) :
    ∃ ψ : (Fin n → B.thetaSpace χ) →ₗ[ℂ]
        (B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup → ℂ),
      Function.Injective ψ := by
  let pairingAt (q : B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup) :
      (Fin n → B.thetaSpace χ) →ₗ[ℂ] ℂ :=
    { toFun t := pairingMean (thetaShiftEnd q.out ∘ s) t 0
      map_add' t t' := by
        -- The integrand is additive in `t`, and the integrands are integrable.
        have h_add (x : V) :
            pairingIntegrand (thetaShiftEnd q.out ∘ s) (t + t') 0 x =
              pairingIntegrand (thetaShiftEnd q.out ∘ s) t 0 x +
                pairingIntegrand (thetaShiftEnd q.out ∘ s) t' 0 x := by
          simp [pairingIntegrand, mul_add, sum_add_distrib]
        have h_per (u : Fin n → B.thetaSpace χ) :
            IsContPeriodic L.toAddSubgroup (pairingIntegrand (thetaShiftEnd q.out ∘ s) u 0) :=
          isContPeriodic_pairingIntegrand _ u 0
        simp only [pairingMean, quotMean, h_add]
        exact integral_add (h_per t).integrable_out (h_per t').integrable_out
      map_smul' c t := by
        unfold pairingMean pairingIntegrand
        simp [mul_left_comm, ← mul_sum] }
  refine ⟨.pi pairingAt, (injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_⟩
  -- Up to a non-zero factor, `pairingMean t (thetaShiftEnd a ∘ s) (b - a)` is the Fourier
  -- coefficient of `pairingIntegrand t s b` at the character of `a`; changing `a` by an element of
  -- `L` only changes the factor.
  have coef_zero (b : V) (a : B.dualLattice) :
      quotMean L.toAddSubgroup (fun x ↦ 𝐞 (B.riemannForm x a) * pairingIntegrand t s b x) =
        0 := by
    -- The chosen representative of the class of `a` is `a + l` with `l ∈ L`.
    obtain ⟨⟨l, hl : (l : V) ∈ L⟩, out_eq⟩ := mk_out_eq_add (L.submoduleOf _).toAddSubgroup a
    have inner_zero : pairingMean (thetaShiftEnd (a + l) ∘ s) t 0 = 0 := by
      rw [← out_eq]
      exact congrFun ht _
    have shifted : pairingMean t (thetaShiftEnd (a + l) ∘ s) (b - a) = 0 :=
      pairingMean_eq_zero_of_eq_zero inner_zero (b - a)
    -- Translating `s i` by `a + l` gives `χ l`, a phase and the translate by `a`; moving that past
    -- the translation by `x` gives the character `𝐞 (E(x, a))` (`thetaShift_comm`), and evaluating
    -- at `b - a` moves the argument back to `b`.
    have h_term (x : V) (i : Fin n) :
        B.thetaShift x ((thetaShiftEnd (a + l) ∘ s) i : V → ℂ) (b - a) =
          exp (-(Real.pi * I * B.riemannForm a l)) * χ l * 𝐞 (B.riemannForm x a) *
            exp (-(B a (b - a) + B a a / 2)) * B.thetaShift x (s i) b := by
      rw [Function.comp_apply, LinearMap.coe_restrict_apply, Submodule.coe_add,
        hB.thetaShift_add_eq_smul_of_mem (s i).prop (a : V) hl, map_smul, Pi.smul_apply,
        hB.thetaShift_comm x (a : V), Pi.smul_apply, thetaShift_apply_apply (a := (a : V)),
        sub_add_cancel, smul_eq_mul, smul_eq_mul]
      ring
    -- So the integrand is `c` times `𝐞 (E(x, a))` times the integrand for `s` at `b`.
    let c : ℂ := exp (linearPartForm B (b - a) (b - a) / 2) * exp (-(B a (b - a) + B a a / 2)) *
        (exp (-(Real.pi * I * B.riemannForm a l)) * χ l) / exp (linearPartForm B b b / 2)
    have hc_ne : c ≠ 0 := by simp [c, hB.ne_zero hl]
    have h_integrand : pairingIntegrand t (thetaShiftEnd (a + l) ∘ s) (b - a) =
        fun x ↦ c * (𝐞 (B.riemannForm x a) * pairingIntegrand t s b x) := by
      funext x
      simp only [pairingIntegrand, h_term, c, mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp
    have h_mean : c * quotMean L.toAddSubgroup
        (fun x ↦ 𝐞 (B.riemannForm x a) * pairingIntegrand t s b x) = 0 := by
      rwa [← quotMean_const_mul, ← h_integrand]
    exact (mul_eq_zero.mp h_mean).resolve_left hc_ne
  -- So `pairingIntegrand t s` vanishes, which says that `∑ i, conj (t i y) • s i = 0`.
  ext i y
  have relation : ∑ i, conj ((t i : V → ℂ) y) • s i = 0 := by
    ext x
    simpa [pairingIntegrand, thetaShift_apply_apply, mul_mul_mul_comm, ← mul_sum] using
      hp.isDualFamily.eq_zero_of_quotMean_mul_eq_zero (isContPeriodic_pairingIntegrand t s (x - y))
        (fun a _ ↦ coef_zero _ a) y
  simpa using Fintype.linearIndependent_iff.mp hs _ relation i

/-- For Appell–Humbert data with positive Riemann form, the space of theta functions has finite
dimension. -/
lemma IsAppellHumbert.finite_thetaSpace : Module.Finite ℂ (B.thetaSpace χ) := by
  -- The space embeds in the functions on the dual lattice modulo `L`, a finite group.
  obtain ⟨f, hf, hf_ne⟩ : ∃ f ∈ B.thetaSpace χ, f ≠ 0 := hB.exists_mem_thetaSpace_ne_zero
  have := hB.finite_dualLattice_quotient
  have h_indep : LinearIndependent ℂ ![(⟨f, hf⟩ : B.thetaSpace χ)] := by simpa using hf_ne
  obtain ⟨ψ, hψ_inj⟩ := hB.exists_injective_to_dual_quotient h_indep
  have h_finite_tuples : Module.Finite ℂ (Fin 1 → B.thetaSpace χ) := .of_injective ψ hψ_inj
  exact Finite.pi_iff.mp h_finite_tuples 0

/-- For Appell–Humbert data with positive Riemann form, the twisted translations
`New.IsAppellHumbert.thetaShiftEnd` by representatives of the dual lattice modulo `L` are linearly
independent endomorphisms of the space of theta functions. -/
lemma IsAppellHumbert.linearIndependent_thetaShiftEnd_out :
    LinearIndependent ℂ fun q : B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup ↦
      hB.thetaShiftEnd q.out := by
  -- They are simultaneous eigenvectors of the conjugations by all `thetaShiftEnd y`, for distinct
  -- characters `e q`.
  let N : AddSubgroup B.dualLattice := (L.submoduleOf B.dualLattice).toAddSubgroup
  let e (q : B.dualLattice ⧸ N) (y : B.dualLattice) : ℂ := B.riemannPhase q.out (y : V)
  have e_inj : e.Injective := by
    intro q q' h_eq
    -- Equal characters give `𝐞 (E (-q + q', y)) = 1` for all `y`, so `-q + q'` lies in `L`.
    refine out_equiv_out.mp (leftRel_apply.mpr (hp.isDualFamily.mem_of_forall_eq_one _ ?_))
    show ∀ y : B.dualLattice, (𝐞 (B.riemannForm ((-out q + out q' : B.dualLattice) : V) y) : ℂ) = 1
    intro y
    have h_phase : (𝐞 (B.riemannForm ((q.out : B.dualLattice) : V) y) : ℂ) =
        𝐞 (B.riemannForm ((q'.out : B.dualLattice) : V) y) :=
      congrFun h_eq y
    simp [neg_add_eq_sub, AddChar.map_sub_eq_div, h_phase]
  let conjugation (y : B.dualLattice) : End ℂ (End ℂ (B.thetaSpace χ)) :=
    .mulLeftRight ℂ (hB.thetaShiftEnd (-y), hB.thetaShiftEnd y)
  have eigen (q : B.dualLattice ⧸ N) :
      hB.thetaShiftEnd q.out ∈ ⨅ y, (conjugation y).eigenspace (e q y) := by
    -- `T(-y) T(y) = 1`, and `T(q) T(y) = e q y • T(y) T(q)` (`thetaShift_comm`): conjugating
    -- `T(q)` by `T(y)` multiplies it by `e q y`.
    have h_conj (y : B.dualLattice) (g : V → ℂ) :
        B.thetaShift (-(y : V)) (B.thetaShift q.out (B.thetaShift y g)) =
          e q y • B.thetaShift q.out g := by
      have h_inv (g : V → ℂ) : B.thetaShift (-y : V) (B.thetaShift y g) = g := by
        simp [hB.thetaShift_thetaShift]
      rw [hB.thetaShift_comm ((q.out : B.dualLattice) : V) (y : V), map_smul, h_inv]
    simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
    refine fun y ↦ LinearMap.ext fun g ↦ Subtype.ext ?_
    simpa [conjugation] using h_conj y g
  have shift_ne (q : B.dualLattice ⧸ N) : hB.thetaShiftEnd q.out ≠ 0 := by
    obtain ⟨f, hf, hf_ne⟩ : ∃ f ∈ B.thetaSpace χ, f ≠ 0 := hB.exists_mem_thetaSpace_ne_zero
    obtain ⟨w, hw⟩ : ∃ w : V, f w ≠ 0 := Function.ne_iff.mp hf_ne
    intro h_zero
    -- The translate of `f` would vanish at `w - q.out`, where it is a nonzero multiple of `f w`.
    have h_value := congrArg (fun T ↦ (T ⟨f, hf⟩ : V → ℂ) (w - q.out)) h_zero
    simp [thetaShift_apply_apply, hw] at h_value
  have indep : iSupIndep fun c : B.dualLattice → ℂ ↦ ⨅ y, (conjugation y).eigenspace (c y) :=
    iSupIndep.iInf _ fun y ↦ (conjugation y).eigenspaces_iSupIndep
  exact (indep.comp e_inj).linearIndependent _ eigen shift_ne

/-- For Appell–Humbert data with positive Riemann form, the index of `L` in its dual lattice is the
dimension of the endomorphism algebra of the space of theta functions. -/
lemma IsAppellHumbert.relIndex_dualLattice_eq_finrank_end :
    L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup =
      finrank ℂ (End ℂ (B.thetaSpace χ)) := by
  -- With `n` the dimension of the space of theta functions, independence of the translations gives
  -- index `≤ n ^ 2`, and the embedding of `n`-tuples gives `n ^ 2 ≤` index.
  let N : AddSubgroup B.dualLattice := (L.submoduleOf B.dualLattice).toAddSubgroup
  have := hB.finite_dualLattice_quotient
  have h_fintype_quot : Fintype (B.dualLattice ⧸ N) := Fintype.ofFinite (B.dualLattice ⧸ N)
  have h_finite : Module.Finite ℂ (B.thetaSpace χ) := hB.finite_thetaSpace
  have card_le : card (B.dualLattice ⧸ N) ≤ finrank ℂ (End ℂ (B.thetaSpace χ)) :=
    hB.linearIndependent_thetaShiftEnd_out.fintype_card_le_finrank
  -- A basis of the theta functions gives `n` independent ones, so the `n`-tuples embed.
  have h_embed :
      finrank ℂ (Fin (finrank ℂ (B.thetaSpace χ)) → B.thetaSpace χ) ≤
        finrank ℂ (B.dualLattice ⧸ N → ℂ) :=
    finrank_le_iff_exists_linearMap.mpr
      (hB.exists_injective_to_dual_quotient (finBasis ℂ (B.thetaSpace χ)).linearIndependent)
  have le_card : finrank ℂ (End ℂ (B.thetaSpace χ)) ≤ card (B.dualLattice ⧸ N) := by
    simpa [finrank_linearMap, finrank_pi_fintype] using h_embed
  calc L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup
    _ = card (B.dualLattice ⧸ N) := card_eq_nat_card.symm
    _ = finrank ℂ (End ℂ (B.thetaSpace χ)) := card_le.antisymm le_card

/-- For Appell–Humbert data with positive Riemann form, the square of the dimension of the space of
theta functions is the index of `L` in its dual lattice.

Known result: Frobenius' dimension formula. -/
lemma IsAppellHumbert.finrank_thetaSpace_sq :
    finrank ℂ (B.thetaSpace χ) ^ 2 = L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup := by
  have := hB.finite_thetaSpace
  simp [hB.relIndex_dualLattice_eq_finrank_end, sq, finrank_linearMap]

end New

/-!
## Multiples of a positive type have no base point

Throughout, `L` is a full lattice in a finite-dimensional complex space `V`, and `(B, χ)` are
Appell–Humbert data for `L` (`New.IsAppellHumbert`) whose Riemann form is positive
(`New.IsPosRiemann`).
-/

section BasePointFree

open _root_.GRHReadable.New _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.New.thetaSpace _root_.Complex

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L]
  {B : LatticeForm L} {χ : V → ℂ}

/-- For Appell–Humbert data (B, χ) with positive Riemann form and n ≥ 2, the theta functions of
type (nB, χⁿ) have no common zero. -/
lemma New.IsAppellHumbert.exists_mem_thetaSpace_nsmul_apply_ne_zero (hB : IsAppellHumbert B χ)
    [IsPosRiemann B] (z : V) (n : ℕ) (hn : n > 1) : ∃ f ∈ (n • B).thetaSpace (χ ^ n), f z ≠ 0 := by
  -- Take a nonzero theta function `f` of type `(B, χ)` and write the degree as `m + 1`, `m ≥ 1`.
  -- For any `a`, the product of the translates of `f ^ m` by `a` and of `f` by `-m a` has type
  -- `((m + 1) • B, χ ^ (m + 1))`. If all of these vanish at `z`, the product of two nonzero
  -- entire functions of `a` is zero.
  rcases n with _ | m
  · omega
  have hm_ne : m ≠ 0 := by omega
  obtain ⟨f, hf, hf_ne⟩ : ∃ f ∈ B.thetaSpace χ, f ≠ 0 := hB.exists_mem_thetaSpace_ne_zero
  have hf_diff : Differentiable ℂ f := differentiable_of_mem_thetaSpace hf
  by_contra! h_zero
  -- The two factors `exp (± 2 π i m E(l, a))` in the multiplier of the product cancel.
  have h_multiplier (a l : V) :
      (χ ^ m) l * (m • B).riemannPhase l a * (χ l * B.riemannPhase l (-(m : ℝ) • a)) =
        (χ ^ (m + 1)) l := by
    simp [exp_neg, field, pow_succ]
  have h_mem (a : V) : thetaShift (m • B) a (f ^ m) * thetaShift B (-(m : ℝ) • a) f ∈
      ((m + 1) • B).thetaSpace (χ ^ (m + 1)) := by
    refine (mul (thetaShift_mem (pow hf m) a) (thetaShift_mem hf _)).imp_right
      fun h_law l hl w ↦ ?_
    simp only [h_law l hl w, Pi.mul_apply, h_multiplier a l, ← succ_nsmul]
  -- At `z` the product is `f (z + a) ^ m * f (z - m a)` times a nonzero exponential.
  have h_mul : ((fun a ↦ f (z + a)) * fun a ↦ f (z + -(m : ℝ) • a)) = 0 := by
    funext a
    simpa [thetaShift_apply, hm_ne] using h_zero _ (h_mem a)
  have h_left : (fun a ↦ f (z + a)) ≠ 0 := (add_left_surjective z).injective_comp_right.ne hf_ne
  have h_surj : Function.Surjective fun a : V ↦ z + -(m : ℝ) • a :=
    (add_left_surjective z).comp (MulAction.surjective₀ (by simpa using hm_ne))
  have h_right : (fun a ↦ f (z + -(m : ℝ) • a)) = 0 :=
    eq_zero_of_differentiable_of_mul_eq_zero (by fun_prop) (by fun_prop) h_mul h_left
  exact h_surj.injective_comp_right.ne hf_ne h_right

end BasePointFree

/-!
## The canonical multiplier and normalised translations

* `New.ThetaTori.canonicalMultiplier`: for a linear map `b`, the multiplier `exp (π i E(b x, x))`,
  defined on all of `V`. By `New.ThetaTori.isAppellHumbert_canonicalMultiplier` it satisfies the
  Appell–Humbert conditions `New.IsAppellHumbert` if b + b* = 1 (adjoint for `E`), the real part of
  `B` is symmetric and `E(b L, L)` is integral.
* `New.ThetaTori.normalizedShift`: the twisted translation `New.RealComplexForm.thetaShift B x`
  divided by this multiplier. The theta functions are the entire functions fixed by it along `L`
  (`New.ThetaTori.mem_thetaSpace_iff_normalizedShift`). If b + b* = 1 and `B` admits some
  Appell–Humbert multiplier, it obeys the Heisenberg law
  `New.IsAppellHumbert.normalizedShift_normalizedShift`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Sigma.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.IsAppellHumbert end GRHReadable.New.IsAppellHumbert
namespace GRHReadable.PeriodPair end GRHReadable.PeriodPair
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sigma and Weierstrass functions, lattice invariants and lattices with complex multiplication

Let `L` be a period pair with lattice Λ, Weierstrass function ℘ and invariants g₂, g₃. The sigma
function `PeriodPair.σ` is built as an odd theta function for the form H(l, z) = (π/A)·l̄·z, where A
is the area of Λ; it differs from the classical sigma function by a factor exp(cz²). Its addition
formula and the description of the theta functions for twice the form give the duplication formula
of σ and the classical facts on ℘.

## Main definitions and results

* `New.IsAppellHumbert.theta_eq_zero_iff_mem_lattice`, `New.IsAppellHumbert.deriv_theta_ne_zero`,
  `New.IsAppellHumbert.thetaSpace_two_eq_span_pair`: a theta function f ≠ 0 for (H, χ) with
  f(0) = 0 has simple zeros exactly on Λ, and ℘f² and f² span the theta functions for (2H, χ²);
  `New.IsAppellHumbert.thetaSpace_two_eq_span` collects the three.
* `PeriodPair.σ`, `New.sigma_add_mul_sigma_sub`: for u and v outside Λ,
  σ(u + v)σ(u − v) = (℘(v) − ℘(u))σ(u)²σ(v)².
* `PeriodPair.exists_weierstrassP_eq_of_cubic`: every point of `y² = 4x³ - g₂x - g₃` is
  `(℘ z, ℘' z)`.
* `New.sigma_two_mul`: the duplication formula `σ(2z) = -℘'(z) σ(z)⁴`.
* `New.CMLattice d`: a lattice `Λ` with a point `t` of order two such that `℘''(t) = 2` and a
  square root `a₁` of `12 ℘(t)`. For `d ≠ 0` the lattice is also stable under multiplication by
  `New.quadInt d`, and neither `ω t` nor `ω̄ t` lies in it, where `ω = New.quadGen d`.
* `New.exists_lattice_eq_mul_tau`: every lattice is a(ℤτ + ℤ) with τ in the upper half plane.
* `New.g₂_eq_eisenstein`, `New.g₃_eq_eisenstein`, `New.g₂_pow_three_sub_g₃_sq_eq_discriminant`: g₂,
  g₃ and g₂³ − 27 g₃² of that lattice in terms of E₄(τ), E₆(τ) and Δ(τ).
* `New.exists_lattice_of_g₂_g₃`: conversely, every pair (a, b) with a³ − 27 b² ≠ 0 is (g₂, g₃) of a
  lattice (uniformization). The proof finds τ as a zero of a form of weight 12 that tends to 1 at
  the cusp: without a zero, its inverse would be a nonzero modular form of negative weight.

Notions from other files:
* `New.RealComplexForm.thetaSpace` Λ B χ: the entire f with f(z + l) = χ(l)·exp(B(l, z) + B(l,
  l)/2)·f(z) for l ∈ Λ. A `New.ThetaTori.LatticeForm Λ` is a form B that carries Λ in its type.
* `New.RealComplexForm.riemannForm`: the Riemann form of B, E(u, v) = Im(B(u, v) − B(v, u))/(2π).
* `New.IsAppellHumbert`: Appell–Humbert data: Re B is symmetric, and on Λ one has |χ| = 1 and
  χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)).

## Relation to the literature

Known result: Sigma and theta functions of a lattice, their addition and doubling formulas, and
uniformisation. Here sigma is the odd section of a canonical factor of automorphy rather than a
product, and the origin is moved to a point of order two. Uniformisation comes from the vanishing of
modular forms of negative weight. Source: J. Silverman, The Arithmetic of Elliptic Curves, VI, and
Advanced Topics (1994), I.5; A. Weil, Elliptic Functions according to Eisenstein and Kronecker
(1976); for uniformisation, A. Sutherland, 18.783 Lecture 15 (2023), Cor. 15.12.
-/

noncomputable section

/-!
## The sigma function of a lattice and its addition formula

The sigma function is not defined by the Weierstrass product.
-/

section SigmaFunction

open _root_.Complex _root_.ComplexConjugate _root_.Module _root_.Basis _root_.Module.Basis _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.Submodule _root_.GRHReadable.New _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Set _root_.GRHReadable.New.IsAppellHumbert

variable (L : PeriodPair) {m : ℕ} {χ f g : ℂ → ℂ}

open _root_.PeriodPair in
/-- Two entire functions `f` and `g` that agree off the translate `-t + L.lattice` of the lattice
of `L` agree everywhere. -/
lemma PeriodPair.eq_of_eq_off_lattice (t : ℂ) (hf_diff : Differentiable ℂ f)
    (hg_diff : Differentiable ℂ g) (h_eq : ∀ z : ℂ, z + t ∉ L.lattice → f z = g z) :
    ∀ z : ℂ, f z = g z := by
  -- The exceptional set is countable, so its complement is dense; the set where `f = g` is closed.
  have h_dense : Dense (range fun l : L.lattice ↦ (l : ℂ) - t)ᶜ :=
    (countable_range _).dense_compl ℝ
  exact congrFun <| hf_diff.continuous.ext_on h_dense hg_diff.continuous fun z hz ↦
    h_eq z fun h_mem ↦ hz ⟨⟨z + t, h_mem⟩, add_sub_cancel_right z t⟩

namespace New

lemma sigmaSign_neg (w : ℂ) : sigmaSign L (-w) = sigmaSign L w := by
  classical
  simp [sigmaSign, neg_div]

lemma two_nsmul_hermitianForm_apply (l z : ℂ) :
    (2 • L.hermitianForm) l z = 2 * L.hermitianForm l z := by
  simp [-hermitianForm_apply]

/-- For some `k = ±1` the Riemann form of `L.hermitianForm` takes the value `k` at the two
periods. -/
lemma exists_riemannForm_periods_eq_sign :
    ∃ k ∈ ([1, -1] : List ℤ), L.hermitianForm.riemannForm L.ω₁ L.ω₂ = k := by
  -- The value is `Im (conj ω₁ * ω₂)` divided by its absolute value, the area.
  have abs_im : |(conj L.ω₁ * L.ω₂).im| = L.area := rfl
  simpa [riemannForm_hermitianForm, div_eq_iff (area_pos L).ne'] using eq_or_eq_neg_of_abs_eq abs_im

lemma half_mem_lattice_iff_even (m n : ℤ) :
    (m * L.ω₁ + n * L.ω₂) / 2 ∈ L.lattice ↔ Even m ∧ Even n := by
  have split : (m * L.ω₁ + n * L.ω₂) / 2 = (m / 2 : ℚ) * L.ω₁ + (n / 2 : ℚ) * L.ω₂ := by
    simp [field]
  rw [split, L.mul_ω₁_add_mul_ω₂_mem_lattice]
  simp [even_iff_two_dvd, ← Rat.den_div_intCast_eq_one_iff]

variable {L}

open scoped _root_.Classical in
/-- The form H(l, z) = (π/A)·l̄·z and the multiplier `New.sigmaSign` are Appell–Humbert data
for the lattice. -/
instance isAppellHumbert_hermitianForm : IsAppellHumbert L.hermitianForm (sigmaSign L) where
  re_symm u v := by simp [field]
  norm_eq_one l _ := by simp [sigmaSign, apply_ite]
  semicharacter l hl m hm := by
    -- Write `l` and `m` in the basis `ω₁, ω₂`; the Riemann form is their determinant times
    -- `k = ±1`, so both sides depend only on the parities of the coordinates.
    obtain ⟨a, b, rfl⟩ := mem_lattice.1 hl
    obtain ⟨c, d, rfl⟩ := mem_lattice.1 hm
    obtain ⟨k, hk, h_riem⟩ := exists_riemannForm_periods_eq_sign L
    have h_det : L.hermitianForm.riemannForm (c * L.ω₁ + d * L.ω₂) (a * L.ω₁ + b * L.ω₂) =
        ((c * b - d * a) * k : ℤ) := by
      rw [Int.cast_mul, ← h_riem]
      simp [riemannForm_hermitianForm]
      ring
    have h_sum : (a * L.ω₁ + b * L.ω₂ + (c * L.ω₁ + d * L.ω₂)) / 2 ∈ L.lattice ↔
        Even (a + c) ∧ Even (b + d) := by
      rw [← half_mem_lattice_iff_even]
      push_cast
      ring_nf
    have hk_odd : ¬ Even k := by fin_cases hk <;> simp
    have h_parity : ((if Even (a + c) ∧ Even (b + d) then 1 else -1) : ℂ) =
        (if Even a ∧ Even b then 1 else -1) * (if Even c ∧ Even d then 1 else -1) *
          (if Even ((c * b - d * a) * k) then 1 else -1) := by
      grind [Int.even_add, Int.even_sub]
    rw [h_det, ofReal_intCast, mul_comm (_ * I), exp_int_mul, exp_pi_mul_I]
    simpa only [sigmaSign, h_sum, half_mem_lattice_iff_even, neg_one_zpow_eq_ite] using h_parity

/-- The Riemann form `E` of `L.hermitianForm` is positive: `E(u, iu) > 0` for every `u ≠ 0`. -/
instance instIsPosRiemannComplexHermitianForm : IsPosRiemann L.hermitianForm := ⟨by simp [← normSq_apply, riemannForm_hermitianForm]⟩

/-- Expansion of `w` in the periods through the Riemann form `E` of `L.hermitianForm`:
`E(ω₁, ω₂) w = E(w, ω₂) ω₁ - E(w, ω₁) ω₂`. -/
lemma riemannForm_periods_mul_eq_sub (L : PeriodPair) (w : ℂ) :
    (L.hermitianForm.riemannForm L.ω₁ L.ω₂ : ℂ) * w =
      L.hermitianForm.riemannForm w L.ω₂ * L.ω₁ - L.hermitianForm.riemannForm w L.ω₁ * L.ω₂ := by
  apply Complex.ext <;> simp [riemannForm_hermitianForm] <;> ring

/-- Let `Λ` be the lattice of the period pair `L`, with covolume `A`, and let `H = L.hermitianForm`
be the hermitian form `(l, z) ↦ (π / A) · l̄ · z`. For `m ≠ 0`, `Λ` is `m` times the dual lattice of
`m H`, that is, of the points `v` at which the Riemann form of `m H` is integral against every
`l ∈ Λ`. Both sides are read as subgroups of that dual lattice. -/
lemma addSubgroupOf_dualLattice_nsmul_eq_range (L : PeriodPair) (m : ℕ) [NeZero m] :
    L.lattice.toAddSubgroup.addSubgroupOf (m • L.hermitianForm).dualLattice.toAddSubgroup =
      (nsmulAddMonoidHom m :
        (m • L.hermitianForm).dualLattice →+ (m • L.hermitianForm).dualLattice).range := by
  apply le_antisymm
  · rintro ⟨a, _⟩ (ha : a ∈ L.lattice)
    have h_mul : m • (a / m) = a := by simp [mul_div_cancel₀, NeZero.ne]
    -- The Riemann form of `H` is integral on the lattice, as `H` is part of Appell–Humbert data.
    have h_integral : a ∈ L.hermitianForm.dualLattice :=
      isAppellHumbert_hermitianForm.le_dualLattice ha
    exact ⟨⟨a / m, ThetaTori.mem_dualLattice_nsmul.2 (by rwa [h_mul])⟩, Subtype.ext h_mul⟩
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : ℤ, (m • L.hermitianForm).riemannForm x L.ω₁ = a :=
      hx _ L.ω₁_mem_lattice
    obtain ⟨b, hb⟩ : ∃ b : ℤ, (m • L.hermitianForm).riemannForm x L.ω₂ = b :=
      hx _ L.ω₂_mem_lattice
    obtain ⟨k, hk, h_riem⟩ := exists_riemannForm_periods_eq_sign L
    -- For the Riemann form `E`: `E (m x, ω₁) = a`, `E (m x, ω₂) = b` and `E (ω₁, ω₂) = k = ±1`
    -- give `m x = k b ω₁ - k a ω₂`.
    have h_expand : (k : ℂ) * (m • x) = b * L.ω₁ - a * L.ω₂ := by
      have ha' : L.hermitianForm.riemannForm (m • x) L.ω₁ = a := by simpa [-nsmul_eq_mul] using ha
      have hb' : L.hermitianForm.riemannForm (m • x) L.ω₂ = b := by simpa [-nsmul_eq_mul] using hb
      have h_periods : (k : ℂ) * (m • x) = L.hermitianForm.riemannForm (m • x) L.ω₂ * L.ω₁ -
          L.hermitianForm.riemannForm (m • x) L.ω₁ * L.ω₂ := by
        simpa [h_riem] using riemannForm_periods_mul_eq_sub L (m • x)
      rw [ha', hb'] at h_periods
      exact_mod_cast h_periods
    have hk_sq : (k : ℂ) * k = 1 := by fin_cases hk <;> simp
    refine mem_lattice.2 ⟨k * b, -k * a, ?_⟩
    have hk_sq : (k : ℂ) * k = 1 := by fin_cases hk <;> simp
    change ((k * b : ℤ) : ℂ) * L.ω₁ + ((-k * a : ℤ) : ℂ) * L.ω₂ = m • x
    push_cast
    linear_combination (m • x) * hk_sq - (k : ℂ) * h_expand

/-- For Appell–Humbert data `(H, χ)` with `H = L.hermitianForm` and `m ≠ 0`, the theta functions
for `(m H, χ ^ m)` form a space of dimension `m`.

This is Frobenius's dimension formula for theta functions, in one variable. -/
lemma IsAppellHumbert.finrank_thetaSpace_nsmul [h : IsAppellHumbert L.hermitianForm χ] [NeZero m] :
    finrank ℂ ((m • L.hermitianForm).thetaSpace (χ ^ m)) = m := by
  -- The square of the dimension is the index of `Λ` in the dual lattice `Λ'` for `m H`
  -- (`finrank_thetaSpace_sq`), and `Λ = m Λ'`; so the index is `m ^ 2`.
  let Λ' : Submodule ℤ ℂ := (m • L.hermitianForm).dualLattice
  have sq_eq : finrank ℂ ((m • L.hermitianForm).thetaSpace (χ ^ m)) ^ 2 = m ^ finrank ℤ Λ' :=
    calc _ = (L.lattice.toAddSubgroup.addSubgroupOf Λ'.toAddSubgroup).index :=
          (h.nsmul m).finrank_thetaSpace_sq
      _ = (nsmulAddMonoidHom m : Λ' →+ Λ').range.index :=
          congrArg index (addSubgroupOf_dualLattice_nsmul_eq_range L m)
      _ = m ^ finrank ℤ Λ' := index_range_nsmul Λ' m
  simpa [Λ', ZLattice.rank ℝ] using sq_eq

open scoped _root_.Classical in
/-- The function `℘ f²` for the lattice of `L`, given the value `f′²` at the lattice points,
where `℘` has its poles. -/
def _root_.GRHReadable.PeriodPair.weierstrassPMulSq (L : PeriodPair) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z ∈ L.lattice then deriv f z ^ 2 else ℘[L] z * f z ^ 2

lemma _root_.GRHReadable.PeriodPair.weierstrassPMulSq_of_mem {z : ℂ} (hz : z ∈ L.lattice) :
    L.weierstrassPMulSq f z = deriv f z ^ 2 :=
  if_pos hz

/-- Off the lattice the value of `℘ f²` is the product of `℘` and `f²`. -/
lemma _root_.GRHReadable.PeriodPair.weierstrassPMulSq_of_notMem {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassPMulSq f z = ℘[L] z * f z ^ 2 :=
  if_neg hz

/-- For an entire function `f` vanishing at every point of the period lattice of `L`, the function
`L.weierstrassPMulSq f` is entire. This function equals `℘ f²` off the lattice and takes the value
`f′(l)²` at each lattice point `l`, where `℘` has its poles. -/
lemma differentiable_weierstrassPMulSq (f_diff : Differentiable ℂ f)
    (f_lattice : ∀ l ∈ L.lattice, f l = 0) :
    Differentiable ℂ (L.weierstrassPMulSq f) := by
  intro z
  by_cases hz : z ∈ L.lattice
  · -- Near a lattice point `z` the pole of `℘` is separated:
    -- `℘ w = 1 / (w - z) ^ 2 - 1 / z ^ 2 + ℘[L - z] w`, and `f w / (w - z)` is `dslope f z w`
    -- as `f z = 0`.
    have slope_analytic : AnalyticAt ℂ (dslope f z) z :=
      let ⟨_, hp⟩ := f_diff.analyticAt z
      hp.has_fpower_series_dslope_fslope.analyticAt
    have near : L.weierstrassPMulSq f =ᶠ[nhds z]
        dslope f z ^ 2 - (z⁻¹ • f) ^ 2 + ℘[L - z] * f ^ 2 := by
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z] with w hw
      obtain rfl | hwz := eq_or_ne w z
      · simp [weierstrassPMulSq_of_mem hz, f_lattice w hz]
      · have hw_notMem : w ∉ L.lattice := fun hw_mem ↦ hw ⟨hw_mem, hwz⟩
        have slope_eq : dslope f z w = f w / (w - z) := by
          simp [dslope_of_ne f hwz, slope_def_field, f_lattice z hz]
        simp [weierstrassPMulSq_of_notMem hw_notMem, slope_eq, div_pow,
          ← L.weierstrassPExcept_add ⟨z, hz⟩ w]
        ring
    exact .congr_of_eventuallyEq (by fun_prop) near
  · -- Off the lattice `℘` is analytic.
    have weierstrassP_analytic : AnalyticAt ℂ ℘[L] z := L.analyticOnNhd_weierstrassP z hz
    exact .congr_of_eventuallyEq (f := ℘[L] * f ^ 2) (by fun_prop) <| by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      exact weierstrassPMulSq_of_notMem hw

/-- A theta function that vanishes at `0` vanishes on the lattice. -/
lemma theta_eq_zero_of_mem_lattice (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_zero : f 0 = 0)
    {l : ℂ} (hl : l ∈ L.lattice) : f l = 0 := by
  simpa [hf_zero] using hf.2 l hl 0

/-- If `f` is a theta function for `(H, χ)` with `f 0 = 0`, then `℘ f²` is a theta function for
`(2 H, χ²)`. Here `H` is `L.hermitianForm`. -/
lemma weierstrassPMulSq_mem_thetaSpace (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_zero : f 0 = 0) :
    L.weierstrassPMulSq f ∈ (2 • L.hermitianForm).thetaSpace (χ ^ 2) := by
  have entire : Differentiable ℂ (L.weierstrassPMulSq f) :=
    differentiable_weierstrassPMulSq hf.1 fun _ hl ↦ theta_eq_zero_of_mem_lattice hf hf_zero hl
  -- Both sides of the functional equation are entire, so it suffices to prove it off the lattice.
  -- There it is the square of the equation of `f`, times the periodic function `℘`.
  refine ⟨entire, fun l hl ↦ L.eq_of_eq_off_lattice 0 (by fun_prop) (by fun_prop) fun z hz ↦ ?_⟩
  rw [add_zero] at hz
  have periodic : ℘[L] (z + l) = ℘[L] z := L.weierstrassP_add_coe z ⟨l, hl⟩
  have factor_sq : exp (L.hermitianForm l z + L.hermitianForm l l / 2) ^ 2 =
      exp ((2 • L.hermitianForm) l z + (2 • L.hermitianForm) l l / 2) := by
    simp only [two_nsmul_hermitianForm_apply, ← exp_nat_mul]
    ring_nf
  rw [weierstrassPMulSq_of_notMem (by rwa [add_mem_cancel_right hl]), periodic, hf.2 l hl z,
    weierstrassPMulSq_of_notMem hz, Pi.pow_apply, ← factor_sq]
  ring

/-- If an entire function `f ≠ 0` vanishes on the lattice, then `f²` and `℘ f²` are linearly
independent. -/
lemma linearIndependent_sq_weierstrassPMulSq (f_diff : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (f_lattice : ∀ l ∈ L.lattice, f l = 0) :
    LinearIndependent ℂ ![f ^ 2, L.weierstrassPMulSq f] := by
  -- If `℘ f² = c f²`, then `f` vanishes wherever `℘ ≠ c`, so near the pole `0`; hence `f = 0`.
  rw [LinearIndependent.pair_iff' (pow_ne_zero 2 hf_ne)]
  intro c hc
  have vanishes (z : ℂ) (hz_ne : ℘[L] z ≠ c) : f z = 0 := by
    by_cases hz : z ∈ L.lattice
    · exact f_lattice z hz
    · simpa [weierstrassPMulSq_of_notMem hz, hz_ne.symm] using congrFun hc z
  have pole : Filter.Tendsto ℘[L] (nhdsWithin 0 {0}ᶜ) (Bornology.cobounded ℂ) :=
    tendsto_cobounded_of_meromorphicOrderAt_neg (by simp +decide [order_weierstrassP])
  have frequently_zero : ∃ᶠ z : ℂ in nhdsWithin 0 {0}ᶜ, f z = 0 :=
    (pole.eventually_ne_cobounded c).frequently.mono vanishes
  exact hf_ne
    (f_diff.contDiff.analyticOnNhd.eq_of_frequently_eq analyticOnNhd_const frequently_zero)

/-- For Appell–Humbert data `(H, χ)` with `H = L.hermitianForm` and a theta function `f ≠ 0` with
`f 0 = 0`, the functions `℘ f²` (`L.weierstrassPMulSq f`) and `f²` span the theta functions for
`(2 H, χ²)`. -/
lemma IsAppellHumbert.thetaSpace_two_eq_span_pair [IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_ne : f ≠ 0) (hf_zero : f 0 = 0) :
    (2 • L.hermitianForm).thetaSpace (χ ^ 2) = span ℂ {L.weierstrassPMulSq f, f ^ 2} := by
  -- `f²` and `℘ f²` are independent elements of a space `V` of dimension two.
  let V : Submodule ℂ (ℂ → ℂ) := (2 • L.hermitianForm).thetaSpace (χ ^ 2)
  have dimension : finrank ℂ V = 2 := finrank_thetaSpace_nsmul
  have : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (by omega)
  have h_span : span ℂ {L.weierstrassPMulSq f, f ^ 2} ≤ V := span_le.2 <| pair_subset
    (weierstrassPMulSq_mem_thetaSpace hf hf_zero) (thetaSpace.pow hf 2)
  have independent : LinearIndependent ℂ ![f ^ 2, L.weierstrassPMulSq f] :=
    linearIndependent_sq_weierstrassPMulSq hf.1 hf_ne fun l hl ↦
      theta_eq_zero_of_mem_lattice hf hf_zero hl
  have span_finrank : finrank ℂ (span ℂ {L.weierstrassPMulSq f, f ^ 2}) = 2 := by
    rw [pair_comm, ← Matrix.range_cons_cons_empty (f ^ 2) (L.weierstrassPMulSq f) ![],
      finrank_span_eq_card independent, Fintype.card_fin]
  exact (eq_of_le_of_finrank_le h_span (by omega)).symm

/-- For Appell–Humbert data `(L.hermitianForm, χ)` and a theta function `f ≠ 0` with `f 0 = 0`,
the functions `℘ f²` and `f` have no common zero. -/
lemma IsAppellHumbert.weierstrassPMulSq_ne_zero [h : IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_ne : f ≠ 0) (hf_zero : f 0 = 0) {z : ℂ}
    (hz : f z = 0) : L.weierstrassPMulSq f z ≠ 0 := by
  -- The space of degree two has no base point: some `a ℘ f² + b f²` does not vanish at `z`.
  obtain ⟨g, hg, hg_ne⟩ : ∃ g ∈ (2 • L.hermitianForm).thetaSpace (χ ^ 2), g z ≠ 0 :=
    h.exists_mem_thetaSpace_nsmul_apply_ne_zero z 2 (by lia)
  obtain ⟨a, b, rfl⟩ := mem_span_pair.1 ((thetaSpace_two_eq_span_pair hf hf_ne hf_zero).le hg)
  exact fun h_zero ↦ hg_ne (by simp [h_zero, hz])

/-- For Appell–Humbert data `(L.hermitianForm, χ)`, the zeros of a theta function `f ≠ 0` with
`f 0 = 0` are the lattice points. -/
lemma IsAppellHumbert.theta_eq_zero_iff_mem_lattice [IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_ne : f ≠ 0) (hf_zero : f 0 = 0) {z : ℂ} :
    f z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun hz ↦ by_contra fun hz_notMem ↦ ?_, theta_eq_zero_of_mem_lattice hf hf_zero⟩
  -- Off the lattice `℘ f²` vanishes with `f`.
  exact weierstrassPMulSq_ne_zero hf hf_ne hf_zero hz
    (by simp [weierstrassPMulSq_of_notMem hz_notMem, hz])

/-- For Appell–Humbert data `(L.hermitianForm, χ)`, a theta function `f ≠ 0` with `f 0 = 0` has
simple zeros at the lattice points. -/
lemma IsAppellHumbert.deriv_theta_ne_zero [IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_ne : f ≠ 0) (hf_zero : f 0 = 0) {z : ℂ}
    (hz : z ∈ L.lattice) : deriv f z ≠ 0 := by
  simpa [weierstrassPMulSq_of_mem hz] using
    weierstrassPMulSq_ne_zero hf hf_ne hf_zero (theta_eq_zero_of_mem_lattice hf hf_zero hz)

/-- If `f` is a theta function for `L.hermitianForm` and `sigmaSign L`, then so is `z ↦ f (-z)`. -/
lemma comp_neg_mem_thetaSpace (hf : f ∈ L.hermitianForm.thetaSpace (sigmaSign L)) :
    (fun z : ℂ ↦ f (-z)) ∈ L.hermitianForm.thetaSpace (sigmaSign L) := by
  refine ⟨hf.1.comp differentiable_neg, fun l hl z ↦ ?_⟩
  simpa [add_comm, sigmaSign_neg] using hf.2 (-l) (neg_mem hl) (-z)

/-- For `l = m ω₁ + ω₂`, a theta function `f` for `L.hermitianForm` and `sigmaSign L` satisfies
`f (l / 2) = -f (-l / 2)`. -/
lemma theta_half_period_eq_neg (hf : f ∈ L.hermitianForm.thetaSpace (sigmaSign L)) (m : ℤ) :
    f ((m * L.ω₁ + L.ω₂) / 2) = -f (-((m * L.ω₁ + L.ω₂) / 2)) := by
  -- At `z = -l / 2` the functional equation has exponent `0`, and `sigmaSign L l = -1`.
  set l : ℂ := m * L.ω₁ + L.ω₂
  have l_mem : l ∈ L.lattice := mem_lattice.2 ⟨m, 1, by simp [l]⟩
  have half_notMem : l / 2 ∉ L.lattice := by
    simpa [l] using (half_mem_lattice_iff_even L m 1).not
  have exponent_eq : L.hermitianForm l (-(l / 2)) + L.hermitianForm l l / 2 = 0 := by simp; ring
  have functional_eq : f (l / 2) = sigmaSign L l *
      exp (L.hermitianForm l (-(l / 2)) + L.hermitianForm l l / 2) * f (-(l / 2)) := by
    simpa [neg_add_eq_sub, sub_half, -hermitianForm_apply] using hf.2 l l_mem (-(l / 2))
  rw [exponent_eq, exp_zero, sigmaSign, if_neg half_notMem] at functional_eq
  simpa using functional_eq

/-- A theta function `f ≠ 0` for `L.hermitianForm` and the multiplier `sigmaSign L` is not even. -/
lemma not_even_of_mem_thetaSpace (hf : f ∈ L.hermitianForm.thetaSpace (sigmaSign L))
    (hf_ne : f ≠ 0) : ¬ Function.Even f := by
  -- If `f` were even, it would vanish at `ω₂ / 2` and `(ω₁ + ω₂) / 2`; its translate by `ω₂ / 2`
  -- (a theta function for a shifted multiplier) would vanish at `0` and at `ω₁ / 2`, but by
  -- `theta_eq_zero_iff_mem_lattice` its zeros are the lattice points.
  intro h_even
  have half_zero (m : ℤ) : f ((m * L.ω₁ + L.ω₂) / 2) = 0 := by
    simpa [h_even _, self_eq_neg] using theta_half_period_eq_neg hf m
  let s : ℂ → ℂ := L.hermitianForm.thetaShift (L.ω₂ / 2) f
  have shift_ne : s ≠ 0 := fun s_eq ↦ hf_ne <| funext fun z ↦ by
    simpa [s, thetaShift_apply] using congrFun s_eq (z - L.ω₂ / 2)
  have shift_zero : s 0 = 0 := by simpa [s, thetaShift_apply] using half_zero 0
  have shift_half : s (L.ω₁ / 2) = 0 := by simpa [s, add_div, thetaShift_apply] using half_zero 1
  exact L.ω₁_div_two_notMem_lattice <| (theta_eq_zero_iff_mem_lattice
    (thetaShift_mem hf (L.ω₂ / 2)) shift_ne shift_zero).1 shift_half

/-- For a theta function `f ≠ 0` for `L.hermitianForm` and the multiplier `sigmaSign L`, the
function `z ↦ f z - f (-z)` is not zero. -/
lemma sub_comp_neg_ne_zero_of_mem_thetaSpace (hf : f ∈ L.hermitianForm.thetaSpace (sigmaSign L))
    (hf_ne : f ≠ 0) :
    (f - fun z : ℂ ↦ f (-z)) ≠ 0 :=
  fun h_zero ↦ not_even_of_mem_thetaSpace hf hf_ne fun z ↦
    (sub_eq_zero.1 (congrFun h_zero z)).symm

/-- There is an odd theta function with derivative `1` at `0` for `L.hermitianForm` and the
multiplier `sigmaSign L` (`1` on twice the lattice, `-1` elsewhere): an entire `f` with `f
(z + l) = sigmaSign L l * exp (H l z + H l l / 2) * f z` for lattice points `l`. Here `H` is
`L.hermitianForm`, the form `H l z = (π / A) * conj l * z` with `A` the area of the lattice.

Classically this follows from the quasi-periodicity of the Weierstrass sigma function and Legendre's
relation: every lattice has an odd entire function with derivative 1 at 0 satisfying the normalised
transformation law. -/
lemma exists_odd_mem_thetaSpace_deriv_eq_one :
    ∃ f ∈ L.hermitianForm.thetaSpace (sigmaSign L), Function.Odd f ∧ deriv f 0 = 1 := by
  -- Take `g z = f z - f (-z)` for a non-zero theta function `f` and normalise its derivative at 0.
  obtain ⟨f, hf, hf_ne⟩ := (isAppellHumbert_hermitianForm (L := L)).exists_mem_thetaSpace_ne_zero
  let g : ℂ → ℂ := f - fun z ↦ f (-z)
  have hg : g ∈ L.hermitianForm.thetaSpace (sigmaSign L) := sub_mem hf (comp_neg_mem_thetaSpace hf)
  have deriv_ne : deriv g 0 ≠ 0 :=
    deriv_theta_ne_zero hg (sub_comp_neg_ne_zero_of_mem_thetaSpace hf hf_ne) (by simp [g])
      (zero_mem _)
  refine ⟨(deriv g 0)⁻¹ • g, smul_mem _ _ hg, fun z ↦ by simp [g, mul_sub], ?_⟩
  exact (deriv_const_mul_field _).trans (inv_mul_cancel₀ deriv_ne)

/-- The sigma function of `L`: an odd theta function for `L.hermitianForm` and the multiplier
`sigmaSign L`, with derivative `1` at `0`. -/
def _root_.GRHReadable.PeriodPair.σ (L : PeriodPair) : ℂ → ℂ :=
  (exists_odd_mem_thetaSpace_deriv_eq_one (L := L)).choose

lemma sigma_mem_thetaSpace : L.σ ∈ L.hermitianForm.thetaSpace (sigmaSign L) :=
  exists_odd_mem_thetaSpace_deriv_eq_one.choose_spec.1

/-- The functional equation of the sigma function: for a lattice point `l` and
`H = L.hermitianForm`, `σ (z + l) = sigmaSign L l * exp (H l z + H l l / 2) * σ z`. -/
lemma sigma_add_of_mem_lattice {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    L.σ (z + l) = sigmaSign L l * exp (L.hermitianForm l z + L.hermitianForm l l / 2) * L.σ z :=
  sigma_mem_thetaSpace.2 l hl z

@[fun_prop]
lemma differentiable_sigma : Differentiable ℂ L.σ := sigma_mem_thetaSpace.1

@[simp]
lemma sigma_neg (z : ℂ) : L.σ (-z) = -L.σ z := by
  obtain ⟨-, h_odd, -⟩ := (exists_odd_mem_thetaSpace_deriv_eq_one (L := L)).choose_spec
  exact h_odd z

@[simp] lemma sigma_apply_zero : L.σ 0 = 0 :=
  Function.Odd.map_zero sigma_neg

@[simp] lemma deriv_sigma_zero : deriv L.σ 0 = 1 := by
  obtain ⟨-, -, h_deriv⟩ := (exists_odd_mem_thetaSpace_deriv_eq_one (L := L)).choose_spec
  exact h_deriv

lemma _root_.GRHReadable.PeriodPair.sigma_ne_zero : L.σ ≠ 0 :=
  fun h_zero ↦ by simpa [h_zero] using deriv_sigma_zero (L := L)

/-- The sigma function `L.σ` of `L` vanishes at `z` if and only if `z` lies in the period lattice of
`L`. -/
@[simp] lemma sigma_eq_zero_iff {z : ℂ} : L.σ z = 0 ↔ z ∈ L.lattice :=
  theta_eq_zero_iff_mem_lattice sigma_mem_thetaSpace sigma_ne_zero sigma_apply_zero

/-- Let H be the hermitian form (π/A)·l̄·z of the lattice of L, of area A, and χ the multiplier of σ
(1 on twice the lattice, −1 elsewhere). The entire function `℘ σ²` (`weierstrassPMulSq`) and σ²
span the theta functions for (2H, χ²). -/
lemma thetaSpace_two_eq_span_sigma :
    (2 • L.hermitianForm).thetaSpace (sigmaSign L ^ 2) =
      span ℂ {L.weierstrassPMulSq L.σ, L.σ ^ 2} :=
  thetaSpace_two_eq_span_pair sigma_mem_thetaSpace sigma_ne_zero sigma_apply_zero

/-- For every v the function z ↦ σ(z + v)σ(z − v) is a theta function for twice the hermitian form
of the lattice and the square of the multiplier of σ. -/
lemma sigma_add_mul_sigma_sub_mem_thetaSpace (v : ℂ) :
    (fun z : ℂ ↦ L.σ (z + v) * L.σ (z - v)) ∈
      (2 • L.hermitianForm).thetaSpace (sigmaSign L ^ 2) := by
  refine ⟨by fun_prop, fun l hl z ↦ ?_⟩
  -- The factors of automorphy at `z + v` and `z - v` multiply to the square of the one at `z`.
  have exponent : L.hermitianForm l (z + v) + L.hermitianForm l l / 2 +
      (L.hermitianForm l (z - v) + L.hermitianForm l l / 2) =
      (2 • L.hermitianForm) l z + (2 • L.hermitianForm) l l / 2 := by
    simp only [map_add, map_sub, two_nsmul_hermitianForm_apply]
    ring
  change L.σ (z + l + v) * L.σ (z + l - v) = (sigmaSign L ^ 2) l *
    exp ((2 • L.hermitianForm) l z + (2 • L.hermitianForm) l l / 2) * (L.σ (z + v) * L.σ (z - v))
  simp only [Pi.pow_apply, add_right_comm z l v, add_sub_right_comm z l v,
    sigma_add_of_mem_lattice hl, ← exponent, exp_add]
  ring

/-- The addition formula of the sigma function: for `u` and `v` off the lattice,
`σ (u + v) σ (u - v) = (℘ v - ℘ u) σ(u)² σ(v)²`. -/
lemma sigma_add_mul_sigma_sub {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) :
    L.σ (u + v) * L.σ (u - v) = (℘[L] v - ℘[L] u) * (L.σ u ^ 2 * L.σ v ^ 2) := by
  -- As a function of `z`, the product `σ (z + v) σ (z - v)` has degree `2`, so it is a combination
  -- `(a ℘ + b) σ²`; the values at `0` and `v` give `a` and `b`.
  obtain ⟨a, b, hab⟩ :
      ∃ a b : ℂ, a • L.weierstrassPMulSq L.σ + b • L.σ ^ 2 =
        fun z : ℂ ↦ L.σ (z + v) * L.σ (z - v) :=
    mem_span_pair.1 (thetaSpace_two_eq_span_sigma.le (sigma_add_mul_sigma_sub_mem_thetaSpace v))
  have at_zero : a = -(L.σ v * L.σ v) := by
    simpa [weierstrassPMulSq_of_mem (zero_mem L.lattice)] using congrFun hab 0
  have at_v : a * (℘[L] v * L.σ v ^ 2) + b * L.σ v ^ 2 = 0 := by
    simpa [weierstrassPMulSq_of_notMem hv] using congrFun hab v
  have at_u : a * (℘[L] u * L.σ u ^ 2) + b * L.σ u ^ 2 = L.σ (u + v) * L.σ (u - v) := by
    simpa [weierstrassPMulSq_of_notMem hu] using congrFun hab u
  have b_eq : b = -a * ℘[L] v :=
    mul_right_cancel₀ (pow_ne_zero 2 (mt sigma_eq_zero_iff.1 hv)) (by linear_combination at_v)
  linear_combination -at_u + L.σ u ^ 2 * b_eq + L.σ u ^ 2 * (℘[L] u - ℘[L] v) * at_zero

end New

end SigmaFunction

/-!
## Points of the Weierstrass cubic and derivatives of ℘

* `New.deriv_derivWeierstrassP`: `℘'' = 6 ℘² - g₂/2` off the lattice.
-/

section WeierstrassP

open _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.Set _root_.Submodule _root_.GRHReadable.New _root_.GRHReadable.New.IsAppellHumbert

@[fun_prop]
lemma New.analyticAt_weierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ ℘[L] z :=
  L.analyticOnNhd_weierstrassP z hz

@[fun_prop]
lemma New.analyticAt_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ ℘'[L] z :=
  L.analyticOnNhd_derivWeierstrassP z hz

/-- Duplication formula for the sigma function σ of L: for z outside the lattice,
σ(2z) = −℘′(z)·σ(z)⁴. -/
lemma New.sigma_two_mul (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    L.σ (2 * z) = -℘'[L] z * L.σ z ^ 4 := by
  -- Differentiate `σ (z + v) σ (z - v) = (℘ v - ℘ z) (σ z)² (σ v)²` in `v`, at `v = z`. As
  -- `σ 0 = 0`, `σ' 0 = 1` and `℘ v - ℘ z` vanishes there, one term is left on each side.
  have h_deriv : deriv (fun v : ℂ ↦ L.σ (z + v) * L.σ (z - v)) z =
      deriv (fun v : ℂ ↦ (℘[L] v - ℘[L] z) * (L.σ z ^ 2 * L.σ v ^ 2)) z :=
    EqOn.deriv (fun v hv ↦ sigma_add_mul_sigma_sub hz hv) L.isClosed_lattice.isOpen_compl hz
  have key : -L.σ (z + z) = ℘'[L] z * (L.σ z ^ 2 * L.σ z ^ 2) := by
    simpa (disch := fun_prop) [deriv_comp_const_sub] using h_deriv
  rw [two_mul]
  linear_combination -key

lemma New.derivWeierstrassP_eq_zero_iff (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z = 0 ↔ z + z ∈ L.lattice := by
  rw [← sigma_eq_zero_iff (L := L), ← two_mul, sigma_two_mul L hz]
  simp [hz]

end WeierstrassP

/-!
## Lattices with complex multiplication and their coordinates

* `New.CMLattice.translatedX`, `New.CMLattice.translatedY`: the coordinates
  `x = ℘(z + t) - ℘(t)` and `y = (℘'(z + t) - a₁ x) / 2`.
-/

section CMLatticeDefs

open _root_.Complex _root_.GRHReadable.PeriodPair _root_.PeriodPair _root_.ComplexConjugate _root_.NumberField

namespace New

/-! ### Taylor series -/

/-- The Taylor series ∑ f⁽ⁿ⁾(0) zⁿ/n! at 0 of a function f : ℂ → ℂ, as a formal power series. -/
def taylorAtZero (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / n.factorial

/-! ### Lattices with complex multiplication -/

/-- The complex number ω = (1 + i√d)/2. -/
def quadGen (d : ℕ) : ℂ := (1 + I * √d) / 2

/-- The image in ℂ of the ring of integers of K = ℚ(i√d), as a subring of ℂ. -/
def quadInt (d : ℕ) : Subring ℂ :=
  ((algebraMap (QuadField d) ℂ).comp (algebraMap (𝓞 (QuadField d)) (QuadField d))).range

/-- A lattice `Λ` with a point `t` of order two modulo `Λ`, scaled so that `℘''(t) = 2`, and a
square root `a₁` of `12 ℘(t)`. If `d ≠ 0`, then moreover `Λ` is stable under the ring of integers of
`ℚ(√-d)`, and neither `ω t` nor `ω̄ t` lies in `Λ`, where `ω = (1 + √-d) / 2`. For `d = 0` these two
conditions are void. -/
structure CMLattice (d : ℕ) extends periodPair : PeriodPair where
  /-- The point `t`, of order two modulo the lattice. -/
  t : ℂ
  /-- A square root of `12 ℘(t)`. -/
  a₁ : ℂ
  /-- The scaling of the lattice: `g₂ = 12 ℘(t)² - 4`, which says `℘''(t) = 2` because
  `℘'' = 6 ℘² - g₂ / 2` off the lattice. -/
  g₂_eq : periodPair.g₂ = 12 * ℘[periodPair] t ^ 2 - 4
  /-- If `d ≠ 0`, the lattice is stable under the ring of integers of `ℚ(√-d)`. -/
  mul_mem_of_quadInt [NeZero d] {a : ℂ} :
      a ∈ quadInt d → ∀ ⦃x : ℂ⦄, x ∈ periodPair.lattice → a * x ∈ periodPair.lattice
  /-- `2 t` lies in the lattice. -/
  two_t_mem : t + t ∈ periodPair.lattice
  /-- `t` does not lie in the lattice. -/
  t_notMem : t ∉ periodPair.lattice
  /-- If `d ≠ 0`, neither `ω t` nor `ω̄ t` lies in the lattice, where `ω = (1 + √-d) / 2`. -/
  quadGen_mul_t_notMem [NeZero d] :
      quadGen d * t ∉ periodPair.lattice ∧ conj (quadGen d) * t ∉ periodPair.lattice
  /-- `a₁² = 12 ℘(t)`. -/
  a₁_sq : a₁ ^ 2 = 12 * ℘[periodPair] t

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) (m : ℕ)

/-! ### Sections and the functions θ, x, y -/

/-- The function x(z) = ℘(z + t) − ℘(t) for the lattice Λ and its 2-torsion point t. -/
def translatedX (z : ℂ) : ℂ := ℘[C.periodPair] (z + C.t) - ℘[C.periodPair] C.t

/-- The function y(z) = ½(℘′(z + t) − a₁x(z)), where x(z) = ℘(z + t) − ℘(t). -/
def translatedY (z : ℂ) : ℂ := (℘'[C.periodPair] (z + C.t) - C.a₁ * C.translatedX z) / 2

/-- The function `y = C.translatedY`, given by `y(z) = ½(℘′(z + t) − a₁(℘(z + t) − ℘(t)))`, vanishes
at `0`, since `℘'` vanishes at the point `t` of order two. -/
@[simp]
lemma translatedY_zero : C.translatedY 0 = 0 := by
  have h_two : ℘'[C.periodPair] C.t = 0 :=
    (derivWeierstrassP_eq_zero_iff C.periodPair C.t_notMem).2 C.two_t_mem
  simp [translatedY, translatedX, h_two]

end CMLattice

end New

end CMLatticeDefs

/-!
## The invariants g₂, g₃, Δ and lattices with given invariants

* `New.weierstrass_disc_ne_zero`: g₂³ − 27 g₃² ≠ 0, because Δ has no zero.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.DecompositionCyclotomic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Decomposition and inertia groups, and cyclotomic characters at Frobenii and inertia

This file studies decomposition and inertia groups of valuation subrings in a Galois group, and the
values of cyclotomic characters at Frobenius elements and on inertia groups. For a valuation subring
`A` of `Ω`, `New.decompGroup Γ A` is the stabiliser of `A`. `New.inertiaGroup Γ A` consists of the
elements of `New.decompGroup Γ A` that act trivially modulo the maximal ideal.
`New.cyclotomicCharMod Ω N : Γ →* (ZMod N)ˣ` and `New.cyclotomicChar Ω l : Γ →* ℤ_[l]ˣ` give the
action on the `N`-th roots of unity and on the roots of unity of `l`-power order, and
`New.IsFrob A q σ` says that `σ` preserves `A` and acts as `x ^ q` modulo its maximal ideal.

## Main definitions and results

* `New.cyclotomicCharMod_eq_iff`: the value at `g` is `a` iff `g • ζ = ζ ^ a` whenever `ζ ^ N = 1`.
* `New.IsFrob.cyclotomicCharMod_eq`, `New.IsFrob.cyclotomicChar_eq`: the value at a Frobenius for
  `q` is `q`, away from `N` or `l`; the case `q = 1` is inertia. The reason is
  `New.eq_of_val_sub_lt_one`: distinct `N`-th roots of unity stay distinct modulo the maximal ideal.
* `New.cyclotomicCharMod_surjective`: for the Galois group of `New.Ω` over `ℚ`, the character modulo
  `N` is onto.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

/-!
## Decomposition and inertia groups in a Galois group

Here `Γ` is the Galois group of `Ω / K` (`New.IsProGalois`) and `A` is a valuation subring of `Ω`.
-/

/-!
## Cyclotomic characters modulo N and ℓ-adic at Frobenii and inertia

Here a group `Γ` acts on a field `Ω` by ring automorphisms. `A N = 1` says that `N` is a unit of
`A`.
-/

namespace New

open _root_.Function _root_.NeZero _root_.ZMod _root_.HasEnoughRootsOfUnity _root_.PadicInt _root_.Units _root_.rootsOfUnity

variable {Γ Ω : Type*} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω]
  {N q : ℕ} {σ g : Γ} {A : ValuationSubring Ω} (h_frob : IsFrob A q σ) (hN : A N = 1) {ζ : Ω}

variable [IsAlgClosed Ω] [CharZero Ω] [NeZero N] {a M : ℕ} [NeZero M]

/-! ### The character modulo `N` -/

variable {l : ℕ} [Fact (Nat.Prime l)] {K : Type*} [Field K] [Algebra K Ω]

/-! ### The `l`-adic character -/

/-- The character modulo `l ^ r` is the reduction of the `l`-adic character. -/
lemma cyclotomicCharMod_prime_pow_eq (r : ℕ) :
    cyclotomicCharMod (Γ := Γ) Ω (l ^ r) =
      (map (toZModPow r).toMonoidHom).comp (cyclotomicChar Ω l) := by
  ext
  exact (cyclotomicCharacter.toZModPow ..).symm

/-- `l ^ r` divides `χ_l(σ) - q` in `ℤ_l` if and only if the character modulo `l ^ r` takes the
value `q` at `σ`; here `χ_l` is the `l`-adic cyclotomic character `New.cyclotomicChar Ω l`. -/
lemma pow_dvd_cyclotomicChar_sub_iff (r : ℕ) :
    l.cast ^ r ∣ (cyclotomicChar Ω l σ).val - q ↔ (cyclotomicCharMod Ω (l ^ r) σ).val = q := by
  simp [← Ideal.mem_span_singleton, ← ker_toZModPow, cyclotomicCharMod_prime_pow_eq, sub_eq_zero]

variable (l)

variable {Γ' Ω' : Type*} [Group Γ'] [Field Ω'] [MulSemiringAction Γ' Ω'] [IsAlgClosed Ω']
  [CharZero Ω'] {j : Ω →+* Ω'} {g' : Γ'}

/-- Let `Γ`, `Γ'` act on algebraically closed fields `Ω`, `Ω'` of characteristic `0`, let `g ∈ Γ`,
`g' ∈ Γ'` and let `N` be a non-zero natural number. If the ring homomorphism `j : Ω → Ω'`
intertwines `g` and `g'` (`h_comm`), the characters modulo `N` agree at `g` and `g'`. -/
lemma cyclotomicCharMod_eq_of_equivariant (h_comm : ∀ x : Ω, j (g • x) = g' • j x) :
    cyclotomicCharMod Ω N g = cyclotomicCharMod Ω' N g' := by
  -- If `ζ` is an `N`-th root of unity then so is `j ζ`, and `j (g • ζ) = g' • j ζ` is `j ζ` raised
  -- to the exponent given by `g'`.
  have h_val_eq : (cyclotomicCharMod Ω N g : ZMod N) =
      (cyclotomicCharMod Ω' N g' : ZMod N).val := by
    refine cyclotomicCharMod_eq_iff.mpr fun ζ hζ ↦ j.injective ?_
    have hζ' : j ζ ^ N = 1 := by rw [← map_pow, hζ, map_one]
    rw [h_comm, smul_eq_pow_cyclotomicCharMod (N := N) g' hζ', map_pow]
  exact ext (h_val_eq.trans zmod_eq_natCast_val.symm)

/-- Let `Γ`, `Γ'` act on algebraically closed fields `Ω`, `Ω'` of characteristic `0`, and let
`j : Ω → Ω'` be a ring homomorphism with `j (g • x) = g' • j x` for all `x` (`h_comm`). Then the
`l`-adic cyclotomic characters at `g` and `g'` agree, for the prime `l`. -/
lemma cyclotomicChar_eq_of_equivariant (h_comm : ∀ x : Ω, j (g • x) = g' • j x) :
    cyclotomicChar Ω l g = cyclotomicChar Ω' l g' := by
  -- An `l`-adic integer is determined by its residues modulo all `l ^ r`.
  simpa [cyclotomicCharMod_prime_pow_eq, ext_of_toZModPow, ← val_inj] using fun r : ℕ ↦
    cyclotomicCharMod_eq_of_equivariant h_comm (N := l ^ r)

open _root_.IntermediateField _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.IsCyclotomicExtension

/-! ### Roots of unity and the cyclotomic field -/

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.Basic
attribute [-instance] _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.adeleNorm_algebraMap _root_.GRHReadable.New.adeleNorm_star _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.det_star _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.finIdeleAbs_principalIdele _root_.GRHReadable.New.genIndex_algebraMap _root_.GRHReadable.New.ideleAbs_nonneg_and_ne_zero _root_.GRHReadable.New.ideleAbs_pos _root_.GRHReadable.New.ideleAbs_star _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Characters of U(1) of a CM field: existence, weights and conjugates

This file studies characters of the idele group and of the unitary group `U(1)` of a CM field `E`.
Here `U(1)(𝔸)` is `unitary (𝔸 E)`, the group of adeles `u` with `u ū = 1`, and `(u : 𝔸 E).fst` and
`(u : 𝔸 E).snd` are the archimedean and finite components of `u`. `New.integralU1 S` denotes the
points with integral finite part that are 1 modulo the places of a finite set `S`. `μ.HasWeight e ψ`
says that `μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w)` for integral `u` and that `ψ_w = 1` for almost
all `w`.

## Main definitions and results

* `New.AutChar`: continuous unitary characters of `U(1)(𝔸) = {u | u ū = 1}` trivial on the elements
  that come from `E`.
* `New.AdelicU1ClassGroup`, `New.finite_u1_classGroup`: the class group of level `S`, the quotient
  of `U(1)(𝔸)` by the join of the rational points `New.rationalU1` and `New.integralU1 S`, is
  finite.
* `New.AutChar.exists_hasWeight_of_prod_eq_one`: a character of weight `e` and tame part `ψ` exists
  if the formula defining `μ.HasWeight e ψ` is trivial on the integers of `E` of norm one (these
  integers are roots of unity, by `New.pow_torsionOrder_eq_one`).
* `New.AutChar.tameChars`, `New.AutChar.exists_mem_tameChars`,
  `New.AutChar.exists_classGroup_char_eq_of_hasWeight_zero`, `New.AutChar.finite_tameChars`: the
  characters of weight 0 and level `S` are those of the class group, and they are finitely many.
* `New.AutChar.finite_setOf_hasWeight`: there are finitely many characters of a given weight and
  tame part.
* `New.AutChar.HasWeight.exists_conj`: for an automorphism σ of ℂ that permutes the embeddings of
  the CM type, σ ∘ μ on points with archimedean component 1 extends to a character with permuted
  weight and tame part σ ∘ ψ.

Notions from other files:
* `New.𝔸`: The ring ℂ^f × 𝔸_f, one copy of ℂ for each infinite place of E times the ring `𝔸f E` of
  finite adeles (whose units are the finite ideles): the adele ring of E when E is totally complex.
* `New.Ô`: The ring of finite adeles of E that are integral at every finite place.

## Relation to the literature

Known; see `Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

noncomputable section

/-!
## Hecke characters and characters of U(1), with base change

* `New.HeckeChar`: unitary Hecke characters, trivial on principal ideles.
-/

/-!
## Rational and integral points of U(1) and its class group

* `New.integralU1`: the points with integral finite part that are 1 modulo each place of a finite
  set S; an open subgroup (`New.isOpen_integralU1`).
* `New.exists_snd_div_divStar_finIdeleIncl_eq_one`: by Hilbert 90, the finite part of every point is
  y / ȳ for a finite idele y.
* `New.exists_eq_mul_star`, `New.divStar_surjective`: Hilbert 90 for a field with an involution,
  and for the ideles.
-/

section CharacterLevels

open _root_.NumberField _root_.NumberField.IsCMField _root_.GRHReadable.Subgroup _root_.Subgroup _root_.QuotientGroup

namespace New

variable {E : Type*} [Field E] [CMType E]
  (S : Finset (FinPlace E)) (u : unitary (𝔸 E))

open _root_.Prod

/-- For a finite set S of finite places, the subgroup of U(1)(𝔸) of elements whose finite part is
integral and congruent to 1 modulo every place of S. -/
def integralU1 {E : Type*} [Field E] [NumberField E] [IsCMField E] (S : Finset (FinPlace E)) :
    Subgroup (unitary (𝔸 E)) :=
  ofDiv {u : unitary (𝔸 E) | ∃ h : (u : 𝔸 E).2 ∈ Ô E, ∀ w ∈ S, reduceAt w ⟨(u : 𝔸 E).2, h⟩ = 1}
    ⟨1, one_mem (Ô E), fun w _ ↦ map_one (reduceAt w)⟩ (by
      -- The finite part of `u / v` is that of `u v̄`; reduce `u v̄ * v = u` modulo `w`.
      rintro u ⟨hu, hu_red⟩ v ⟨hv, hv_red⟩
      have h_int : (u : 𝔸 E).2 * star (v : 𝔸 E).2 ∈ Ô E := mul_mem hu (star_mem_Ô hv)
      refine ⟨h_int, fun w hw ↦ ?_⟩
      simpa [Unitary.star_mul_self_of_mem, hu_red, hv_red, hw, mul_assoc, ← snd_mul,
        ← snd_star] using! (map_mul (reduceAt w) ⟨_, h_int⟩ ⟨_, hv⟩).symm)

/-- Reduction modulo w: the homomorphism from the elements of U(1)(𝔸) with integral finite part
to the multiplicative group of the residue field at w. -/
def reduceU1 {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (w : FinPlace E) : integralU1 (∅ : Finset (FinPlace E)) →* (ResField w)ˣ :=
  ((reduceAt w).toMonoidHom.comp
    { toFun (u : integralU1 ∅) := ⟨u.val.val.snd, u.property.fst⟩
      map_one' := rfl
      map_mul' := by simp }).toHomUnits

end New

end CharacterLevels

/-!
## Characters of given weight and tame part

* `New.AutChar.HasWeight.exists_pow_eq_prod`: a power of a value at a finite idele is algebraic,
  explicitly.
-/

section CharacterExistence

open _root_.NumberField _root_.Units _root_.NumberField.Units _root_.QuotientGroup _root_.Unitary _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Circle _root_.CStarRing _root_.Function

namespace New

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ} (u : unitary (𝔸 E)) {S : Finset (FinPlace E)}

/-! ### Elements of norm one -/

/-- A point `u` of `U(1)(𝔸)` with integral finite part lies in `New.integralU1 ∅`. -/
lemma mem_integralU1_empty_of_snd_mem_Ô {u : unitary (𝔸 E)} (h : (u : 𝔸 E).snd ∈ Ô E) :
    u ∈ integralU1 (∅ : Finset (FinPlace E)) := ⟨h, nofun⟩

/-- The finite part of a point `u` of `New.integralU1 S` is integral. -/
lemma snd_mem_Ô_of_mem_integralU1 {S : Finset (FinPlace E)} {u : unitary (𝔸 E)}
    (hu : u ∈ integralU1 S) : (u : 𝔸 E).snd ∈ Ô E := hu.1

/-- The unit `New.reduceU1 w u` of the residue field at `w` is the reduction modulo `w` of the
finite part of `u`. -/
lemma val_reduceU1 (w : FinPlace E) {u : unitary (𝔸 E)}
    (hu : u ∈ integralU1 (∅ : Finset (FinPlace E))) :
    (reduceU1 w ⟨u, hu⟩ : ResField w) =
      reduceAt w ⟨(u : 𝔸 E).snd, snd_mem_Ô_of_mem_integralU1 hu⟩ := rfl

/-- If the finite part of `u` in `U(1)(𝔸)` is integral, its reduction modulo `w` is a unit of the
residue field at `w`. -/
@[simp↓]
lemma isUnit_reduceAt_unitary (u : unitary (𝔸 E)) (h : (u : 𝔸 E).snd ∈ Ô E) (w : FinPlace E) :
    IsUnit (reduceAt w ⟨(u : 𝔸 E).snd, h⟩) := by
  rw [← val_reduceU1 w (mem_integralU1_empty_of_snd_mem_Ô h)]
  exact Units.isUnit _

/-- At every infinite place `v`, the component of a point `u` of `U(1)(𝔸)` has absolute value 1. -/
@[simp]
lemma norm_unitary_fst (u : unitary (𝔸 E)) (v : InfinitePlace E) : ‖(u : 𝔸 E).fst v‖ = 1 := by
  have h_mul : star ((u : 𝔸 E).fst v) * (u : 𝔸 E).fst v = 1 :=
    congrFun (congrArg Prod.fst (star_mul_self_of_mem u.property)) v
  exact norm_of_mem_unitary (mem_iff_star_mul_self.mpr h_mul)

end

end New

end CharacterExistence

/-! ## Galois conjugates of characters of U(1) -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeL.EulerProduct
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instFree𝔸f _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finIdeleAbs_locIdele _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Euler products over primes of a number field and densities at primes of degree one

This file treats Hecke characters of a number field `K`, given by their finite part `ψ`, a
character of the finite ideles `(𝔸f K)ˣ`, and Euler products with coefficients `a v`, `‖a v‖ ≤ 1`,
over the primes `v` of `K`, as functions of a real variable `s > 1`.

* `New.IsHeckeOfType`: `ψ` has open kernel and `ψ x * ∏ w, (Φ w x / ‖Φ w x‖) ^ n w = 1` on `Kˣ`;
  `New.heckeCoeff ψ S` is the value of `ψ` at the local idele of the chosen uniformiser for `v ∉ S`,
  and `0` for `v ∈ S`.
* `New.eulerProd`: the product `∏ (1 - a v * q ^ (-s))⁻¹`, defined as `exp` of a sum of logarithms;
  `New.hasProd_eulerProd` says that it is the limit of the partial products.
* `New.hasSum_eulerProd`: for a completely multiplicative function on ideals, of modulus at most
  `1`, the product equals the Dirichlet series.
* `New.HasPrimeDensity`: the Dirichlet mean of `a` over the primes of degree one. Densities are
  linear and monotone (`New.HasPrimeDensity.sum`, `New.HasPrimeDensity.re_le_re`).
* `New.hasPrimeDensity_of_tendsto`: the density is read off from the order of the pole or zero of
  the product at `1`.

Up to a bounded error, the logarithm of the product is the sum of `a v * q ^ (-s)` over the primes
of degree one (`New.norm_log_one_add_neg_mul_cpow_sub_ite_le_of_norm_le_one`,
`New.sum_inv_minFac_sq_le_finrank`). Here `New.FinPlace K` is the type of nonzero primes of `𝓞 K`,
`q = v.q` is the absolute norm of `v`, and degree one means that `q` is prime.

Notions from other files:
* `New.locIdele v`: sends `x ∈ K_vˣ` to the finite idele with component `x` at `v` and `1`
  elsewhere; `New.uniformizer v` is a chosen uniformiser of the completion `K_v`.
* `Φ w` (class `New.PlaceEmbedding`): a chosen complex embedding of `K` inducing the infinite
  place `w`.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne` for sources.
-/

noncomputable section

open _root_.NumberField _root_.IsDedekindDomain.HeightOneSpectrum _root_.Filter _root_.Topology _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Module _root_.ContinuousAt _root_.Set _root_.NumberField.Set

namespace New

variable {K : Type*} [Field K] [NumberField K]
  (ψ : (𝔸f K)ˣ →* ℂˣ) (n : InfinitePlace K → ℤ) (a b : FinPlace K → ℂ) {s : ℝ}

/-- The Euler product `∏ (1 - a v * q ^ (-s))⁻¹` over the primes `v` of `K`, with `q = v.q` the norm
of `v`, as a function of real `s`. It is written `exp (-∑' v, log (1 + -(a v * q ^ (-s))))`, in the
form `log (1 + w)` of Mathlib's bounds for the logarithm. The value at `s` is the limit of this
expression at `s` within `(1, ∞)`: for `‖a v‖ ≤ 1` and `s > 1` it is the expression itself
(`New.eulerProd_eq_exp`, `New.hasProd_eulerProd`), at `s = 1` it is the limit from the right if that
exists, and for `s < 1` it has no meaning. With `a = heckeCoeff ψ S` and `ψ` unramified at every
`v ∉ S` it is the Euler product of the Hecke `L`-function of `ψ` without the factors at `S`. -/
def eulerProd : ℝ → ℂ :=
  extendFrom (Set.Ioi 1) fun s : ℝ ↦
    exp (-∑' v : FinPlace K, Complex.log (1 + -(a v * v.q ^ (-s : ℂ))))

variable {a b} {l l' : ℂ}

/-- For real `s > 1` the series of `N(I) ^ (-s)` over all ideals `I` of `𝓞 K` converges, with
`N(I) = absNorm I` (the zero ideal has norm `0` and term `0`). -/
lemma summable_absNorm_rpow (hs : 1 < s) :
    Summable fun I : Ideal (𝓞 K) ↦ (absNorm I : ℝ) ^ (-s) := by
  -- The Dedekind zeta function has a pole at `1`, so it is nonzero at some `t` in `(1, s]`.
  obtain ⟨t, ht_ne, -, ht_le⟩ : ∃ t : ℝ, (t - 1 : ℂ) * dedekindZeta K t ≠ 0 ∧ t ∈ Ioc 1 s :=
    (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (mod_cast dedekindZeta_residue_ne_zero K)).and (Ioc_mem_nhdsGT hs)).exists
  -- A divergent series has sum `0` by convention, so the series converges at `t`, hence at `s`.
  have h_s : LSeriesSummable (fun n ↦ Nat.card {I : Ideal (𝓞 K) // absNorm I = n}) s := by
    refine LSeriesSummable.of_re_le_re (s := (t : ℂ)) (by simpa using ht_le) ?_
    by_contra h_not
    exact right_ne_zero_of_mul ht_ne (LSeries.eq_zero_of_not_LSeriesSummable _ _ h_not)
  -- Group the ideals by their norm: each group is finite and gives one term of that series.
  have h_part (I : Ideal (𝓞 K)) : ∃! n : ℕ, I ∈ {J : Ideal (𝓞 K) | absNorm J = n} := by simp
  rw [summable_partition (fun I ↦ by positivity) h_part]
  refine ⟨fun n ↦ (finite_setOfPred_absNorm_eq n).summable (fun I ↦ (absNorm I : ℝ) ^ (-s)),
    h_s.norm.congr fun n ↦ ?_⟩
  have h_fiber (I : {J : Ideal (𝓞 K) | absNorm J = n}) :
      (absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s) = (n : ℝ) ^ (-s) :=
    congrArg (fun m : ℕ ↦ (m : ℝ) ^ (-s)) I.property
  -- The `Nat.card` ideals of norm `n` each give `n ^ (-s)`; for `n = 0` both sides are `0`.
  rw [tsum_congr h_fiber, tsum_const, nsmul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (neg_neg_of_pos (zero_lt_one.trans hs)).ne]
  · simp [LSeries.term_of_ne_zero hn, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Real.rpow_neg, div_eq_mul_inv, Set.coe_ofPred]

/-- For `‖a v‖ ≤ 1` and real `t ≤ s`, the term `-(a v * q ^ (-s))` of the Euler factor has norm at
most `q ^ (-t)`, with `q = v.q` the norm of the prime `v`. -/
lemma norm_neg_mul_cpow_le_rpow_of_norm_le_one (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) {t : ℝ}
    (ht : t ≤ s) (v : FinPlace K) : ‖-(a v * v.q ^ (-s : ℂ))‖ ≤ (v.q : ℝ) ^ (-t) := by
  grw [norm_neg, norm_mul_le, ha, one_mul, norm_cpow_le, ht]
  · -- `‖q ^ (-s)‖ = q ^ (-s)` for the positive real `q`.
    simp
  · exact mod_cast v.one_lt_q.le

/-- For `‖a v‖ ≤ 1` and real `s ≥ 1`, the term `-(a v * q ^ (-s))` has norm at most `1 / q`. -/
lemma norm_neg_mul_cpow_le_inv_of_norm_le_one (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1)
    (hs : 1 ≤ s) (v : FinPlace K) : ‖-(a v * v.q ^ (-s : ℂ))‖ ≤ (v.q : ℝ)⁻¹ := by
  simpa [Real.rpow_neg] using norm_neg_mul_cpow_le_rpow_of_norm_le_one ha hs v

/-- For `‖a v‖ ≤ 1` and real `s ≥ 1`, the Euler factor `1 - a v * q ^ (-s)` lies in the slit plane,
where the logarithm is continuous. -/
lemma one_add_neg_mul_cpow_mem_slitPlane_of_norm_le_one (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1)
    (hs : 1 ≤ s) (v : FinPlace K) : 1 + -(a v * v.q ^ (-s : ℂ)) ∈ slitPlane :=
  mem_slitPlane_of_norm_lt_one ((norm_neg_mul_cpow_le_inv_of_norm_le_one ha hs v).trans_lt
    (inv_lt_one_of_one_lt₀ (mod_cast v.one_lt_q)))

/-- For `‖a v‖ ≤ 1` and real `1 ≤ σ ≤ s`, the logarithm of the Euler factor `1 - a v * q ^ (-s)` has
norm at most `2 * q ^ (-σ)`. -/
lemma norm_log_one_add_neg_mul_cpow_le_of_norm_le_one (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1)
    {σ : ℝ} (hσ : 1 ≤ σ) (hσs : σ ≤ s) (v : FinPlace K) :
    ‖Complex.log (1 + -(a v * v.q ^ (-s : ℂ)))‖ ≤ 2 * v.q ^ (-σ) := by
  set w : ℂ := -(a v * v.q ^ (-s : ℂ))
  have h_inv : ‖w‖ ≤ (v.q : ℝ)⁻¹ := norm_neg_mul_cpow_le_inv_of_norm_le_one ha (hσ.trans hσs) v
  have h_half : ‖w‖ ≤ 2⁻¹ := h_inv.trans (inv_anti₀ two_pos (mod_cast v.one_lt_q))
  have h_log : ‖log (1 + w)‖ ≤ 2 * ‖w‖ := by grind [norm_log_one_add_half_le_self, norm_nonneg]
  grw [h_log, norm_neg_mul_cpow_le_rpow_of_norm_le_one ha hσs v]

/-- If `‖a v‖ ≤ 1` and `s > 1`, the series `∑ v, log (1 - a v * q ^ (-s))` converges, its sum is
continuous at `s`, and `New.eulerProd a s` is the exponential of minus this sum. -/
@[local simp]
lemma eulerProd_eq_exp (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) (hs : 1 < s) :
    let logFactor (s : ℝ) (v : FinPlace K) : ℂ := Complex.log (1 + -(a v * v.q ^ (-s : ℂ)))
    eulerProd a s = exp (-∑' v : FinPlace K, logFactor s v) ∧
    Summable (logFactor s) ∧
    ContinuousAt (fun t : ℝ ↦ -∑' v : FinPlace K, logFactor t v) s := by
  -- Fix `σ` between `1` and `s`. For `t ≥ σ` the logarithms are dominated by the convergent series
  -- `∑ 2 * q ^ (-σ)`, which gives summability and, by dominated convergence, continuity.
  intro logFactor
  obtain ⟨σ, hσ, hσs⟩ : ∃ σ : ℝ, 1 < σ ∧ σ < s := exists_between hs
  have h_sum : Summable fun v : FinPlace K ↦ 2 * (v.q : ℝ) ^ (-σ) :=
    ((summable_absNorm_rpow hσ).comp_injective asIdeal_injective).mul_left _
  have h_bound (t : ℝ) (ht : σ ≤ t) (v : FinPlace K) : ‖logFactor t v‖ ≤ 2 * (v.q : ℝ) ^ (-σ) :=
    norm_log_one_add_neg_mul_cpow_le_of_norm_le_one ha hσ.le ht v
  have h_term (v : FinPlace K) : ContinuousAt (fun t : ℝ ↦ logFactor t v) s :=
    ContinuousAt.clog (by fun_prop (disch := simp))
      (one_add_neg_mul_cpow_mem_slitPlane_of_norm_le_one ha hs.le v)
  have h_cont : ContinuousAt (fun t : ℝ ↦ -∑' v : FinPlace K, logFactor t v) s :=
    (tendsto_tsum_of_dominated_convergence h_sum h_term (.mono (Ici_mem_nhds hσs) h_bound)).neg
  -- The extension by continuity keeps the value at a point of continuity.
  exact ⟨extendFrom_eq (subset_closure hs) h_cont.cexp.continuousWithinAt.tendsto,
    h_sum.of_norm_bounded (h_bound s hσs.le), h_cont⟩

open _root_.Real

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.Basic
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
namespace GRHReadable.New.Variety.IsAbsIntegrallyClosed end GRHReadable.New.Variety.IsAbsIntegrallyClosed
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cohomology of functors as Ext: test rings, points, functoriality, coefficients

Fix a category `C` of test objects and a coefficient functor `F : C ⥤ Ab`. A space is a functor
`Y : C ⥤ Type 1`, and its cohomology is `New.Variety.H N F n = Extⁿ(N, F)` with `N = ℤ[Y]`, computed
in the category `New.Variety.AbFunctor C` of functors `C ⥤ Ab`. Here `H.map` is pull-back in `N` and
`H.push` is push-forward in `F`. In the main case `C` is the category of test rings, a scheme is
replaced by its functor of points, and `F` sends `A` to the locally constant functions `Spec A → Λ`
for an abelian group `Λ`. The file proves stability properties of test rings, formal functoriality
of `H` and the additive Yoneda lemma, and it fixes vocabulary for fixed point formulas and
congruence relations with Frobenius.

## Main definitions and results

* `New.Variety.H N F n = Extⁿ(N, F)` and `New.Variety.freeAb` (the functor `Y ↦ ℤ[Y]`), with
  pull-back `New.Variety.H.map` in `N` and push-forward `New.Variety.H.push` in `F`.
* `New.Variety.IsCohomEquiv F α`: `α` is bijective on all `Extⁿ(-, F)`.
  `New.Variety.IsCohomDense F U`: the subfunctor `U` gives such an equivalence over every point
  `New.Variety.pointMap y`.
* `New.Variety.IsTest`, `New.Variety.TestRing`: test rings and their category. A test ring is
  reduced and absolutely integrally closed, and divisibility in it is total after a partition by an
  idempotent.
* `New.Variety.locConstCoeff`, `New.Variety.TestCohomology.map`: the coefficients A ↦ {locally
  constant Spec A → Λ} on test rings, and pull-back on cohomology.
* `New.Variety.IsTest.pi`, `New.Variety.IsTest.localization`, `New.Variety.IsTest.quotient`:
  products, localisations and quotients by radical ideals of test rings are test rings.
* `New.Variety.H.dimension_shift_induction`: induction on classes by dimension shifting. Identities
  between maps of `Ext` groups are checked in degree zero and on connecting maps.

Notions from other files:
* `New.Variety.IsAbsIntegrallyClosed`: A is absolutely integrally closed: every monic polynomial
  over A of positive degree has a root in A.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` and `Lib.Cohomology.WoodsHole` for sources.
-/

noncomputable section

/-!
## Cohomology as Ext, comparisons and Zariski descent

* `New.Variety.Comparison`: a comparison of two theories, with the induced map
  `New.Variety.Comparison.pull`.
* `New.Variety.HasPartitions` and `New.Variety.HasZariskiDescent`: for tests with rings `ι A`,
  cutting along idempotents, and Zariski descent (a subfunctor that holds near every maximal ideal,
  `New.Variety.IsZariskiLocallyTop`, is dense).
-/

/-!
## Test rings, functors of points and locally constant coefficients

* `New.Variety.PointFunctor`, `New.Variety.pointsToBase`: spaces, and the map from the functor of
  points of a scheme over Spec R to h_R.
-/

namespace New.Variety

/-!
## Stability of test rings; local rings as valuation rings

Stability properties of test rings, the rings on which points and cohomology are evaluated.

* `New.Variety.isTest_of_preValuationRing`: an absolutely integrally closed domain in which of any
  two elements one divides the other is a test ring.
* `New.Variety.IsTest.pi`, `New.Variety.IsTest.localization`, `New.Variety.IsTest.quotient`:
  products, localisations and quotients by radical ideals of test rings are test rings.
* `New.Variety.IsTest.exists_valuationSubring_atPrime`: the local rings of a test ring are valuation
  rings of algebraically closed fields.
-/

section TestRings

open _root_.IsLocalRing _root_.ValuationRing _root_.IsLocalization _root_.GRHReadable.New.Variety.IsAbsIntegrallyClosed _root_.LocallyConstant _root_.Ideal.Quotient

universe u

variable {A : Type u}
  {B : Type*} [CommRing A] [CommRing B]
  {M : Submonoid A} {f : A →+* B} (K : Type*) [Field K] [IsAlgClosed K]

/-- An algebraically closed field is an absolutely integrally closed local domain. -/
instance instIsAbsIntegrallyClosedLocal : IsAbsIntegrallyClosedLocal K := {}

/-! ### Products, localisations and quotients of test rings -/

end TestRings

/-!
## Functoriality of cohomology and induction by dimension shifting

For a comparison `c = (φ, β)` (`New.Variety.Comparison`), `c.pull α` restricts along the functor
`φ`, pushes by `β` and pulls by `α`.

* `New.Variety.Comparison.map_pull_eq_pull_map`, `New.Variety.Comparison.pull_push`,
  `New.Variety.Comparison.pull_trans`: comparisons commute with pull-back and push-forward, and they
  compose.
-/

end New.Variety

/-!
## Module coefficients and points of an `R`-scheme in `k`-algebras

* `New.Variety.algPoints`: a scheme `X` over `R` gives the functor `A ↦ X(A)` on commutative
  `k`-algebras.
-/

/-!
## Tangent polynomials at coincidences and congruence relations

Maps `W ⟶ Z` of schemes over `R` are described through points with values in rings:
`New.Variety.PointsIn X A` is `X(A)`. A tangent vector at `y ∈ W(k)` is a point of `W(k[ε])` over
`y`.

* `New.Variety.IsTangentPoly`: a polynomial `P` with `P t = P 0 * det (1 - t (dc)⁻¹ du)` at a
  coincidence `c y = u y`.
* `New.Variety.IsNullFamily`: the local terms of a fixed point formula for a linear combination of
  maps add up to zero in weight `h`.
* `New.Variety.CongruenceRelation`: a congruence relation between maps and Frobenius powers modulo
  `𝔭`.
-/

/-!
## Additive Yoneda and objectwise exactness for functors to abelian groups

* `New.Variety.freeAb.desc`, `New.Variety.freeAb.hom_ext`: maps out of ℤ[Y] are natural families
  of elements indexed by the points of `Y`.
* `New.Variety.homReprEquiv`: the additive Yoneda lemma; it follows that ℤ[h_A] is projective.
* `New.Variety.exact_of_app`, `New.Variety.shortExact_of_app`: exactness is checked objectwise.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.HermitianMatrices
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_fst _root_.GRHReadable.New.G.adeleMatrix_mul _root_.GRHReadable.New.G.adeleMatrix_one _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Determinants of positive semidefinite matrices, principal minors and hermitian involutions

The file proves inequalities and identities for complex matrices. The norm of a matrix is the `L²`
operator norm, and `≤` between matrices is the positive semidefinite order. It also studies a
hermitian involution `J` and its unitary group `New.U J`, the group of invertible matrices `g` with
`gᴴ * J * g = J`, with real coordinates on skew-hermitian matrices. For signs `ε i = ±1`,
`New.signMatrix ε` is their diagonal matrix and `New.USign ε` its unitary group.

## Main definitions and results

* `New.norm_det_le_norm_det_of_posSemidef`: `0 ≤ P ≤ Q` implies `|det P| ≤ |det Q|`.
* `New.norm_det_sq_le_of_posSemidef`: if the block matrix with rows `(P, A)` and `(B, Q)` is
  positive semidefinite, then `|det A|² ≤ |det P| |det Q|`.
* `New.principalMinor`: the principal minor on the indices satisfying a predicate `p`.
* `New.jacobi_complementary_minor`: Jacobi's theorem, the principal minors of `x⁻¹` from the
  complementary principal minors of `x`.
* `New.IsHermitianInvolution J`: `J` is hermitian and `J * J = 1`. Examples are `1` and the diagonal
  matrices of signs `New.signMatrix ε`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Haar.TotalMass` for sources.
-/

/-! ## Positive semidefinite matrices -/

/-!
## Principal minors and Jacobi's complementary minor theorem

* `New.principalMinor_eq_det`: the principal minor of `x` on the indices satisfying `p` is the
  determinant of the matrix with the rows of `x` on `p` and those of `1` off `p`. Most identities of
  this section are reduced to determinants in this way.
* `New.U.principalMinor_coe_inv`, `New.U.principalMinor_compl`: inverse and complementary minors in
  `New.USign ε`. This is the group of `g` in `GL n ℂ` with `gᴴ J g = J`, for the diagonal matrix
  `J = New.signMatrix ε` of signs `ε i = ±1`.
-/

section PrincipalMinors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder _root_.ComplexConjugate _root_.MatrixOrder _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.CStarAlgebra

namespace New

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### Definition and the operator norm bound -/

variable {x b : Matrix n n ℂ} {p : n → Prop} [DecidablePred p] {ε : n → ℤˣ} (g : USign ε)

-- lets `aesop` reduce an equality of two determinants to an equality of the two matrices
attribute [local aesop 1%] congr

/-! ### Principal minors as determinants -/

/-! ### Special cases, products and reindexing -/

/-! ### Indefinite unitary groups, and the bound for the determinant -/

attribute [local simp low] _root_.GRHReadable.New.principalMinor_eq_det
/-- For `g` in `USign ε = U (signMatrix ε)`, the unitary group of the diagonal matrix of signs
`ε i = ±1`, each principal minor of the inverse of `g` is the complex conjugate of the same
principal minor of `g`. -/
theorem U.principalMinor_coe_inv : principalMinor ↑g⁻¹ p = conj (principalMinor g p) := by
  -- `g⁻¹ = J gᴴ J` with `J` diagonal, so the minor is multiplicative, and `J * J = 1`.
  set J : Matrix n n ℂ := signMatrix ε
  have h_off {i j : n} (hi : p i) (hj : ¬p j) : J i j = 0 ∧ J j i = 0 := by
    aesop (add simp [signMatrix, diagonal_apply])
  have h_left (y : Matrix n n ℂ) :
      principalMinor (J * y) p = principalMinor J p * principalMinor y p :=
    principalMinor_mul fun _ _ _ hi hj _ ↦ .inl (h_off hi hj).1
  have h_right (y : Matrix n n ℂ) :
      principalMinor (y * J) p = principalMinor y p * principalMinor J p :=
    principalMinor_mul fun _ _ _ _ hj hk ↦ .inr (h_off hk hj).2
  have h_sq : principalMinor J p * principalMinor J p = 1 := by
    rw [← h_left, signMatrix_mul_self, principalMinor_one]
  rw [coe_inv (signMatrix_mul_self _), h_right, h_left, principalMinor_conjTranspose]
  linear_combination conj (principalMinor g p) * h_sq

end New

end PrincipalMinors
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Haar.CayleyChart
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousStar𝔸f _root_.GRHReadable.New.instCountableFinPlace _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsAddHaarMeasure𝔸fVolume _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instMeasureSpaceLocField _root_.GRHReadable.New.instMeasureSpace𝔸f _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpace𝔸f _root_.GRHReadable.New.instProperSpaceLocField _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSigmaFinite𝔸Volume _root_.GRHReadable.New.instSigmaFinite𝔸fVolume _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_𝔸 _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_snd _root_.GRHReadable.New.Gf.codRestrict_eq_mk _root_.GRHReadable.New.Gf.coe_inv _root_.GRHReadable.New.Gf.coe_mul _root_.GRHReadable.New.Gf.coe_mul_U _root_.GRHReadable.New.Gf.coe_one _root_.GRHReadable.New.Gf.subtype_eq_val _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.skewCoords_I_smul_hermOfReal _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdSpace_embFin _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Haar end GRHReadable.New.Haar
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cayley chart and an explicit Haar measure on the unitary group U(J)

For a hermitian involution J, this file builds an explicit Haar measure on the unitary group
`New.U J` through the Cayley chart and shows how it transforms. The Jacobians of the chart are
computed from the logarithmic derivative `Φᴴ J dΦ`, with real coordinates on skew-hermitian
matrices.

## Main definitions and results

* `New.logDerivU`: the form `Φᴴ J dΦ` of a map `Φ` to `New.U J`; it is skew-hermitian
  (`New.conjTranspose_logDerivU`).
* `New.HasGaussianIntegral.measurePreserving`,
  `New.HasGaussianIntegral.exists_measurePreserving_equiv`: a linear isomorphism that matches the
  forms of two volumes normalised by `New.HasGaussianIntegral` preserves measure.
* `New.cayleyChart`: the chart y ↦ 2 (1 - X)⁻¹ - 1, X = J⁻¹ (`New.skewOfReal` y) / 2, which is
  (1 + X)(1 - X)⁻¹ where 1 - X is invertible; its density is `New.cayleyDensity`.
* `New.haarU`, `New.lintegral_eq_cayleyChart`: the measure, and integrals against it in the chart.
* `New.cayleyChart_jacobian`: the Jacobian of q ↦ a · cayleyChart J (y q) · b.
* `New.measurePreserving_haarU`: maps g ↦ a g b of unitary groups, for suitable a and b, preserve
  `New.haarU`. It follows that `New.haarU` is a Haar measure.

Notions from other files:

* `New.skewOfReal`, `New.skewCoords`: real coordinates on skew-hermitian matrices: the imaginary
  parts of the diagonal entries, and orthonormal coordinates of one entry in each pair off it.
* `New.HasGaussianIntegral a q`: the volume gives `exp (-t * q)` the integral `(π / t) ^ a` for
  all `t > 0`.

## Relation to the literature

Part of a known result: the Haar measure of U(J) in Cayley coordinates.
-/

noncomputable section

namespace New

/-!
## Skew coordinates, U(J) as a closed set, and determinants

* `New.isClosedEmbedding_U`, `New.continuous_U_iff_matrix`: U(J) has the topology of a closed set of
  matrices.
-/

section SkewCoordinates

open _root_.GRHReadable.Matrix _root_.Matrix _root_.LinearMap _root_.Algebra _root_.Fintype _root_.GRHReadable.New.IsHermitianInvolution _root_.Topology

variable {n : Type _} [Fintype n] [DecidableEq n] {J x : Matrix n n ℂ} [IsHermitianInvolution J]
  (y : Matrix n n ℝ)

/-- For a hermitian involution J, sending an element of U(J) to its matrix is a closed embedding. -/
lemma isClosedEmbedding_U : IsClosedEmbedding fun g : U J ↦ (g : Matrix n n ℂ) :=
  U.isClosedEmbedding_coe isUnit

/-- For a hermitian involution J, a map to U(J) is continuous if and only if it is continuous as a
map to matrices. -/
theorem continuous_U_iff_matrix {X : Type*} [TopologicalSpace X] {f : X → U J} :
    Continuous f ↔ Continuous fun x : X ↦ (f x : Matrix n n ℂ) :=
  isClosedEmbedding_U.continuous_iff

end SkewCoordinates

/-! ## The logarithmic derivative, Jacobians of congruences, measure-preserving maps -/

/-!
## The Cayley chart and the Haar measure on U(J)

* `New.Haar.lintegral_chart_rotate_le`: an injective parametrisation, rotated by a generic scalar,
  integrates to at most the full integral.

No chart is assumed to cover almost all of U(J). Instead, rotating by a generic scalar e^{it} moves
almost all points of any parametrisation into the Cayley chart.
-/

section CompactDualMeasure

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Set _root_.GRHReadable.New.IsHermitianInvolution _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.Fintype _root_.GRHReadable.New.Haar

section

variable {n : Type} [Fintype n] [DecidableEq n] (J J' : Matrix n n ℂ) [IsHermitianInvolution J]
  (y : Matrix n n ℝ)

section

variable {J J' y} [IsHermitianInvolution J']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If g ∈ U(J) and g + 1 is invertible, then `New.cayleyChartInv` g lies in the domain of the
Cayley chart and the chart sends it to g. -/
theorem cayleyChart_cayleyChartInv (g : U J) (h_unit : IsUnit ((g : Matrix n n ℂ) + 1)) :
    (cayleyDenom J (cayleyChartInv g)).det ≠ 0 ∧ cayleyChart J (cayleyChartInv g) = g := by
  -- With `N = (g + 1)⁻¹`, the matrix `J (1 - 2 N)` is skew-hermitian because `g N = 1 - N` and `g`
  -- preserves `J`. Hence `cayleyDenom J (cayleyChartInv g) = 2 N`, whose inverse is `(g + 1) / 2`.
  set N : Matrix n n ℂ := ((g : Matrix n n ℂ) + 1)⁻¹
  have h_det : ((g : Matrix n n ℂ) + 1).det ≠ 0 := by simpa [isUnit_iff_isUnit_det] using h_unit
  have hgN : (g : Matrix n n ℂ) * N = 1 - N :=
    eq_sub_of_add_eq (by simpa [N, Matrix.add_mul] using mul_nonsing_inv _ h_det.isUnit)
  have h_sum : J * N + Nᴴ * J = J := by
    have h_gram : (1 - N)ᴴ * J * (1 - N) = Nᴴ * J * N := by
      simpa [hgN] using U.gram_invariant g N N
    simp only [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, one_mul,
      mul_one] at h_gram
    linear_combination (norm := abel1) -h_gram
  have h_skew : ((2 : ℂ) • (J * (1 - (2 : ℂ) • N)))ᴴ = -((2 : ℂ) • (J * (1 - (2 : ℂ) • N))) := by
    simp [isHermitian.eq, Matrix.mul_sub, eq_sub_of_add_eq' h_sum]
    module
  have h_denom : cayleyDenom J (cayleyChartInv g) = (2 : ℂ) • N := by
    simp [cayleyDenom, cayleyChartInv, skewOfReal_skewCoords h_skew, smul_smul, det_ne_zero, N]
  refine ⟨by simp [h_denom, N, h_det], Subtype.ext <| Units.ext ?_⟩
  rw [val_cayleyChart_coe, ← cayleyDenom, h_denom]
  simp [N, inv_smul, h_det]

/-- The Cayley chart, restricted to its domain det (`New.cayleyDenom` J y) ≠ 0, is a measurable
embedding into U(J). -/
theorem measurableEmbedding_cayleyChart :
    MeasurableEmbedding
      ({y : Matrix n n ℝ | (cayleyDenom J y).det ≠ 0}.domRestrict (cayleyChart J)) := by
  have := (measurableSet_det_cayleyDenom_ne_zero (J := J)).standardBorel
  exact (measurable_cayleyChart.comp measurable_subtype_coe).measurableEmbedding
    cayleyChart_injOn.injective

/-- The integral of any f : U(J) → [0, ∞] (no measurability needed) for `volume` = `New.haarU` J,
written in the Cayley chart: it is the integral over the domain of the chart of f at the chart times
the density `New.cayleyDensity` J y / `New.volU` (card n). -/
theorem lintegral_eq_cayleyChart (f : U J → ENNReal) :
    lintegral volume f =
      ∫⁻ y : Matrix n n ℝ in {y : Matrix n n ℝ | (cayleyDenom J y).det ≠ 0},
        ENNReal.ofReal (cayleyDensity J y / volU (card n)) * f (cayleyChart J y) := by
  set ρ : Matrix n n ℝ → ENNReal := fun y ↦ ENNReal.ofReal (cayleyDensity J y / volU (card n))
  calc ∫⁻ g, f g
      = ∫⁻ y in {y | (cayleyDenom J y).det ≠ 0}, f (cayleyChart J y) ∂volume.withDensity ρ := by
        simp [ρ, show (volume : Measure (U J)) = haarU J from rfl, haarU,
          measurableEmbedding_cayleyChart.lintegral_map,
          ← lintegral_subtype_comap measurableSet_det_cayleyDenom_ne_zero]
    _ = _ :=
        setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ (by measurability) _
          measurableSet_det_cayleyDenom_ne_zero (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)

/-- Let `J`, `J'` be hermitian involutions, `V` a finite-dimensional real normed space with
coordinates `e : V ≃ Matrix n n ℝ`, and `y : V → Matrix n n ℝ` with derivative `L` at `p`. Write `S`
for the skew-hermitian matrix with coordinates `y p` and `X = ½ J⁻¹ S`, and assume `det(1 − X) ≠ 0`.
Suppose `bᴴ (ε J) b = J'` for invertible `a`, `b` and a nonzero real `ε`, and that `Φ : V → U J'`
equals `a · (1 + X_q)(1 − X_q)⁻¹ · b` near `p` (the Cayley chart `cayleyChart J (y q)`). Then `Φ` is
differentiable at `p`, and the absolute determinant of `Φ(p)ᴴ J' dΦ_p` (`logDerivU Φ p`), read in
the coordinates `skewCoords` and `e`, equals `|det L|` times the Cayley density
`(|det J| · |det(1 − X)|²)^(−card n)`. -/
theorem cayleyChart_jacobian (a b : GL n ℂ) (ε : ℝˣ)
    (hb : (b : Matrix n n ℂ)ᴴ * ε • J * b = J') (e : V ≃ₗ[ℝ] Matrix n n ℝ)
    {y : V → Matrix n n ℝ} {p : V} {L : V →L[ℝ] Matrix n n ℝ} (hy : HasFDerivAt y L p)
    {Φ : V → U J'} (h_det : (cayleyDenom J (y p)).det ≠ 0)
    (h_near : ∀ᶠ q : V in nhds p, (Φ q : Matrix n n ℂ) = a * cayleyChart J (y q) * b) :
    DifferentiableAtU Φ p ∧
      |(e.symm ∘ₗ skewCoords ∘ₗ logDerivU Φ p).det| =
        |(e.symm ∘ₗ L.toLinearMap).det| * cayleyDensity J (y p) := by
  -- `logDerivU Φ p v` is the congruence `S ↦ Cᴴ S C`, `C = (cayleyDenom J (y p))⁻¹ * b`, applied
  -- to `skewOfReal (ε • L v)`. By `abs_det_skew_congruence` such a congruence multiplies the
  -- absolute determinant by `|det C| ^ (2 n)`.
  obtain ⟨h_diff, h_log⟩ := logDerivU_cayleyChart h_det
  -- `J'` is an involution, so `|det J'| = 1`.
  have h_detJ' : ‖J'.det‖ = 1 := by
    simpa [← pow_two, pow_eq_one_iff_of_nonneg] using
      congrArg (fun M ↦ ‖det M‖) (IsHermitianInvolution.mul_self (J := J'))
  have h_gram : ‖(b : Matrix n n ℂ).det‖ ^ 2 * |(ε : ℝ)| ^ card n * ‖J.det‖ = 1 := by
    rw [← h_detJ', ← hb]
    simp [ε.smul_def, ← Complex.coe_smul]
    ring
  have h_deriv : HasFDerivAt (fun q : V ↦ (Φ q : Matrix n n ℂ)) _ p :=
    (((h_diff.hasFDerivAt.comp p hy).const_mul (a : Matrix n n ℂ)).mul_const'
      (b : Matrix n n ℂ)).congr_of_eventuallyEq h_near
  have h_fderiv (v : V) : fderiv ℝ (fun q : V ↦ (Φ q : Matrix n n ℂ)) p v =
      a * fderiv ℝ (fun x ↦ (cayleyChart J x : Matrix n n ℂ)) (y p) (L v) * b := by
    simp [h_deriv.fderiv]
  -- The left factor `a` cancels in `J' Φ⁻¹ dΦ`; what remains is `h_log` conjugated by `b`.
  have h_cancel : (Φ p : Matrix n n ℂ)ᴴ * J' * a =
      ε • (b : Matrix n n ℂ)ᴴ * ((cayleyChart J (y p) : Matrix n n ℂ)ᴴ * J) := by
    subst hb
    rw [← U.form_mul_inv_eq, ← U.form_mul_inv_eq]
    simp [h_near.self_of_nhds, Matrix.mul_inv_rev, Matrix.mul_assoc]
  let C : Matrix n n ℂ := (cayleyDenom J (y p))⁻¹ * b
  have h_congr :
      logDerivU Φ p = LinearMap.mulLeftRight ℝ (Cᴴ, C) ∘ₗ skewOfReal ∘ₗ (ε • L).toLinearMap := by
    ext1 v
    calc logDerivU Φ p v
        = (Φ p : Matrix n n ℂ)ᴴ * J' * a *
            fderiv ℝ (fun x ↦ (cayleyChart J x : Matrix n n ℂ)) (y p) (L v) * b := by
          simp [logDerivU, h_fderiv, Matrix.mul_assoc]
      _ = ε • (b : Matrix n n ℂ)ᴴ * logDerivU (cayleyChart J) (y p) (L v) * b := by
          simp [h_cancel, logDerivU, Matrix.mul_assoc]
      _ = Cᴴ * skewOfReal (ε • L v) * C := by simp [h_log, C, ε.smul_def, Matrix.mul_assoc]
      _ = _ := by simp
  -- The scalar `ε` contributes `|ε| ^ (n * n)`, since `V` has dimension `n * n`.
  have h_smul : |(e.symm ∘ₗ (ε • L).toLinearMap).det| =
      |(ε : ℝ)| ^ (card n * card n) * |(e.symm ∘ₗ L.toLinearMap).det| := by
    simp [LinearMap.comp_smul, e.finrank_eq, Module.finrank_matrix, ε.smul_def]
  -- `h_gram` trades `|det b| ^ 2 |ε| ^ n` for `|det J|⁻¹`.
  have h_base :
      ‖C.det‖ ^ 2 * |(ε : ℝ)| ^ card n = (‖J.det‖ * ‖(cayleyDenom J (y p)).det‖ ^ 2)⁻¹ := by
    rw [mul_inv, ← eq_inv_of_mul_eq_one_left h_gram]
    simp [C, mul_pow]
    ring
  have h_density :
      ‖C.det‖ ^ (2 * card n) * |(ε : ℝ)| ^ (card n * card n) = cayleyDensity J (y p) := by
    rw [pow_mul, pow_mul, ← mul_pow, h_base, inv_pow]
  refine ⟨h_deriv.differentiableAt, ?_⟩
  rw [h_congr, abs_det_skew_congruence, h_smul, ← h_density]
  ring

/-- On the domain of the Cayley chart g, the Jacobian of the form Jg⁻¹dg (`New.logDerivU`) in the
coordinates `New.skewCoords` is the density `New.cayleyDensity`. -/
theorem abs_det_skewCoords_comp_logDerivU_cayleyChart (h_det : (cayleyDenom J y).det ≠ 0) :
    |(skewCoords ∘ₗ logDerivU (cayleyChart J) y).det| = cayleyDensity J y := by
  obtain ⟨-, h_jac⟩ := cayleyChart_jacobian (Φ := cayleyChart J) (a := 1) (b := 1) (ε := 1)
    (by simp) (.refl ℝ (Matrix n n ℝ)) (hasFDerivAt_id y) h_det (by simp)
  simpa using h_jac

/-- Change of variables for a parametrisation of part of U(J), J a hermitian involution. Let e be a
measure preserving linear isomorphism from V to the real n×n matrices, A ⊆ V measurable and Φ :
V → U(J) injective on A and differentiable at each p ∈ A. Let w p be the Jacobian of Φ at p ∈ A: the
absolute determinant of its derivative Φᴴ J dΦ (`New.logDerivU`), read in the real coordinates
`New.skewCoords` of skew-hermitian matrices and moved to V by e⁻¹. Then for almost every real t and
every f : U(J) → [0, ∞], with N = card n, ∫_A (w p / `New.volU` N) f(e^{it} Φ p) dp ≤ ∫ f, the right
side for `volume` = `New.haarU` J; here `New.circleScalar` t is the scalar e^{it} and `New.volU` N
the normalising constant of the measure. -/
theorem Haar.lintegral_chart_rotate_le [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
    [(volume (α := V)).IsAddHaarMeasure] (e : V ≃ₗ[ℝ] Matrix n n ℝ) (he : MeasurePreserving e)
    {A : Set V} {Φ : V → U J} (hA : MeasurableSet A) (hΦ_inj : A.InjOn Φ)
    (hΦ_diff : ∀ p ∈ A, DifferentiableAtU Φ p) {w : V → ℝ}
    (hw : ∀ p ∈ A, |(e.symm ∘ₗ skewCoords ∘ₗ logDerivU Φ p).det| = w p) :
    ∀ᵐ t : ℝ, ∀ f : U J → ENNReal,
      ∫⁻ p : V in A, ENNReal.ofReal (w p / volU (card n)) * f (circleScalar t * Φ p) ≤
        lintegral volume f := by
  -- For almost every `t`, the points `circleScalar t * Φ p` lie in the Cayley chart for almost all
  -- `p ∈ A`. On a set `O` of such `p`, change variables by
  -- `Ψ p = cayleyChartInv (circleScalar t * Φ p)`.
  have hΦ_meas : AEMeasurable (fun p ↦ (Φ p : Matrix n n ℂ)) (volume.restrict A) :=
    (continuousOn_of_forall_continuousAt fun p hp ↦ (hΦ_diff p hp).continuousAt).aemeasurable hA
  -- Fubini for null sets, against the image of the measure on `A` in the space of matrices
  have h_meas : MeasurableSet {z : Matrix n n ℂ × ℝ |
      IsUnit (((circleScalar z.2 : U J) : Matrix n n ℂ) * z.1 + 1)} := by
    simp only [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    measurability
  have h_swap : ∀ᵐ t, ∀ᵐ x ∂(volume.restrict A).map fun p ↦ (Φ p : Matrix n n ℂ),
      IsUnit (((circleScalar t : U J) : Matrix n n ℂ) * x + 1) :=
    (ae_ae_comm h_meas).1 (.of_forall ae_isUnit_circleScalar_mul_add_one)
  filter_upwards [h_swap] with t ht f
  set c : U J := circleScalar t
  obtain ⟨O, hO_ae, hO_meas, hO⟩ : ∃ O ∈ ae (volume.restrict A), MeasurableSet O ∧
      ∀ p ∈ O, p ∈ A ∧ IsUnit ((c : Matrix n n ℂ) * (Φ p : Matrix n n ℂ) + 1) :=
    ((ae_restrict_mem hA).and (ae_of_ae_map hΦ_meas ht)).exists_measurable_mem
  obtain ⟨hO_sub, hO_unit⟩ := forall₂_and.1 hO
  let Ψ (p : V) : Matrix n n ℝ := cayleyChartInv (c * Φ p)
  have h_chart (p : V) (hp : p ∈ O) :
      (cayleyDenom J (Ψ p)).det ≠ 0 ∧ cayleyChart J (Ψ p) = c * Φ p :=
    cayleyChart_cayleyChartInv _ (hO_unit p hp)
  have h_diff (p : V) (hp : p ∈ O) : DifferentiableAt ℝ Ψ p :=
    differentiableAt_cayleyChartInv_mul (hΦ_diff p (hO_sub p hp)) c (hO_unit p hp)
  -- near `p ∈ O` we have `Φ = c⁻¹ * cayleyChart J ∘ Ψ`, so `cayleyChart_jacobian` computes `w p`
  have h_jac (p : V) (hp : p ∈ O) :
      w p = |(e.symm ∘ₗ (fderiv ℝ Ψ p).toLinearMap).det| * cayleyDensity J (Ψ p) := by
    have h_near : ∀ᶠ q in nhds p, (Φ q : Matrix n n ℂ) =
        (c : GL n ℂ)⁻¹ * cayleyChart J (Ψ q) * (1 : GL n ℂ) := by
      filter_upwards [(((hΦ_diff p (hO_sub p hp)).const_mul _).add_const _).continuousAt
        (Units.nhds (hO_unit p hp).unit)] with q (hq : IsUnit _)
      simp [Ψ, cayleyChart_cayleyChartInv (c * Φ q) hq]
    rw [← hw p (hO_sub p hp)]
    exact (cayleyChart_jacobian (c : GL n ℂ)⁻¹ 1 1 (by simp) e (h_diff p hp).hasFDerivAt
      (h_chart p hp).1 h_near).2
  let F (y : Matrix n n ℝ) : ENNReal :=
    ENNReal.ofReal (cayleyDensity J y / volU (card n)) * f (cayleyChart J y)
  let e' : Matrix n n ℝ ≃L[ℝ] V := e.symm.toContinuousLinearEquiv
  -- `cayleyChart J ∘ e` recovers the rotated `Φ` from `e' ∘ Ψ`, and `Φ` is injective on `A`
  have h_inj : InjOn (e' ∘ Ψ) O := fun p hp q hq h_eq ↦ by
    refine hΦ_inj (hO_sub p hp) (hO_sub q hq) (mul_left_cancel (a := c) ?_)
    rw [← (h_chart p hp).2, ← (h_chart q hq).2, e'.injective h_eq]
  calc
    _ ≤ ∫⁻ p in O, .ofReal (w p / volU (card n)) * f (c * Φ p) :=
      lintegral_mono_set' (ae_imp_of_ae_restrict hO_ae)
    _ = ∫⁻ p in O, .ofReal |(e'.toContinuousLinearMap ∘L fderiv ℝ Ψ p).det| * F (e (e' (Ψ p))) :=
      setLIntegral_congr_fun hO_meas fun p hp ↦ by
        simp [F, e', h_jac p hp, h_chart p hp, mul_div_assoc, mul_assoc, ContinuousLinearMap.det,
          ContinuousLinearMap.toLinearMap_comp]
    _ = ∫⁻ v in (e' ∘ Ψ) '' O, F (e v) :=
      (lintegral_image_eq_lintegral_abs_det_fderiv_mul _ hO_meas (fun p hp ↦
        (e'.comp_hasFDerivAt_iff.2 (h_diff p hp).hasFDerivAt).hasFDerivWithinAt) h_inj (F ∘ e)).symm
    _ ≤ ∫⁻ v in e ⁻¹' {y | (cayleyDenom J y).det ≠ 0}, F (e v) :=
      lintegral_mono_set <| image_subset_iff.2 fun p hp ↦ by simpa [e'] using (h_chart p hp).1
    _ = lintegral volume f := by
      rw [he.setLIntegral_comp_preimage_emb (he.measurable.measurableEmbedding e.injective),
        lintegral_eq_cayleyChart]

/-! ### Invariance -/

/-- One half of `New.measurePreserving_haarU`. Let J, J' be hermitian involutions, a, b invertible
matrices and ε a nonzero real number with bᴴ (ε J) b = J', and φ : U(J) → U(J') a bijection of the
form g ↦ a g b. Then ∫ f ∘ φ over U(J) is at most ∫ f over U(J') for `volume` = `New.haarU`, for
every f : U(J') → [0, ∞]. -/
theorem lintegral_comp_le_haarU (a b : GL n ℂ) (ε : ℝˣ) (φ : U J ≃ U J')
    (hb : (b : Matrix n n ℂ)ᴴ * ε • J * b = J') (hφ : ∀ g : U J, (φ g : GL n ℂ) = a * g * b)
    (f : U J' → ENNReal) :
    ∫⁻ g : U J, f (φ g) ≤ ∫⁻ g : U J', f g := by
  -- Take `t` good in `lintegral_chart_rotate_le` for the chart `φ ∘ cayleyChart J`, with `-t` good
  -- for `cayleyChart J'`. Then `∫ f ∘ φ ≤ ∫ f (circleScalar (-t) * ·) ≤ ∫ f`.
  have h_jac (y : Matrix n n ℝ) (hy : (cayleyDenom J y).det ≠ 0) :
      DifferentiableAtU (φ ∘ cayleyChart J) y ∧
        |(skewCoords ∘ₗ logDerivU (φ ∘ cayleyChart J) y).det| = cayleyDensity J y := by
    simpa using cayleyChart_jacobian a b ε hb (.refl ℝ _) (Φ := φ ∘ cayleyChart J)
      (hasFDerivAt_id y) hy (.of_forall fun q ↦ by simp [hφ])
  have h_rot : ∀ᵐ t : ℝ, ∀ f : U J' → ENNReal,
      ∫⁻ y in {y | (cayleyDenom J y).det ≠ 0},
          .ofReal (cayleyDensity J y / volU (card n)) * f (circleScalar t * φ (cayleyChart J y)) ≤
        lintegral volume f :=
    lintegral_chart_rotate_le (Φ := φ ∘ cayleyChart J) (.refl ℝ (Matrix n n ℝ))
      (MeasurePreserving.id _) measurableSet_det_cayleyDenom_ne_zero
      (φ.injective.comp_injOn cayleyChart_injOn) (fun y hy ↦ (h_jac y hy).1)
      fun y hy ↦ (h_jac y hy).2
  have h_rot' : ∀ᵐ t : ℝ, ∀ f : U J' → ENNReal,
      ∫⁻ y in {y | (cayleyDenom J' y).det ≠ 0},
          .ofReal (cayleyDensity J' y / volU (card n)) * f (circleScalar t * cayleyChart J' y) ≤
        lintegral volume f :=
    lintegral_chart_rotate_le (J := J') (.refl ℝ _) (MeasurePreserving.id _)
      measurableSet_det_cayleyDenom_ne_zero cayleyChart_injOn
      (fun _ ↦ differentiableAtU_cayleyChart) fun _ ↦ abs_det_skewCoords_comp_logDerivU_cayleyChart
  obtain ⟨t, ht, ht'⟩ := (h_rot.and ((quasiMeasurePreserving_neg _).ae h_rot')).exists
  have h_cancel (g : U J') : circleScalar (-t) * (circleScalar t * g) = g :=
    Subtype.ext <| Units.ext <| by simp [circleScalar, Complex.exp_neg]
  calc ∫⁻ g, f (φ g)
      = ∫⁻ y in {y | (cayleyDenom J y).det ≠ 0}, .ofReal (cayleyDensity J y / volU (card n)) *
          f (circleScalar (-t) * (circleScalar t * φ (cayleyChart J y))) := by
        simp only [lintegral_eq_cayleyChart, h_cancel]
    _ ≤ ∫⁻ g, f (circleScalar (-t) * g) := ht fun g ↦ f (circleScalar (-t) * g)
    _ = ∫⁻ y in {y | (cayleyDenom J' y).det ≠ 0}, .ofReal (cayleyDensity J' y / volU (card n)) *
          f (circleScalar (-t) * cayleyChart J' y) := lintegral_eq_cayleyChart _
    _ ≤ lintegral volume f := ht' f

/-- Let J, J' be hermitian involutions, a, b invertible matrices and ε a nonzero real number with
bᴴ (ε J) b = J'. A bijection φ : U(J) → U(J') given by g ↦ a g b carries `New.haarU` J to
`New.haarU` J'. The cases b = 1 and a = 1 with J' = J are left and right invariance; a = b⁻¹ with
ε = 1 is conjugation by an isometry; ε = -1 compares U(J) with U(-J). In all cases the form Jg⁻¹dg
changes by the congruence S ↦ ε bᴴ S b, whose Jacobian is 1. -/
theorem measurePreserving_haarU (a b : GL n ℂ) (ε : ℝˣ) (φ : U J ≃ U J')
    (hb : (b : Matrix n n ℂ)ᴴ * ε • J * b = J') (hφ : ∀ g : U J, (φ g : GL n ℂ) = a * g * b) :
    MeasurePreserving φ := by
  have hφ_meas : Measurable φ := .subtype_mk (by measurability)
  refine ⟨hφ_meas, ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [lintegral_map hf hφ_meas]
  -- `lintegral_comp_le_haarU` for `φ` gives one inequality, and for `φ⁻¹ : g ↦ a⁻¹ g b⁻¹` the other
  refine le_antisymm (lintegral_comp_le_haarU a b ε φ hb hφ f) ?_
  have hb_inv : ((b⁻¹ : GL n ℂ) : Matrix n n ℂ)ᴴ * ε⁻¹ • J' * b⁻¹ = J := by
    rw [Matrix.mul_smul, Matrix.smul_mul, gram_inv_of_gram_eq hb, inv_smul_smul]
  have hφ_inv (g : U J') : (φ.symm g : GL n ℂ) = a⁻¹ * g * b⁻¹ := by
    obtain ⟨g, rfl⟩ := φ.surjective g
    simp [hφ, mul_assoc]
  simpa using lintegral_comp_le_haarU a⁻¹ b⁻¹ ε⁻¹ φ.symm hb_inv hφ_inv (f ∘ φ)

end

/-- The measure `New.haarU J` is a left Haar measure on U(J). -/
instance instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume : (volume (α := U J)).IsHaarMeasure := by
  -- A σ-finite left invariant measure is a multiple of Haar measure. The multiple is neither
  -- `0` nor `∞`, because some set has positive finite measure.
  have : SigmaFinite (haarU J) := by
    apply_rules [(measurePreserving_subtype_coe _).sigmaFinite,
      measurableEmbedding_cayleyChart.sigmaFinite_map, measurableSet_det_cayleyDenom_ne_zero]
  have : (haarU J).IsMulLeftInvariant :=
    ⟨fun g ↦ (measurePreserving_haarU g 1 1 (.mulLeft g) (by simp) (by simp)).map_eq⟩
  -- The density is positive on the domain of the chart, an open set that contains `0`.
  have h_pos : 0 < volume (univ : Set (U J)) := by
    rw [← lintegral_one, lintegral_eq_cayleyChart, setLIntegral_pos_iff, inter_eq_right.mpr]
    · show 0 < volume {y | (cayleyDenom J y).det ≠ 0}
      exact continuous_cayleyDenom.matrix_det.isOpen_support.measure_pos _
        ⟨0, by simp [cayleyDenom]⟩
    · exact fun y (hy : (cayleyDenom J y).det ≠ 0) ↦ by simp [hy, det_ne_zero]
    all_goals measurability
  obtain ⟨s, -, -, hs_pos, hs_fin⟩ := exists_subset_measure_lt_top .univ h_pos
  rw [haarMeasure_unique volume Classical.ofNonempty] at hs_pos hs_fin ⊢
  refine IsHaarMeasure.smul _ (fun h_zero ↦ by simp [h_zero] at hs_pos) fun h_top ↦ ?_
  rw [h_top, Measure.smul_apply, smul_eq_mul] at hs_pos hs_fin
  exact hs_fin.ne (ENNReal.top_mul (right_ne_zero_of_mul hs_pos.ne'))

end

end CompactDualMeasure

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.Defs
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.compactSpace_LocInt _root_.GRHReadable.New.instBorelSpaceLocField _root_.GRHReadable.New.instBorelSpace𝔸f _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousStar𝔸f _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instInvolutiveStarFinPlace _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceLocField _root_.GRHReadable.New.instMeasurableSpace𝔸f _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Harish-Chandra parameters, c_λ, deg_λ, e_λ and holomorphic discrete series

This file collects the definitions behind the discrete series of `G = New.USign ε`. A Harish-Chandra
parameter `λ` is stored as the integer vector `l = 2λ`, and the root `e_i - e_j` is positive when
`l j < l i`. The file proves elementary identities for `ρ`, `λ + ρ` and `Λ = λ + ρ - 2ρ_c`, and for
the gap condition. It then sets up Borel matrices, weights and holomorphic functions of weight `u`
for the holomorphic discrete series.

## Main definitions and results

* `New.HCParam.HasGap`, `New.HCParam.HasLargeGap`: `λ` is regular, each `λ i` lies in
  `(n - 1) / 2 + ℤ`, and entries of `λ` with opposite signs `ε` are far apart, at least by the gap.
* `New.paramAddRho`, `New.HCParam.lowestKType`, `New.HCParam.casimirValue`, `New.weylDimensionPoly`:
  `λ + ρ`, `λ + ρ - 2ρ_c`, `|λ|² - |ρ|²` and the product of the positive roots at `λ` divided by
  `∏_{i < n} i!`.
* `New.weightMinors`, `New.HCParam.flenstedJensen`, `New.HCParam.dsCoeff`: a product of principal
  minors (`New.principalMinor`), Flensted-Jensen's integral of such products over `K`, and the
  function `c_λ` that it defines.
* `New.HCParam.formalDegree`, `New.HCParam.dsKernel`: `deg_λ = (∫ |c_λ|²)⁻¹` for the measure
  `New.haarU`, and `e_λ = deg_λ * conj c_λ`.
* `New.IsPosFirstOrder`, `New.IsKDominant`, `New.HasHolGap`: the indices of sign `1` come first; a
  weight does not increase within a block; a weight jumps up by at least `γ` from the first block to
  the second.
* `New.IsHolOfWeight`: a function on a product of copies of the group extends analytically to the
  products `h * b`, `b` invertible triangular, transforming under `b` by the character of weight
  `u`; an optional second sign vector restricts `h` and `b` to block diagonal matrices.

Notions from other files:
* `New.USign`: for a vector of signs `ε`, the unitary group `U(J)` of the diagonal matrix
  `J = New.signMatrix ε` with entries `ε i`.
* `New.principalMinor`: the determinant of the square submatrix on the indices with a given
  property.
* `New.haarU`: a measure on `U(J)` obtained from Lebesgue measure by a Cayley chart; a Haar measure
  for a hermitian involution `J`.

## Relation to the literature

The definitions are part of three known results, each treated in another file:
* Flensted-Jensen's function as the coefficient of the lowest K-type of a discrete series, in
  `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes`;
* the lowest K-type and the Casimir value determine a discrete series coefficient, in
  `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`;
* the highest coefficient of a holomorphic discrete series and its reproducing property, in
  `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`.
-/

noncomputable section

/-!
## Harish-Chandra parameters, discrete series coefficients, formal degrees

* `New.maxCompactU`, `New.haarK`: the subgroup `K = G ∩ U(n)` and its Haar measure of mass one.
-/

section DiscreteSeriesDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Equiv _root_.Int _root_.Finset.Int _root_.ComplexConjugate _root_.Matrix.Norms.Operator

namespace New

variable {n : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ) (l : n → ℤ) (J g : Matrix n n ℂ)

/-! ### The Lie algebra and the exponential map -/

/-! ### Parameters and weights -/

/-! ### The compact subgroup -/

instance instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU : CompactSpace (maxCompactU ε) :=
  ((isClosed_U _).isClosedEmbedding_subtypeVal.restrictPreimage _).compactSpace (Y := U 1)

/-- The Haar measure of total mass one on the compact group K=U(diag ε)∩U(n). -/
def haarK : Measure (maxCompactU ε) := Measure.haarMeasure ⊤

/-! ### Block diagonal parts, parameters and discrete series coefficients -/

namespace HCParam

variable {ε : n → ℤˣ} (l : HCParam ε) (g z : Matrix n n ℂ)

/-- The integral ∫_K |m_l(k)|² dk over K = U(diag ε)∩U(n) with total mass one, where
m_l = `New.weightMinors l` is the product of principal minors of weight l. -/
abbrev kTypeNormSq : ℝ := ∫ k : maxCompactU ε, ‖weightMinors l k.val‖ ^ 2 ∂haarK ε

/-- Flensted-Jensen's integral ∫_K m_Λ(gk) conj(m_Λ(k)) / m_{−λ−ρ}(kᴴzk) dk divided by
∫_K |m_Λ|², for l = 2λ, Λ = λ+ρ−2ρ_c and m_w = `New.weightMinors w`. For a parameter l the
factor 1 / ∫_K |m_Λ|² is, by Schur's relations, the dimension of the K-type Λ. -/
def flenstedJensen : ℂ :=
  (∫ k : maxCompactU ε, weightMinors l.lowestKType (g * k.val) *
      conj (weightMinors l.lowestKType k.val) /
      weightMinors (-paramAddRho l) ((k.val : Matrix n n ℂ)ᴴ * z * k.val) ∂haarK ε) /
    l.lowestKType.kTypeNormSq

/-- The function c_λ(g) = Ξ(a, a⁻¹g) of a complex matrix g, with a the block diagonal part of g
and Ξ the normalised integral `New.HCParam.flenstedJensen`. On U(diag ε), for a parameter with a
gap, every splitting g = pzqᴴ with p, q block diagonal and z accretive gives the same value
(`New.dsCoeff_eq_integral_of_eq_mul_mul_conjTranspose`). -/
def dsCoeff : ℂ := l.flenstedJensen (blockDiagPart ε g) ((blockDiagPart ε g)⁻¹ * g)

end HCParam

export HCParam (kTypeNormSq HasGap lowestKType flenstedJensen dsCoeff )

end New

end DiscreteSeriesDefs

/-!
## Arithmetic of ρ, λ + ρ, Λ and the gap condition

Elementary facts about `ρ`, and, for a Harish-Chandra parameter `l = 2λ` with signs `ε i = ±1`
(`New.HCParam.HasGap`: distinct entries `≡ n - 1` mod 2, and `|l i - l j| ≥ 2h` whenever
`ε i ≠ ε j`), about `λ + ρ` and `Λ = New.HCParam.lowestKType l`.
-/

/-!
## Borel matrices, K-dominance and holomorphic functions of weight u

An integer vector `o`, usually injective, orders the indices; weights are integer vectors.

* `New.IsBorelMatrix`, `New.diagChar`, `New.blockDiagAlg`, `New.diagTorus`: the matrices of the
  Borel subgroup for `o`, their characters, the algebra of block diagonal matrices and the map
  from tuples in the circle to diagonal elements of the group.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.Ainf
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The ring A_inf, the elements ε, μ, τ, ξ, the kernel of θ and adic completeness

`G_p` is the absolute Galois group of `ℚ_p`, and `O_C` is the ring of integers of `ℂ_p`. Fontaine's
ring `A_inf = W(O^♭)` is built from the tilt `O^♭` of `O_C`, together with Fontaine's map
`θ : A_inf → O_C`, the Frobenius `φ`, and an action of `ℕ × G_p`.

## Main definitions and results

* `New.Period.OFlat`, `New.Period.CFlat`: the tilt O^♭ of O_C and its fraction field;
  `New.Period.Ainf`, `New.Period.WittCFlat`: their rings of Witt vectors; `New.Period.theta`:
  Fontaine's θ : A_inf → O_C.
* `New.Period.epsPow`: a homomorphism s ↦ ε^s from ℚ to O^♭ that untilts to primitive roots of
  unity; `New.Period.tau` = [ε^(1/p)] − 1, `New.Period.mu` = [ε] − 1, `New.Period.xi` with ξ τ = μ.
* `New.Period.FrobGal` = ℕ × G_p acts on O^♭ and A_inf, (n, g) as φⁿ g. Groups acting on O^♭ also
  act on C^♭ and W(C^♭). `New.Period.frobEnd` is φ.
* `New.Period.theta_eq_zero_iff_xi_dvd`: the kernel of `θ` is generated by `ξ`.
* `New.Period.mu_dvd_of_theta_frobEnd`: `μ` divides every element killed by all `θ φ ^ j`.
  `New.Period.tau_dvd_of_theta_frobEnd` gives the same for `τ` when only `j ≥ 1` is assumed.
* `New.Period.Ainf.isAdicComplete_span_pair`: `A_inf` is adically complete for the ideal of any two
  non-units.

Notions from other files:
* `New.actionOfHoms`: The action of a monoid M on a ring B by ring endomorphisms given by a family
  f(m) with f(1) the identity and f(ab) = f(a)∘f(b).
* `New.Variety.tiltMap`: For a ring homomorphism f: R → R', the induced ring homomorphism between
  the inverse limits of R/p and R'/p along x ↦ x^p.
* `New.shiftDiff`: For π in R, the operator (x_j) ↦ (x_j − π x_{j+1}) on sequences in an R-module.
* `New.Variety.IsAbsIntegrallyClosed`: A ring is absolutely integrally closed if every monic
  polynomial of positive degree over it has a root.
* `PreTilt.untilt`: The multiplicative map x ↦ x^♯ from the tilt of a ring R to R.
* `New.ThePrime p`: The class saying that the natural number p is prime.

## Relation to the literature

Known; see `Lib.PadicHodge.PeriodRings.DeRhamPeriods` for sources.
-/

noncomputable section

namespace New.Period

/-! ## Fontaine's ring A_inf from the tilt of O_C, with Frobenius and Galois actions -/

section Ainf

open _root_.MulSemiringAction _root_.GRHReadable.New.Variety _root_.Polynomial _root_.PreTilt _root_.IsOfFinOrder _root_.nonZeroDivisors _root_.WittVector _root_.Perfection _root_.NeZero _root_.Ideal.Quotient _root_.Fact _root_.ZMod _root_.ValuationRing _root_.Cardinal _root_.Complex _root_.IsPrimitiveRoot

variable {p : ℕ} [ThePrime p]

/-! ### The rings -/

/-! ### The elements ε, τ, μ, ξ -/

variable {A R N S : Type*} [CommRing A] [MulSemiringAction FrobGal A] [SMul N A] [CommRing R]
  [CharP R p] [CommRing S] {M : Type*} [Monoid M] (n : ℕ) (g : Gp p) (x : OFlat)

/-! ### Frobenius, the Galois action and the ℤ_p-algebra structures -/

open _root_.algebraMap

instance instIsScalarTowerPadicIntWittVector_solutions [CharP S p] [Algebra R S] : IsScalarTower ℤ_[p] (WittVector p R) (WittVector p S) :=
  .of_algHom ⟨_, wittVector_map_algebraMap _⟩

variable {G : Type*} [Group G] [MulSemiringAction G OFlat] [MulSemiringAction FrobGal S]

deriving instance Algebra ℤ_[p], Algebra Ainf, IsScalarTower ℤ_[p] Ainf, MulSemiringAction G,
  SMulCommClass G ℤ_[p] for @WittCFlat p _

end Ainf

/-!
## The kernel of θ on A_inf and divisibility by ξ, μ and τ

The method is successive approximation: a claim is checked modulo `p`, on the constant coefficient
in the valuation ring `O^♭`, and then lifted.
-/

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCategory
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Divided power ideal, p-adic test rings, tilt, Witt vectors and reduction modulo p

This file sets up basic objects of the p-adic and crystalline comparison, for a prime p.
O_C = `New.OC` is the ring of integers of ℂ_p, O♭ = `New.Period.OFlat` is its tilt, and
ξ = `New.Period.xi` generates ker θ in A_inf = W(O♭). The prime p is implicit in `New.Period.OFlat`
and `New.Period.xi`. The file defines the ideal 𝔡(S) of the x with n! ∣ x^n for all n, and
categories of p-complete p-torsion-free test rings. Finally, it collects the commutative algebra of
flatness, reduction modulo an element and Witt vectors that is used throughout the p-adic
comparison.

## Main definitions and results

* `New.Variety.pdIdeal`: the ideal 𝔡(S) of the x with n! ∣ x^n for all n.
  `New.Variety.pdIdeal_le_comap`: ring maps send 𝔡(B) into 𝔡(k).
* `New.Variety.IsCompleteTorsionFree` and `New.Variety.CrysTest`: p-torsion-free p-complete rings,
  and the category of such S-algebras. `New.Variety.CrysTest.restrictScalars` restricts scalars.
* `New.Variety.baseChangeMap`, `New.Variety.HasFlatBaseChange`: the map M ⊗ H^n(N, Φ) → H^n(N,
  M ⊗ Φ), and the statement that it is bijective for flat M.
* `New.Variety.IsCell`, `New.Variety.PadicTest`: cells, and p-adic tests, which are non-empty
  products S of cells with a map from O_C = `New.OC`.
* `New.Variety.PadicTest.tilt`, `New.Variety.algCompletion`, `New.Variety.wittFunctor`,
  `New.Variety.periodAlg`: tilt, p-adic completion, Witt vectors, and the completion of T ⊗ W(b)
  over A_inf.

Notions from other files:
* `New.Variety.Comparison`: A comparison from F on C to F' on C': a functor φ: C' → C with a natural
  transformation β: F∘φ → F'.

## Relation to the literature

Known; see `Lib.PadicComparison.Crystalline.ComparisonMap`, `Lib.PadicComparison.Completion`,
`Lib.PadicComparison.Descent.AlmostDescent` and `Lib.PadicComparison.HodgeTate.PeriodMap` for
sources.
-/

noncomputable section

namespace New.Variety

/-!
## The divided power ideal and p-complete p-torsion-free test rings

No divided power structure is chosen.
-/

/-!
## The test category and coefficient functors

The test category and the coefficient functors of the p-adic comparison theorems. Cohomology
`New.Variety.H` N F n is an Ext group of functors C → Ab, and `New.Variety.moduleCoeff` makes a
functor to modules into coefficients.
-/

section PadicTests

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CommAlgCat _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.AdicCompletion _root_.GRHReadable.New.Period _root_.WittVector _root_.ModuleCat _root_.GRHReadable.New.Variety.H

variable {C C' : Type 1} [Category C] [Category C'] {S : Type} [CommRing S] (p : ℕ) [ThePrime p]
  (T M : Type) [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M] [Module T M]
  [IsScalarTower S T M] (m : M) (φ : C' ⥤ C) (N : AbFunctor C) (Φ : C ⥤ ModuleCat S)

/-! ### Tensor products of coefficients -/

variable {Φ}

variable (S) [Algebra Ainf T]

/-! ### Cells and p-adic tests -/

namespace PadicTest

variable {p} (c : PadicTest)

/-- The ring S underlying a p-adic test, namely the product of its family of valuation rings. -/
abbrev ProdRing : Type := ∀ i : c.Index, c.Cell i

instance instNontrivialProdRing : Nontrivial c.ProdRing := Pi.nontrivial_at c.nonempty.some

/-- The ring S of a p-adic test is p-adically complete, since each of its factors is. -/
instance isAdicComplete_prodRing : IsAdicComplete (span {(p : c.ProdRing)}) c.ProdRing := by
  -- Congruence modulo `p ^ n` in the product is congruence modulo `p ^ n` in each factor.
  have h_smodEq (x y : c.ProdRing) (n : ℕ) :
      x ≡ y [SMOD (span {(p : c.ProdRing)} ^ n • ⊤ : Ideal c.ProdRing)] ↔
        ∀ i : c.Index, x i ≡ y i [SMOD (span {(p : c.Cell i)} ^ n • ⊤ : Ideal (c.Cell i))] := by
    simp only [smodEq_span_pow_iff_dvd, pi_dvd_iff, Pi.pow_apply, Pi.natCast_apply, Pi.sub_apply]
  refine { haus' := fun x hx ↦ funext fun i ↦ ?_, prec' := fun f hf ↦ ?_ }
  · exact (c.isCell i).haus (x i) fun n ↦ (h_smodEq x 0 n).mp (hx n) i
  · have h_lim (i : c.Index) : ∃ L : c.Cell i, ∀ n : ℕ,
        f n i ≡ L [SMOD (span {(p : c.Cell i)} ^ n • ⊤ : Ideal (c.Cell i))] :=
      (c.isCell i).prec' (fun n ↦ f n i) fun {m n} h_le ↦ (h_smodEq (f m) (f n) m).mp (hf h_le) i
    choose L hL using h_lim
    exact ⟨L, fun n ↦ (h_smodEq (f n) L n).mpr fun i ↦ hL i n⟩

/-- The tilt S^♭ of the ring S of a p-adic test, the inverse limit of S/p along Frobenius. -/
abbrev TiltRing : Type := PreTilt c.ProdRing p

instance instAlgebraOFlatTiltRing : Algebra OFlat c.TiltRing := (tiltMap c.structureMap).toAlgebra

end PadicTest

open _root_.GRHReadable.New.Variety.PadicTest _root_.Int

/-! ### Completion, Witt vectors and functors of points -/

end PadicTests

/-!
## Flatness, reduction modulo an element and Witt vectors

* `New.Variety.pFlat`: the nonzero nonunit p♭ = ξ mod p of O♭. `New.Variety.IsPerfectTorsionFree` is
  the class of perfect, p♭-torsion-free O♭-algebras.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCovers
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFinite𝔸f _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# p-adic tests: tilts, Fontaine's map, covers by tests and flat base change

A cell is a p-complete, absolutely integrally closed valuation ring in which p is neither zero nor a
unit. A p-adic test c is a non-empty product S = `c.ProdRing` of cells over O_C. Its tilt is
S♭ = `c.TiltRing`. ξ generates the kernel of Fontaine's map θ : W(S♭) → S, and
π = `New.Variety.pFlat` is ξ mod p. The file computes the tilt and the kernel of θ for tests. For
perfect b, it identifies algebra maps b → S♭ with algebra maps O_C ⊗ W(b) → S (`wittFunctor` sends b
to W(b) over A_inf, and `algBaseChange OC` is O_C ⊗_{A_inf} –), so tilting is fully faithful on
tests. It also produces cells over primes and covers by tests, and proves flat base change for
ℤ[Y∘ι], for ι full, faithful and with covering points, when Y is affinely covered.

## Main definitions and results

* `New.Variety.PadicTest.tiltPiEquiv`, `New.Variety.PadicTest.isPerfectTorsionFree_tilt`: S♭ is the
  product of the tilts of the cells; it is perfect and has no π-torsion.
* `New.Variety.PadicTest.ker_theta`: the kernel of Fontaine's θ : W(S♭) → S is generated by ξ.
* `New.Variety.PadicTest.thetaIso`: O_C ⊗_{A_inf} W(S♭) ≅ S, naturally in the test.
* `New.Variety.homTiltIso`: for perfect `b`, algebra maps `b → c.TiltRing` correspond to algebra
  maps `O_C ⊗ W(b) → c.ProdRing` by `f ↦ θ ∘ W(f)`, naturally in the test `c`.
* `New.Variety.hasCoveringPoints_padic`: if an algebra has a point in some test, then all its points
  in tests factor through a single point.
* `New.Variety.IsAffinelyCovered.hasFlatBaseChange`, `New.Variety.hasFlatBaseChange_of_iso_reprBy`:
  ℤ[Y∘ι] has flat base change (`New.Variety.HasFlatBaseChange`: its base change maps are bijective
  in all degrees) for affinely covered Y, when ι is full, faithful and has covering points. ℤ[Y] has
  flat base change for Y isomorphic to the points of an O_C-algebra.

Notions from other files:
* `New.OC`: The ring of integers O_C of the field C_p of p-adic complex numbers.
* `New.Variety.PadicTest.algFunctor`: The functor from p-adic tests to commutative O_C-algebras
  sending a test to its product ring S with its structure map; `reprBy B` is the functor of points
  R ↦ (algebra maps B → R), and `Sigma F` is the type of pairs (c, point of `F c`).
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.IsAffinelyCovered`: `X` is separated and, after restriction along `ι`, covered by one
  affine: there are a `k`-algebra `B` and a point `y` of `X(B)` such that, for every object `c`,
  each point of `X(ι c)` is the image of `y` under some map `B → ι c`.

## Relation to the literature

Known result: Tilting and untilting for products of perfectoid valuation rings over O_C. Only
products of p-complete absolutely integrally closed valuation rings over O_C are treated, and such a
ring is recovered from the Witt vectors of its tilt. Tilting is fully faithful, and maps from a
perfect algebra to the tilt are maps from its untilt. Source: B. Bhatt, M. Morrow, P. Scholze,
Integral p-adic Hodge theory, Publ. Math. IHES 128 (2018), Lemma 3.10; P. Scholze, Perfectoid
spaces, Publ. Math. IHES 116 (2012), Theorem 5.2.

See also `Lib.PadicComparison.Descent.AlmostDescent` and `Lib.Cohomology.Etale.FilteredLimits`.
-/

noncomputable section

namespace New.Variety

/-!
## Tilts of tests and the kernel of Fontaine's map

* `New.Variety.PadicTest.exists_isQuotientByElem`: the quotient of S by an idempotent e ≠ 1 is again
  a test.
-/

section TestProperties

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Period _root_.CategoryTheory.ConcreteCategory _root_.Perfection _root_.WittVector _root_.RingHom

variable {p : ℕ} [ThePrime p] (c : PadicTest)

namespace PadicTest

/-- Multiplication by `p` is injective on the ring of a p-adic test: each cell is a domain in which
`p ≠ 0`. -/
lemma isLeftRegular_p : IsLeftRegular (p : c.ProdRing) :=
  Pi.isLeftRegular_iff.2 fun i ↦ by simp [isRegular_iff_ne_zero, IsCell.p_ne_zero]

/-- For a p-adic test with cells W_i, the ring isomorphism from the tilt of ∏ W_i to the product
of the tilts W_i^♭ induced by the projections. -/
def tiltPiEquiv :
    Perfection (((i : c.Index) → c.Cell i) ⧸ span {(p : (i : c.Index) → c.Cell i)}) p ≃+*
      ((a : c.Index) → Perfection (c.Cell a ⧸ span {(p : c.Cell a)}) p) :=
  RingEquiv.ofBijective (RingHom.pi fun i ↦ tiltMap (p := p) (Pi.evalRingHom c.Cell i)) <|
    -- The tilt of a complete ring is the set of its sequences of compatible `p`-th roots
    -- (`quotientMulEquiv`), and such a sequence in a product is a family of such sequences.
    ((quotientMulEquiv ..).bijective_comp _).1 <|
      let split : Perfection (∀ i : c.Index, c.Cell i) p ≃ ∀ i : c.Index, Perfection (c.Cell i) p :=
        ((Equiv.piComm fun _ ↦ c.Cell).subtypeEquiv
            (by simp [funext_iff, forall_comm (α := ℕ)])).trans Equiv.subtypePiEquivPi
      (split.trans (Equiv.piCongrRight fun _ ↦ (quotientMulEquiv ..).1)).bijective

/-- Divisibility in the tilt of a test can be checked after untilting. -/
lemma dvd_of_untilt_dvd {x y : c.TiltRing} (h : x.untilt ∣ y.untilt) : x ∣ y := by
  -- Divisibility is tested in each cell, where it is `untilt_dvd_iff`.
  refine (map_dvd_iff c.tiltPiEquiv).mp (pi_dvd_iff.mpr fun i ↦ untilt_dvd_iff.mp ?_)
  -- The `i`-th component of the tilt of `z` untilts to the `i`-th component of `z.untilt`.
  have h_comp (z : c.TiltRing) : PreTilt.untilt (c.tiltPiEquiv z i) = z.untilt i :=
    untilt_tiltMap (Pi.evalRingHom c.Cell i) z
  simpa [h_comp] using pi_dvd_iff.mp h i

end PadicTest

end TestProperties

/-! ## Maps into the tilt and full faithfulness of tilting -/

/-!
## Cells over primes, covers by tests and flat base change

* `New.Variety.IsAffinelyCovered.devissage_bijective`: dévissage from representable to affinely
  covered functors.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.CrystallineRings
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Adic end GRHReadable.New.Adic
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The period rings A, B⁺, B and B_dR⁺: θ, Frobenius, domains and contraction

`New.Period.Ainf` is `A_inf`, for the prime `p` supplied by the class `ThePrime p`. In it, `ξ`
(`New.Period.xi`) generates the kernel of Fontaine's `θ`, `μ = [ε] - 1 = ξ τ` with
`τ = [ε^(1/p)] - 1`, where `ε ∈ O^♭` is a compatible system `(1, ζ_p, ζ_{p²}, …)` of `p`-power roots
of unity and `[·]` is the Teichmüller lift, and `φ` is the Frobenius. The map `θ` is defined on `A`,
`B⁺` and `B_dR⁺` (`New.Period.thetaBdR`). The file studies `A` modulo `p` and its divisibility by
powers of `p`. It shows that `θ` has kernel `ξ B⁺` on `B⁺` and that `B_dR⁺` is a discrete valuation
ring. It deduces that `A`, `B⁺` and `B` are domains.

## Main definitions and results

* `New.Period.Amax`: `A`, the `p`-adic completion of `A_inf[X] / (p X - ξ)`, with the existence half
  of its universal property, `New.Period.Amax.exists_lift`.
* `New.Period.BPlus`: `B⁺ = A[1/p]`; `New.Period.Bmax`: `B = B⁺[1/μ]`; `New.Period.BdRPlus`: the
  `ξ`-adic completion `B_dR⁺` of `B⁺`.
* `New.Period.actBmax`: the monoid `New.Period.FrobGal = ℕ × G_p`, with `G_p` the absolute Galois
  group of `ℚ_p`, in which `(n, g)` stands for `φ^n g`, acts on `A`, `B⁺` and `B`. On `B` this needs
  `New.Period.isUnit_smul_of_dvd_mu`, which rests on `New.Period.associated_p_frobEnd_xi`: `φ ξ` is
  `p` times a unit.
* `New.Period.thetaBPlus`: `θ` extends to `A`, with `X ↦ 0`, and to a map from `B⁺` onto `ℂ_[p]`
  (`New.Period.thetaBPlus_surjective`).
* `New.Period.BdRPlus.prime_xi`: `ξ` is prime in `B_dR⁺`, so `B_dR⁺` is a discrete valuation ring
  with uniformiser `ξ`.
* `New.Period.exists_Ainf_eq_of_contraction`: let `V ⊆ B⁺` (`New.Period.BPlus`) lie in the image
  `New.Period.amaxImage` of the period ring `A`, and let every `v ∈ V` satisfy `ξ ^ n v = u φ(w)`
  for some `w ∈ V`, with `u ∈ A_inf` fixed and `φ` the Frobenius. Then `p ^ (n + 1) V` lies in the
  image of `A_inf`: each application of `φ` improves an approximation by `A_inf` by one power of
  `p`.

Notions from other files:
* `New.Period.Ainf`: the ring `A_inf` of `p`-typical Witt vectors over the tilt `O^♭` of the ring of
  integers of `ℂ_p`.
* `New.Period.xi`: the element `ξ = ∑_{i < p} [ε^{1/p}]^i` of `A_inf`, so that `ξ τ = μ`.
* `New.Period.theta`: Fontaine's ring homomorphism `θ` from `A_inf` onto the ring `New.OC p` of
  integers of `ℂ_p`, sending the Teichmüller lift `[x]` to `x^♯`.

## Relation to the literature

Known; see `Lib.PadicHodge.PeriodRings.DeRhamPeriods` for sources.
-/

noncomputable section

section PeriodRings

namespace New.Period

open _root_.GRHReadable.Ideal _root_.Ideal _root_.Polynomial _root_.AdjoinRoot _root_.nonZeroDivisors _root_.GRHReadable.New.Adic _root_.Localization _root_.IsScalarTower _root_.algebraMap

variable {p : ℕ} [ThePrime p] (m : FrobGal) (a : Ainf)
  {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-! ### The rings -/

/-! ### The ring `B_dR⁺` -/

open _root_.GRHReadable.New.Period.Amax _root_.IsLocalization _root_.Localization.Away _root_.IsLocalization.Away _root_.Function _root_.MulSemiringAction

/-! ### The action of Frobenius and of the Galois group -/

/-- The image of φ(ξ) in the period ring A equals p up to a unit of A. -/
lemma associated_p_frobEnd_xi : Associated (p : Amax) ↑(frobEnd xi) := by
  -- Write `ξ = t + p u` with `t` a Teichmüller lift and `u` a unit. Then `φ ξ = t ^ p + p φ u`, and
  -- `t ^ p = p ^ 2 c` in `Amax`, so `φ ξ = p (p c + φ u)`, where the second factor is a unit.
  set t : Ainf := .teichmuller p (WittVector.constantCoeff xi) with ht
  obtain ⟨u, hu⟩ : ∃ u : Ainfˣ, p * u.val = xi - t := associated_p_xi_sub_teichmuller
  have h_mem : t ∈ span {(p : Ainf), xi} := by simp [ht, Witt.mem_span_pair_iff]
  obtain ⟨c, hc⟩ : (p : Amax) ^ 2 ∣ algebraMap _ _ (t ^ p) :=
    p_pow_dvd_of_mem_pow (pow_le_pow_right (Fact.out : p.Prime).two_le (pow_mem_pow h_mem p))
  set v : Amax := algebraMap _ Amax (frobEnd (u : Ainf)) with hv
  have h_eq : algebraMap _ Amax (frobEnd xi) = p * (p * c + v) := by
    rw [eq_add_of_sub_eq' hu.symm, map_add, frobEnd_teichmuller, map_add, hc]
    simp [hv, sq, mul_assoc, ← mul_add]
  -- `p c + φ u` is congruent to a unit modulo `p`, in a `p`-adically complete ring
  have h_dvd_sub : (p : Amax) ∣ p * c + v - v := ⟨c, add_sub_cancel_right _ _⟩
  have h_unit : IsUnit (p * c + v) := isUnit_of_dvd_sub ((u.isUnit.map _).map _) h_dvd_sub
  exact ⟨h_unit.unit, h_eq.symm⟩

/-! ### The map `θ` -/

end New.Period

end PeriodRings

/-!
## Structure of A: reduction modulo p and divisibility by powers of p

* `New.Period.Amax.exists_reduction_mod_p`: modulo `p` the ring A is the polynomial ring over
  `A_inf / (p, ξ)`.
* `New.Period.Amax.mem_span_pow_of_p_pow_dvd`: divisibility by `p ^ m` in A, of an element of
  `A_inf`, means membership in `(p, ξ) ^ m`.
-/

/-!
## The kernel of θ on B⁺ and B_dR⁺; B_dR⁺ is a discrete valuation ring

* `New.Period.thetaBPlus_eq_zero_iff`, `New.Period.thetaBdR_eq_zero_iff`: on `B⁺` and on
  `B_dR⁺` the kernel of `θ` is generated by `ξ`.
* `New.Period.BdRPlus.isUnit_iff`: the units of `B_dR⁺` are the `x` with `θ x ≠ 0`.
* `New.Period.BdRPlus.prime_xi`: `ξ` is prime in `B_dR⁺`, which is a discrete valuation ring;
  `A`, `B⁺` and `B` are domains.
-/

section BdRPlus

namespace New.Period

open _root_.algebraMap _root_.GRHReadable.New.Adic _root_.GRHReadable.Ideal _root_.Ideal _root_.Polynomial _root_.IsLocalization.Away _root_.IsScalarTower _root_.Algebra _root_.Ideal.Algebra _root_.IsScalarTower.Algebra _root_.GRHReadable.New.Period.Amax _root_.Function _root_.GRHReadable.New.Period.BPlus

variable {p : ℕ} {R : Type*} [ThePrime p]
  {y : BPlus} [CommRing R] [Algebra R BPlus] {x : BdRPlus} {a : Ainf}

/-! ### The ring `B⁺` -/

/-! ### `A_inf ∩ y B⁺ = y A_inf`: reduction modulo `(y, p ^ n)` extends to `Amax` -/

/-! ### Approximation by `A_inf` and the kernel of `θ` on `B⁺` -/

open _root_.GRHReadable.New.Period.BdRPlus

/-! ### `B_dR⁺` is a discrete valuation ring; the period rings are domains -/

instance instIsDomainBPlus : IsDomain BPlus := .of_faithfulSMul _ BdRPlus

instance instIsDomainAmax : IsDomain Amax := injective_Amax_BPlus.isDomain

instance instCharZeroAmax : CharZero Amax := thetaAmax.charZero

end New.Period

end BdRPlus

/-! ## The contraction lemma -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.PeriodRings.DeRhamPeriods
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Ainf end GRHReadable.New.Period.Ainf
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The cyclotomic action on μ, the period t, and the de Rham field B_dR

This file studies the Galois and Frobenius actions on Fontaine's period rings for `ℂ_[p]`. We write
A_inf = `New.Period.Ainf` (Witt vectors of `OFlat`, the tilt of the integers of `ℂ_[p]`),
ε = `New.Period.epsTilt` (a compatible system of `p`-power roots of unity in the tilt), μ = [ε] − 1,
ξ for the generator of the kernel of θ, φ for Frobenius (`New.Period.frobEnd`) and χ for the
cyclotomic character `New.cyclotomicGp`. Let B_dR⁺ = `New.Period.BdRPlus`, the ξ-adic completion of
B⁺ = `New.Period.BPlus`. The fraction field B_dR of B_dR⁺ contains B = B⁺[1/μ] and Q̄_p
equivariantly.

## Main definitions and results

* `New.Lift.mu_sq_dvd_smul_mu_sub`: in `New.Period.Ainf`, the Witt vectors of the tilt of the
  integers of `ℂ_[p]`, an element `g` of the Galois group `New.Gp p` sends `μ = [ε] - 1` to `χ(g) μ`
  modulo `μ ^ 2`. Here `ε` is `New.Period.epsTilt` and `χ` is the cyclotomic character. The
  divisibility `μ ^ 2 ∣ g μ - χ(g) μ` holds in `A_inf` itself; the proof checks it modulo every
  power of the ideal `(p, ξ)`, where `ξ` generates the kernel of Fontaine's map `θ`.
* `New.Period.exists_tPeriod`: some unit multiple `t` of `p μ` has `φ t = p t` and `g t = χ(g) t`.
* `New.Period.BdR`: the fraction field of B_dR⁺; G_p acts on it and B embeds in it equivariantly.
* An embedding of Q̄_p in B_dR⁺, got by lifting along θ since Q̄_p is formally étale over ℚ_p;
  `New.Period.thetaBdR_algebraMap_padicAlgCl` says it is a section of θ,
  `New.Period.BdR.smul_algebraMap_padicAlgCl` that it is G_p-equivariant.
* `New.Period.Bmax.fundamental_sequence_surjective`: (φ − 1, inclusion) maps B onto
  B × B_dR / B_dR⁺, the surjectivity in the fundamental exact sequence.

Notions from other files:
* `New.Period.Amax`: The ring A, the p-adic completion of A_inf[ξ/p]; B⁺ = A[1/p].
* `New.Period.mu`, `New.Period.tau`, `New.Period.xi`: The elements μ = [ε] − 1, τ = [ε^{1/p}] − 1
  and ξ = Σ_{0 ≤ i < p} [ε^{1/p}]^i of A_inf; ξτ = μ and φ(τ) = μ.

## Relation to the literature

Known result: Fontaine's period rings and the fundamental exact sequence. Here Colmez's B_max
replaces B_cris and the period t is built without logarithms. The part of Fontaine's regularity that
is used, namely that the invariants of the fraction field of B already lie in B, is proved in
`Lib.PadicHodge.Crystalline.Regularity` (`New.Period.fontaine_regularity`). Source: P. Colmez,
Théorie d'Iwasawa des représentations de de Rham d'un corps local, Ann. of Math. 148 (1998),
III.2-III.3; J.-M. Fontaine, Le corps des périodes p-adiques, Astérisque 223 (1994); X. Caruso, An
introduction to p-adic period rings (2019), §3.
-/

noncomputable section

/-! ## The action of G_p on μ modulo μ² -/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.GRHReadable.Ideal _root_.Ideal _root_.WittVector _root_.SModEq _root_.GRHReadable.New.Period.Ainf

variable {p : ℕ} [ThePrime p]

/-- Let `g` be an element of the Galois group `G_p` and `χ(g)` in `ℤ_[p]ˣ` its cyclotomic
character. Then `μ ^ 2` divides `g μ - χ(g) μ` in `A_inf`, where `μ = [ε] - 1`: the element `g`
sends `μ` to `χ(g) μ` modulo `μ ^ 2`. -/
lemma mu_sq_dvd_smul_mu_sub (g : Gp p) : mu ^ 2 ∣ g • mu - (cyclotomicGp g : ℤ_[p]) • mu := by
  -- As `p` does not divide `μ ^ 2`, it suffices (`dvd_of_forall_exists_sub_mem_span_pow`) to prove
  -- the divisibility modulo `(p, ξ) ^ m` for every `m`.
  have hp_not_dvd : ¬(p : Ainf) ∣ mu ^ 2 := by
    simp [Witt.p_dvd_iff, -constantCoeff_apply, constantCoeff_mu_ne_zero]
  refine dvd_of_forall_exists_sub_mem_span_pow prime_p.not_isUnit prime_xi.not_isUnit hp_not_dvd
    fun m ↦ ?_
  -- Let `u = [ε^{1/p^m}]` and let `a` be the cyclotomic character of `g` modulo `p ^ m`.
  let u : Ainf := teichmuller p ((frobeniusEquiv _ p).symm^[m] epsTilt)
  let a : ℕ := (cyclotomicCharMod ℂ_[p] (p ^ m) g : ZMod (p ^ m)).val
  have hu : u ^ p ^ m = 1 + mu := by simp [u, mu, ← map_pow]
  -- `θ u` is a `p ^ m`-th root of unity, as `u ^ p ^ m = 1 + μ` and `θ μ = 0`; `g` acts on it as
  -- the `a`-th power, and `ker θ = (ξ)`.
  have h_root : theta u ^ p ^ m = 1 := by
    simp [← map_pow, hu, theta_eq_zero_iff_xi_dvd.mpr (Dvd.intro tau xi_mul_tau)]
  have h_act : g • (theta u : ℂ_[p]) = (theta u : ℂ_[p]) ^ a :=
    smul_eq_pow_cyclotomicCharMod g (mod_cast h_root)
  have h_xi : xi ∣ g • u - u ^ a := by
    simpa [← theta_eq_zero_iff_xi_dvd, u, Subtype.ext_iff, sub_eq_zero] using h_act
  have h_pow : 1 + g • mu - (1 + mu) ^ a ∈ span {↑p, xi} ^ m := by
    simpa [← smul_pow', pow_right_comm u a, hu] using pow_p_pow_sub_mem_of_xi_dvd h_xi m
  -- The cyclotomic characters of the algebraic closure and of its completion agree.
  have h_chi : (p : ℤ_[p]) ^ m ∣ (cyclotomicGp g).val - a := by
    rw [cyclotomicGp,
      cyclotomicChar_eq_of_equivariant p (j := algebraMap _ ℂ_[p]) fun x ↦ (smul_coe_Cp g x).symm]
    exact (pow_dvd_cyclotomicChar_sub_iff m).mpr zmod_eq_natCast_val
  have h_lin : (p : Ainf) ^ m ∣ (cyclotomicGp g : ℤ_[p]) • mu - a * mu := by
    simpa [sub_mul, Algebra.smul_def] using (map_dvd (algebraMap _ Ainf) h_chi).mul_right mu
  -- Binomial expansion: `(1 + μ) ^ a = 1 + a μ + μ² x`.
  obtain ⟨x, hx⟩ : mu ^ 2 ∣ (1 + mu) ^ a - mu * a - 1 := by
    simpa using sq_dvd_add_pow_sub_sub mu 1 a
  have h_eq : g • mu - (cyclotomicGp g : ℤ_[p]) • mu - mu ^ 2 * x =
      (1 + g • mu - (1 + mu) ^ a) - ((cyclotomicGp g : ℤ_[p]) • mu - a * mu) := by
    linear_combination hx
  use x
  rw [h_eq]
  exact sub_mem h_pow (mem_of_dvd _ h_lin (pow_mem_pow (subset_span (by simp)) m))

end New.Lift

namespace New.Period

/-!
## The period t with φt = pt and gt = χ(g)t

The period is constructed without logarithms, in `New.Period.Amax`, the `p`-adic completion of
`A_inf[ξ / p]`.
-/

section PeriodT

open _root_.GRHReadable.New.Period.Amax _root_.Algebra _root_.algebraMap _root_.NeZero

variable {p : ℕ} [ThePrime p]

/-- Let `u` be an element of `Amax` divisible by `p`. Then for every `w` the equation
`c - u φ(c) = w` has a solution `c` in `Amax`, where `φ` is the Frobenius `frobEnd`. -/
lemma Amax.exists_sub_mul_frobEnd_eq {u : Amax} (hp_dvd : (p : Amax) ∣ u) (w : Amax) :
    ∃ c : Amax, c - u * frobEnd c = w := by
  -- `c ↦ c - u * φ c` is the identity modulo `p`, so it is onto by successive approximation
  let f : Amax →+ Amax := .id Amax - u • frobEnd.toAddMonoidHom
  have h_step (v : Amax) : ∃ n y : Amax, v = f n + (p : ℤ) • y := by
    obtain ⟨y, hy⟩ : (p : Amax) ∣ u * frobEnd v := hp_dvd.mul_right _
    exact ⟨v, y, by simp [f, ← hy]⟩
  simpa [f] using mem_range_of_approx f (map_zsmul f p) id h_step w

/-- The Frobenius `frobEnd` of `Amax` is the action of the Frobenius element `(ofAdd 1, 1)` of
`FrobGal`. -/
lemma frobEnd_eq_smul (x : Amax (p := p)) :
    frobEnd x = ((Multiplicative.ofAdd 1, 1) : FrobGal) • x :=
  rfl

/-- There is an element `t` of Colmez's period ring `Amax` (the p-adic completion of
`A_inf[X]/(pX − ξ)`) that is a unit multiple of `μ p`, where `μ = [ε] − 1` is the element `mu` of
`A_inf`. It satisfies `φ t = p t` and `g t = χ(g) t` for all `g` in `G_p = Gal(Q̄_p/Q_p)`, where `χ`
is the p-adic cyclotomic character.

The element `t` plays the role of Fontaine's period `t`, up to the factor `p`. -/
lemma exists_tPeriod : ∃ t : Amax,
    Associated (mu * p : Amax) t ∧
    frobEnd t = p * t ∧
    ∀ g : Gp p, g • t = (cyclotomicGp g : ℤ_[p]) • t := by
  -- Write `φ ξ = p u` with `u` a unit and `φ ξ - p = μ w`. Then `φ μ = p u μ`, and
  -- `t = μ (p + μ c)` works, where `c` solves `c - p u² φ c = w`.
  set μ : Amax := ↑mu with hμ
  obtain ⟨u, hu⟩ : ∃ u : Amaxˣ, p * (u : Amax) = frobEnd xi := associated_p_frobEnd_xi
  -- apply `φ` to `τ ∣ ξ - p`, with `φ τ = μ`
  obtain ⟨w, hw⟩ : μ ∣ p * u - p := by
    simpa [hu, hμ, -isUnit_map_iff] using
      map_dvd (algebraMap Ainf Amax) (map_dvd frobEnd tau_dvd_xi_sub_p)
  obtain ⟨c, hc⟩ : ∃ c : Amax, c - p * u ^ 2 * frobEnd c = w :=
    exists_sub_mul_frobEnd_eq (dvd_mul_right _ _) w
  have phi_μ : frobEnd μ = p * u * μ := by
    rw [hu, hμ, frobEnd_algebraMap, ← map_mul, ← frobEnd_tau, ← map_mul, xi_mul_tau, frobEnd_tau]
  let t : Amax := μ * (p + μ * c)
  -- expand `t` with `μ w = p u - p` and `c = w + p u² φ c`
  have t_eq : μ * p * (u + μ * u ^ 2 * frobEnd c) = t := by
    linear_combination μ * hw - μ ^ 2 * hc
  -- `φ t = p u μ (p + p u μ φ c)` is `p` times the left side of `t_eq`
  have phi_t : frobEnd t = p * t := by
    rw [map_mul, map_add, map_mul, map_natCast, phi_μ, ← t_eq]
    ring
  -- `p ∣ ξ ∣ μ` in `Amax`, so the last factor in `t_eq` is the unit `u` modulo `p`
  have h_p_dvd : (p : Amax) ∣ u + μ * u ^ 2 * frobEnd c - u := by
    simp [μ, ← xi_mul_tau, mul_assoc]
  have h_unit : IsUnit (u + μ * u ^ 2 * frobEnd c) := isUnit_of_dvd_sub u.isUnit h_p_dvd
  refine ⟨t, ⟨h_unit.unit, t_eq⟩, phi_t, fun g ↦ ?_⟩
  -- `δ = g t - χ(g) t` is divisible by every `p ^ n μ²`, so it vanishes
  set χ : ℤ_[p] := ↑(cyclotomicGp g)
  set δ : Amax := g • t - χ • t with hδ
  have phi_δ : frobEnd δ = p * δ := by
    have phi_smul : frobEnd (χ • t) = χ • frobEnd t := by simp only [frobEnd_eq_smul, smul_comm]
    simp [hδ, ← smul_frobEnd, phi_smul, phi_t, mul_sub]
  have h_dvd (n : ℕ) : p ^ n * μ ^ 2 ∣ δ := by
    induction n with
    | zero =>
      -- `g μ = μ² d + χ(g) μ` and `t = μ (p + μ c)`; expand `g t - χ(g) t`
      obtain ⟨d, hd⟩ : mu ^ 2 ∣ g • mu - χ • mu := Lift.mu_sq_dvd_smul_mu_sub g
      have h_gμ : g • μ = μ ^ 2 * d + algebraMap ℤ_[p] Amax χ * μ := by
        simp [μ, χ, eq_add_of_sub_eq hd, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
      have h_gt : g • t = g • μ * (p + g • μ * g • c) := by simp [t, smul_mul', smul_add]
      refine ⟨p * d + (algebraMap ℤ_[p] Amax χ + μ * d) ^ 2 * g • c - χ • c, ?_⟩
      rw [hδ, h_gt, h_gμ, Algebra.smul_def χ c, Algebra.smul_def χ t]
      ring
    | succ n ih =>
      -- applying `φ` to `δ = p ^ n μ² z` gives `p δ = p ^ n (p u μ)² φ z`; cancel `p`
      obtain ⟨z, hz⟩ := ih
      refine ⟨u ^ 2 * frobEnd z, mul_left_cancel₀ (ne (p : Amax)) ?_⟩
      rw [← phi_δ, hz, map_mul, map_mul, map_pow, map_pow, map_natCast, phi_μ]
      ring
  exact eq_of_forall_pow_dvd_sub p fun n ↦ dvd_of_mul_right_dvd (h_dvd n)

/-- A chosen element `t` of `Amax` with the three properties of `exists_tPeriod`. These properties
are unchanged when `t` is multiplied by a unit of `ℤ_[p]`, so they do not fix a normalisation. -/
noncomputable def tPeriodAmax : Amax := exists_tPeriod.choose

/-- In Colmez's ring `Amax` (A_max), the product of μ = [ε] − 1 (the Teichmüller lift of ε minus
one) with p is associated to the chosen period `tPeriodAmax`. That is, `mu * p` equals `tPeriodAmax`
times a unit of `Amax`. -/
lemma associated_mu_mul_p_tPeriodAmax : Associated (mu * p : Amax) tPeriodAmax :=
  exists_tPeriod.choose_spec.1

/-- The image of `tPeriodAmax` in `B_dR⁺`. It plays the role of `p` times Fontaine's period `t`. -/
noncomputable def tPeriod : BdRPlus := algebraMap Amax BdRPlus tPeriodAmax

end PeriodT

/-!
## The field B_dR, the embedding of Q̄_p, and the fundamental sequence

The de Rham period field and its relation to the crystalline ring. Notation:
B⁺ = `New.Period.BPlus`, B = B⁺[1/μ] = `New.Period.Bmax`, B_dR⁺ = `New.Period.BdRPlus` (the ξ-adic
completion of B⁺), with θ : B_dR⁺ → ℂ_p (`New.Period.thetaBdR`) and the Frobenius φ on B
(`New.Period.frobEnd`).
-/

section BdR

open _root_.GRHReadable.Ideal _root_.Ideal _root_.MulSemiringAction _root_.nonZeroDivisors _root_.AdicCompletion _root_.IsLocalization _root_.IsLocalization.Away _root_.GRHReadable.New.Period.BdRPlus _root_.GRHReadable.New.Period.Amax _root_.Algebra _root_.Ideal.Algebra _root_.Algebra.FormallySmooth _root_.IsScalarTower _root_.GRHReadable.New.Period.BPlus _root_.NeZero _root_.IsFractionRing _root_.Ideal.IsFractionRing _root_.algebraMap

variable {p : ℕ} [ThePrime p]
  {R : Type*} [CommRing R] [SMul (Gp p) R] [Algebra R BPlus] [SMulDistribClass (Gp p) R BPlus]
  {S : Type*} [CommRing S] [SMul R S]

/-! ### The Galois action on B_dR⁺ and the field B_dR -/

attribute [local instance] FormallyEtale.of_isSeparable

set_option synthInstance.maxHeartbeats 200000 in
/-- In B_dR⁺ the period t (`tPeriod`) equals ξ times a unit.

This is Fontaine's result that the period t is a uniformiser of B_dR^+, in the form that t and ξ
agree up to a unit. -/
lemma BdRPlus.associated_xi_tPeriod : Associated (xi : BdRPlus) tPeriod := by
  classical
  -- `tPeriod` is associated to `μ * p = ξ * τ * p`, and `τ`, `p` are units of `BdRPlus` since
  -- `thetaBdR` does not kill them.
  have h_xi : Associated (xi : BdRPlus) (algebraMap Amax BdRPlus (mu * p)) := by
    simp [associated_mul_isUnit_right_iff, ne, ← xi_mul_tau, ← IsScalarTower.algebraMap_apply,
      -p_mul_X]
  exact h_xi.trans (associated_mu_mul_p_tPeriodAmax.map _)

/-! ### θ, the embedding of Q̄_p, and the fundamental sequence -/

end BdR

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Basic
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Crystalline and potentially crystalline representations and admissibility

This file concerns a representation `ρ` of a group `Γ` on an `R`-module `T`. The group `Γ` carries a
homomorphism `j` (the field `toGp` of `New.Period.OverGp`) with open image in the Galois group
`New.Gp p` of `ℚ_[p]`. Tensor products are over `ℤ_[p]` and the period ring is `New.Period.Bmax`;
the class `ThePrime p` makes `p` a prime (it supplies the `Fact p.Prime` needed by `OverGp`).

"Near `1`" means along the filter `New.Period.nearOne`, which takes the place of passing to a finite
extension. Let `B` be a `ℤ_[p]`-algebra with an action of `New.Gp p`. The diagonal action
`New.Period.tensorAction` of `g` on `B ⊗ T` is `j(g) ⊗ ρ(g)`. For a filter `F` on `Γ`,
`New.Period.fixedPeriods ρ B F` is the set of elements of `B ⊗ T` fixed by the diagonal action for
`F`-almost all `g`. `New.Period.IsAdmissible ρ F` says that for `B = Bmax` this set spans `B ⊗ T`
over `B`.

## Main definitions and results

* `New.Period.IsCrystalline`, `New.Period.IsPotentiallyCrystalline`: the vectors of `Bmax ⊗ T` fixed
  by `Γ`, or fixed near `1` (`New.Period.Dpcris`), span `Bmax ⊗ T`.
* `New.Period.crysCocycles`: the functions `Γ → T` that become coboundaries in `Bmax ⊗ T`.
* `New.Period.hodgeTateMaps`, `New.Period.HasJumps`: Hodge–Tate maps `T → ℂ_[p]` of weight `u` along
  `γ : R → ℂ_[p]`, and the multiset of weights counted with the dimensions of these spaces.
* `New.Period.IsWeilPair`, `New.Period.linearFrob`, `New.Period.IsKilledBy`: the action of `φ ^ m s`
  on `Dpcris`, extended linearly, and the polynomials over `R` that annihilate it.
* `New.Period.IsAdmissible.tate_twist`, `New.Period.isAdmissible_of_cyclotomicGp_zpow`: twists by
  powers of the cyclotomic character, through the unit of `New.Period.exists_tate_twist_unit`.
* `New.Period.equivFun_tensorAction`: in the coordinates given by a finite basis `e` of `T`, the
  diagonal action is `New.Period.coordAction`.

Notions from other files:
* `New.Period.Bmax`: the period ring B⁺[1/μ] (Colmez's B_max), used here in place of B_cris.
* `New.Period.FrobGal`: the monoid ℕ × `Gp p`; on the period rings with a Frobenius `φ`, the pair
  `(n, g)` acts as `φ ^ n ∘ g`.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity`, `Lib.PadicHodge.BlochKato` and
`Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Period

/-! ## Crystalline representations, Hodge–Tate weights and linear Frobenius -/

section Defs

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Module _root_.DistribSMul _root_.RingHomClass

/-- A group `Γ` together with a homomorphism `j` from `Γ` to `Gp p` = Gal(Q̄_p/Q_p) whose image
is open. -/
class OverGp (Γ : Type*) (p : outParam ℕ) [Fact p.Prime] [Group Γ] where
  /-- The homomorphism from the group to `New.Gp p`. -/
  toGp : Γ →* Gp p
  /-- The image of the homomorphism is open in `New.Gp p`. -/
  isOpen_range : Fact (IsOpen (SetLike.coe toGp.range))

/-- A group `G` bundled with a homomorphism from `G` to `Gp p` = Gal(Q̄_p/Q_p) whose image is
open. -/
class GroupOverGp (p : outParam ℕ) [Fact p.Prime] where
  /-- The group. -/
  G : Type
  /-- The group structure on `G`. -/
  [group : Group G]
  /-- The homomorphism from `G` to `New.Gp p` with open image. -/
  [overGp : OverGp G p]

attribute [instance] OverGp.isOpen_range
attribute [instance] GroupOverGp.group GroupOverGp.overGp
attribute [instance_reducible] GroupOverGp.group GroupOverGp.overGp

export OverGp (toGp)

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p]
  (ρ : Representation R Γ T) (B : Type*) [CommRing B] [Algebra ℤ_[p] B] (u : ℤ)

/-- A bundled group over `Gp p` is read as its underlying type. -/
instance instCoeSortGroupOverGpType : CoeSort (GroupOverGp p) Type := ⟨(·.G)⟩

/-! ### Periods and crystalline cocycles -/

/-! ### Weil pairs and potentially crystalline representations -/

end Defs

/-! ### Hodge–Tate jumps and the linear Frobenius -/

/-!
## The filter near 1, fixed fields and embeddings of Q̄_p in ℂ_p

* `New.Period.flat_padicInt_of_algebra_padic`: a `ℚ_p`-algebra is flat over `ℤ_p`.
* `New.Period.nearOne_eq_nhds_one`: if `toGp` is an open embedding, the filter near `1` on `Γ` is
  the filter of neighbourhoods of `1`.
* `New.Period.localFieldOf`: the subfield of Q̄_p fixed by the image of `toGp`.
-/

end New.Period

/-!
## An order instance, and base change of bilinear pairings

The ideals of `O^♭` are linearly ordered, and a `ℤ_p`-bilinear pairing extends to `A ⊗ T`
compatibly with maps `ψ ⊗ f`.
-/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.LinearMap

variable {p : ℕ} [ThePrime p] {T T' T'' A A' : Type} [AddCommGroup T] [Module ℤ_[p] T]
  [AddCommGroup T'] [Module ℤ_[p] T'] [AddCommGroup T''] [Module ℤ_[p] T''] [CommRing A]
  [CommRing A'] [Algebra ℤ_[p] A] [Algebra ℤ_[p] A']
  (b : T →ₗ[ℤ_[p]] T' →ₗ[ℤ_[p]] T'')

/-- The `A`-bilinear map `(A ⊗ T) × (A ⊗ T') → A ⊗ T''` obtained from a `ℤ_p`-bilinear map
`b : T × T' → T''` by extension of scalars. -/
noncomputable def baseChangePairing : A ⊗[ℤ_[p]] T →ₗ[A] A ⊗[ℤ_[p]] T' →ₗ[A] A ⊗[ℤ_[p]] T'' :=
  (baseChangeHom ℤ_[p] A T' T'' ∘ₗ b).liftBaseChange A

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.TateSen
attribute [-instance] _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tate's vanishing theorem, Hodge–Tate elimination and the filtration of B_dR

Let `χ` be the cyclotomic character `New.cyclotomicGp` of `New.Gp p = Gal(ℚ̄_p/ℚ_p)`, where the
class `[ThePrime p]` says that `p` is prime. The file also defines the filtration tⁿ B_dR⁺ of the de
Rham period field B_dR = `New.Period.BdR`.

## Main definitions and results

* `New.Period.tate_eq_zero_of_cyclotomicGp_twist`: the only `x` in `ℂ_p` with
  `χ(g) ^ u g x = χ(g) ^ v x` for all `g` near `1` is `0` when `u ≠ v`.
* `New.Period.le_of_hodgeTate_stable`: for a subspace of `ℂ_p ^ ι` stable under the Galois action
  twisted by `χ ^ u i` in the coordinate `i`, the vectors of minimal support can be taken algebraic,
  fixed and supported on one weight, by the theorems of Tate and Ax.
* `New.Period.hodgeFil`: the step tⁿ B_dR⁺, with t = `New.Period.tPeriod` a uniformiser of the
  discrete valuation ring B_dR⁺ = `New.Period.BdRPlus`, on which g acts by g t = χ(g) t
  (`New.Period.smul_tUnit_zpow`).
* `New.Period.forall_smul_eq_iff_mem_localFieldOf`: an open subgroup fixes in ℂ_p exactly its fixed
  field K in Q̄_p.
* `New.Period.BdR.exists_sub_mem_of_smul_sub_mem`: an element of B_dR that is invariant modulo a
  B_dR⁺-submodule S is congruent modulo S to an element of K; S = 0 gives the invariants of B_dR.

Notions from other files:
* `New.Period.OverGp`, `New.Period.localFieldOf Γ`: a homomorphism j = `toGp` from a group `Γ` to
  `New.Gp p` with open image, and the subfield of Q̄_p fixed by that image.

## Relation to the literature

Known result: The Ax–Sen–Tate theorem and Tate's vanishing of the invariants of C_p(i). Ax's theorem
is not proved in this file; it comes from an imported file, as `ax_mem_closure_fixedField` and
`exists_algebraic_of_fixed_near_one`, without the constant. Tate's theorem is stated for H⁰ only, on
any open subgroup, and is proved from the boundedness of the normalised trace to Q_p. A consequence
is that invariants of B_dR modulo a submodule come from the base field. Source: J. Ax, Zeros of
polynomials over local fields: the Galois action, J. Algebra 15 (1970); J. Tate, p-divisible groups
(1967), §3; proofs in Fontaine–Ouyang 3.3-3.5 and Brinon–Conrad §14.

See also `Lib.PadicHodge.Crystalline.Regularity` and `Lib.PadicHodge.PeriodRings.DeRhamPeriods`.
-/

/-! ## Tate's vanishing theorem for cyclotomic twists of ℂ_p -/

/-!
## Elimination by vectors of minimal support

Elimination: a submodule `W` of a free module is contained in `W'` as soon as `W'` contains enough
vectors of `W` of minimal support.

* `New.Period.le_of_echelon`: the linear algebra, by induction on the support.
-/

/-!
## The filtration of B_dR and its Galois invariants

The relevant subgroup of `Gal(ℚ̄_p/ℚ_p)` is the image of `j = toGp : Γ → Gp p`, and K is
`New.Period.localFieldOf Γ`.
-/

namespace New.Period

variable {p : ℕ} [ThePrime p] (Γ : Type*) [Group Γ] [𝒥 : OverGp Γ p] {m n : ℤ} {x : BdR}
  {y : BdRPlus}

open _root_.GRHReadable.New.Period.BdRPlus _root_.Algebra _root_.IsDiscreteValuationRing _root_.IsFractionRing _root_.Submodule _root_.algebraMap

/-- The period `tPeriod` is a prime element of B_dR⁺: it is associated to the prime `ξ = xi` of
B_dR⁺, which divides exactly the `y` with `thetaBdR y = 0`. -/
lemma prime_tPeriod : Prime tPeriod := associated_xi_tPeriod.prime prime_xi

/-- The period `tPeriod` as a unit of the field `B_dR`. -/
noncomputable def tUnit : BdRˣ := Units.mk0 tPeriod (mod_cast prime_tPeriod.ne_zero)

/-- The step `tⁿ B_dR⁺` of the filtration of B_dR, a B_dR⁺-submodule, for any integer `n`. -/
noncomputable def hodgeFil (n : ℤ) : Submodule BdRPlus BdR := BdRPlus ∙ (tUnit ^ n).val

@[simp]
lemma algebraMap_mem_hodgeFil_zero : algebraMap BdRPlus BdR y ∈ hodgeFil 0 := by
  simp [hodgeFil, mem_span_singleton, smul_def']

/-! ### Galois action and invariants -/

end New.Period
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.HeisenbergModel
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Heisenberg.IsVacuum.modelInner_vacElem _root_.GRHReadable.New.Heisenberg.IsVacuum.modelInner_weilOp _root_.GRHReadable.New.Heisenberg.IsVacuum.transport_apply _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Heisenberg cocycles, vacua, the reproducing model and Schur's lemma

This file sets up an abstract setting for the Weil representation that covers the real places
and the adeles. The data are a topological abelian group `W` with a measure `μ`, a Heisenberg
cocycle `β` on `W`, and a vacuum `e` for it. It also defines multiplier actions of a group `G` on
`W`. The vacuum defines a space of integrable functions reproduced by a kernel, on which `W` acts
by a Heisenberg representation `ρ`. The file proves superposition and Schur's lemma for this model.

## Main definitions and results

* `New.Heisenberg W`: a continuous alternating bicharacter `β`, the cocycle of a Heisenberg group.
* `New.Heisenberg.IsVacuum`: a function `e` on `W` that plays the part of the matrix coefficient of
  a vacuum vector (a Gaussian, or a lattice indicator times a semicharacter).
* `New.Heisenberg.MultiplierAction`: a group `G` acting on `W` by symmetries, with a multiplier `Δ`
  that turns a double integral of `e` and `β` attached to the action into a given `c` (by default
  `1`).
* `New.Heisenberg.IsVacuum.Model`: integrable v with v x = ∫ v y β(y, x) e(x - y), a Banach space
  for the L¹ norm, with the representation `New.Heisenberg.IsVacuum.heisenbergRep`, the vector
  `New.Heisenberg.IsVacuum.vacElem` and the form `New.Heisenberg.IsVacuum.modelInner`.
* `New.Heisenberg.IsVacuum.form_eq_mul_modelInner`,
  `New.Heisenberg.IsVacuum.eq_smul_one_of_commute`: Schur's lemma. An invariant form is a multiple
  of the inner product, and a bounded operator that commutes with the representation is a scalar.
  `New.Heisenberg.IsVacuum.integral_form_eq_mul_modelInner` treats a form given as an integral.

## Relation to the literature

Known; see `Lib.Weil.Construction.WeilOperators` for sources.
-/

noncomputable section

/-!
## Heisenberg cocycles, representations, vacua and multiplier actions

* `New.Heisenberg.Rep`: isometric operators `ρ x` with `ρ x ∘ ρ y = β x y • ρ (x + y)`.
-/

/-!
## First properties of cocycles, representations and vacua

* `New.Heisenberg.IsVacuum.integral_norm_sq_eq_one`, `New.Heisenberg.IsVacuum.norm_le_one`: a vacuum
  has `L²` norm one and is bounded by one.
-/

section HeisenbergBasic

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex

namespace New.Heisenberg

end New.Heisenberg

end HeisenbergBasic

/-!
## A Heisenberg representation twisted by a group element

A group `G` acting on `W` and preserving the bicharacter `β` (a part of
`New.Heisenberg.MultiplierAction`) twists any Heisenberg representation: `New.Heisenberg.Rep.moveBy`
is `x ↦ ρ (g • x)`.
-/

/-!
## The L¹ reproducing model of a vacuum and Schur's lemma

* `New.Heisenberg.Rep.integrated`: the integrated action ∫ v y • R.ρ y f on any representation R.
* `New.Heisenberg.IsVacuum.map_eq_integral`, `New.Heisenberg.IsVacuum.hom_ext` (superposition):
  every v is the integral of the translates of the vacuum against v, so these translates determine
  bounded maps.
* `New.Heisenberg.IsVacuum.integrated_eq_smul`: in the model itself, the integrated action of v on
  w is w(0) • v.
-/

section Model

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.Subtype _root_.LinearMap _root_.DFunLike

namespace New.Heisenberg

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  (H : Heisenberg W) [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W}
  {e : W → ℂ} [he : IsVacuum H μ e]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-! ### The space and its norm -/

variable [μ.IsAddHaarMeasure]

namespace IsVacuum

variable {H} (x : W) (v w : Model H)

attribute [local simp] _root_.GRHReadable.New.Heisenberg.IsVacuum.norm_apply_le
attribute [local simp] _root_.GRHReadable.New.Heisenberg.IsVacuum.modelInner_apply
/-- The Heisenberg operators preserve the inner product of the model. -/
lemma modelInner_heisenbergOp :
    modelInner (heisenbergOp x v) (heisenbergOp x w) = modelInner v w := by
  -- β(x, y) has modulus one, and the integral is invariant under translation by `x`
  have h_point (y : W) : conj (H.β x y * v (y - x)) * (H.β x y * w (y - x)) =
      conj (v (y - x)) * w (y - x) := by simp [mul_mul_mul_comm]
  simp only [modelInner_apply, heisenbergOp_apply, h_point]
  exact integral_sub_right_eq_self (fun y : W ↦ conj (v y) * w y) x

omit [μ.IsAddHaarMeasure] in
lemma modelInner_self : modelInner v v = ∫ x : W, ‖v x‖ ^ 2 ∂μ := by
  simp only [modelInner_apply, RCLike.conj_mul]
  -- The integrand is the real function `‖v x‖ ^ 2`, cast to `ℂ`.
  norm_cast

end IsVacuum

/-! ### The integrated action -/

end New.Heisenberg

end Model

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Construction.WeilOperators
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Heisenberg.Rep end GRHReadable.New.Heisenberg.Rep
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Weil operators, orthogonal sums and transport of the reproducing model

This file defines the Weil operators of a multiplier action of a group `G` on `W` on the
reproducing model of a vacuum. It proves their cocycle relation, and shows that they preserve the
inner product. For cocycle `1` it defines the Weil representation and proves that it intertwines
the Heisenberg operators and is continuous. The file then treats orthogonal sums `W = W₁ × W₂`,
with tensor products of model vectors and Wiener's bound, and the transport of the model along
isomorphisms.

## Main definitions and results

* `New.Heisenberg.IsVacuum.weilOp_mul`, `New.Heisenberg.IsVacuum.modelInner_weilOp`: if c(g, 1) = 1,
  the Weil operators `New.Heisenberg.IsVacuum.weilOp` multiply up to the cocycle c and preserve the
  inner product.
* `New.Heisenberg.IsVacuum.weilRep`: for c = 1 the Weil representation; it intertwines ρ(x) and
  ρ(gx) (`New.Heisenberg.IsVacuum.weilRep_heisenbergOp`) and, for first countable G, is jointly
  continuous (`New.Heisenberg.IsVacuum.continuous_weilRep`). Elements that preserve `e` act by Δ(g)
  times substitution (`New.Heisenberg.IsVacuum.weilRep_apply_of_vacuum_smul`). The operator of g
  has norm at most ‖vac‖ |Δ(g)| (`New.Heisenberg.IsVacuum.norm_weilRep_le`).

Notions from other files:
* `New.Heisenberg.IsVacuum.Model`: the integrable functions v with v x = ∫ v y β(y, x) e(x - y),
  with the L¹ norm and the inner product `New.Heisenberg.IsVacuum.modelInner`.
* `New.Heisenberg.MultiplierAction`: an action of `G` on `W` preserving `β` and `μ`, with a
  multiplier `Δ` and a cocycle `c`.
* `New.Heisenberg.IsVacuum.heisenbergOp`, `New.Heisenberg.IsVacuum.vacElem`: the Heisenberg
  operators ρ(x) on the model and the vacuum `e` as an element of the model.

## Relation to the literature

This file contributes to the adelic Weil representation of a unitary group and the invariant theta
functional. See `Lib.Weil.MixedModel.ZeroTerm`. Sources: Weil; Kudla.

The usual proof of the product rule ω(g) ω(h) = ω(gh) compares ω with a Schrödinger model on a
Siegel parabolic subgroup of a split space, and then uses the Iwasawa decomposition and the sum
V ⊕ V⁻. The proof here does not use a Schrödinger model. The scalar c(g, h) in
ω(g) ω(h) = c(g, h) ω(gh) is an integral of three vacua times values of the multiplier
(`New.Heisenberg.IsVacuum.weilOp_inv_mul_weilOp_mul_weilOp`). Later files show directly that it is
1, from three local facts: a Gaussian determinant at the real places (`New.Fock.realAction`),
positivity at the split places and the sign of a Gauss sum at the inert places
(`New.stdLattice.mem_cocycleRadical`). The formulas of the Schrödinger model are then proved for the
slices in `Lib.Weil.MixedModel.ZeroTerm`.
-/

noncomputable section

/-!
## Weil operators: cocycle relation, unitarity and continuity

Below, `B` is an action of `G` on `W` with multiplier `Δ` and cocycle `c`
(`New.Heisenberg.MultiplierAction`), `A` one with cocycle `1`, `ρ = heisenbergOp` and
`vac = vacElem`.

* `New.Heisenberg.IsVacuum.weilOp`: the operator v ↦ Δ(g) ∫ v(y) ρ(gy) vac dμ(y).
* `New.Heisenberg.IsVacuum.integrated_moveBy_vacElem_eq_smul`: a nonzero overlap with the vacuum
  determines a unitary intertwining operator.
* `New.Heisenberg.IsVacuum.cocycleRadical`: the elements s with c(g, s) = 1 for all g, a subgroup.
-/

namespace New.Heisenberg.IsVacuum

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Heisenberg.Rep _root_.ContinuousLinearMap

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W} [μ.IsAddHaarMeasure]
  {e : W → ℂ} [he : IsVacuum H μ e]
  {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  {c : G → G → ℂ} (B : H.MultiplierAction μ e G c) (A : H.MultiplierAction μ e G) (g h k : G)
  (x : W) (v w : Model H)

/-! ### The operators of an action with a cocycle -/

/-! ### The Weil representation -/

attribute [local semireducible] _root_.GRHReadable.New.Heisenberg.IsVacuum.weilRep in
/-- The Weil operator of `g` intertwines ρ(x) with ρ(g • x): ω(g) ρ(x) v = ρ(g • x) ω(g) v. Here
ρ(x) is `heisenbergOp x`, v ↦ (z ↦ β(x,z) v(z − x)), acting on the model space of the vacuum `e`.
`A` is an action of `G` on `W` that preserves β and μ and has multiplier Δ and cocycle 1. -/
lemma weilRep_heisenbergOp :
    weilRep A g (heisenbergOp x v) = heisenbergOp (g • x) (weilRep A g v) := by
  simp [weilRep]

end New.Heisenberg.IsVacuum

/-!
## Orthogonal sums, tensor products of model vectors and Wiener's bound

* `New.Heisenberg.IsVacuum.wiener_bound`: a sum of coefficients along a group homomorphism into `W₁`
  is bounded by the number of terms that fall in a fixed compact set, times a constant `M` and the
  norm of the model vector `v`.
* `New.Heisenberg.OrthogonalSum.tmul`: the tensor product of model vectors, a product of functions.
  It is multiplicative for norms and inner products (`New.Heisenberg.OrthogonalSum.norm_tmul`,
  `New.Heisenberg.OrthogonalSum.modelInner_tmul`).
* `New.Heisenberg.OrthogonalSum.weilRep_tmul`, `New.Heisenberg.Rep.integrated_tmul`: the tensor
  product is compatible with the Weil representation and with the integrated action.
-/

/-!
## Transport of the model along a linear or conjugate linear isomorphism

Let `e`, `e'` be vacua (`New.Heisenberg.IsVacuum`) for Heisenberg cocycles on `W`, `W'`, and let
`φ : W' ≃ W` be an isomorphism of topological groups that matches the vacua and matches the cocycles
up to `σ`, the identity or the conjugation of `ℂ`. `New.Heisenberg.IsVacuum.transport` is the
`σ`-semilinear map `v ↦ σ ∘ v ∘ φ` between the models `New.Heisenberg.IsVacuum.Model` (integrable
functions reproduced by the vacuum kernel); `New.Heisenberg.IsVacuum.map_integral_and_map_vacuum` is
the change of variables behind it.
-/

end
end GRHReadable
end


