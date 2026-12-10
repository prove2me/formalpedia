-- Prove2me | Definitions.hex_7b.hex_15.Def_GRHReadableT179
-- name    : GRHReadableT179
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:56:44.901141+00:00
-- url     : https://prove2.me/theorems/7b15bb0b-0223-5a0a-a5cd-47fa0e28817d
-- title:
--   Definitions bundle GRHReadableT179 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 39 declarations of that development: 5 definitions, 1 instance and 33 theorems. The definitions and types are `GRHReadable.New.Data.sourceFormCoords`, `GRHReadable.New.Filling.Fits.besselChar`, `GRHReadable.New.Filling.Fits.besselRealEquiv`, `GRHReadable.New.Filling.Fits.besselRealToPi`, `GRHReadable.New.Filling.Fits.realCoords`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `New.OneLift.ComparisonOperator.GluingMaps`, `New.Spanning.Unfolding.BesselFormula`, `New.Spanning.Unfolding.FillingAdmissible`, `New.Spanning.Unfolding.PoincareSeries`, `New.Spanning.Unfolding.SeriesPeriod`.
--
--   **Imports.** It imports the bundles `GRHReadableT169`, `GRHReadableT170`, `GRHReadableT171` and `GRHReadableT172` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT186`, `GRHReadableT202`, `GRHReadableT203`, `GRHReadableT205`, `GRHReadableT212` and `GRHReadableT223`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_b4.hex_4e.Def_GRHReadableT169
import Definitions.hex_91.hex_dd.Def_GRHReadableT170
import Definitions.hex_bb.hex_34.Def_GRHReadableT171
import Definitions.hex_30.hex_87.Def_GRHReadableT172

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.PoincareSeries
attribute [-instance] _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Grading end GRHReadable.New.Grading
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Poincaré series of fitting spaces, unfolding, Petersson products and source form coordinates

This file builds Poincaré series from the Bessel functions of filling data S (`New.Filling`) on a
hermitian space V that fits S, and computes their Petersson products.

K = `New.Filling.latticeStabilizer` and K(M) = `New.Filling.principalLevel` are levels in the
lattice basis of S. Here K(M) is the kernel of reduction at the chosen places, and M in this
notation is the product of the two level primes, not an adelic point. For a graded space Y on V that
fits S, the groups attached to Y correspond to those of S under `New.Filling.Fits.adelicEquiv` and
`New.Filling.Fits.finiteEquiv`, and algebraic forms of level `S.sourceLevel` get coordinates indexed
by classes and indices.

## Main definitions and results

* `New.Filling.Fits`: V matches S; this gives the identifications `New.Filling.Fits.ratEquiv`
  (rational points), `New.Filling.Fits.realHomeomorph` (infinite places) and
  `New.Filling.Fits.finiteEquiv` (finite places).
* `New.Filling.Fits.cutBessel`, `New.Filling.Fits.poincareSeries`: a coordinate i of the Bessel
  function, cut off and supported on the coset of a class c, and the series ∑_a φ_a ∑_γ of these,
  a = (c, i).
* `New.Filling.Fits.petersson_poincare`: the Petersson products of translated series are the
  amplitude sums `New.Filling.amplitudeSum` times the volume of the level.
* `New.Filling.Fits.poincareMap`, `New.Filling.Fits.coe_poincareMap`: the series are forms of level
  `New.Filling.stdPrincipalLevel`, linear in φ.
* `New.Filling.Fits.sourceFormCoords`: algebraic forms of level `S.sourceLevel` as vectors of the
  Euclidean space on classes times indices.
* `New.Filling.Fits.finrank_levelSpace_eq_sourceDim`: the dimension of the space of these forms is
  the number of classes times the dimension of the weight, and it is positive.

Notions from other files:
* `New.Filling.besselFn`: W_i(y), the product over the infinite places v of the i_v-th coordinate of
  the local Bessel function W_v at y_v. Only the full (not the cut) function is used: `.full`.
* `New.Filling.classRep`, `New.Filling.classUnipotent`, `New.Filling.classCutoff`: for a class c,
  its representative h_c, the group 𝖴_c(M) of rational unipotent u with h_c⁻¹ u h_c ∈ K(M), and a
  cutoff β_c at the infinite places whose translates under 𝖴_c(M) sum to 1.
* `New.Filling.termsOver`: the rational γ such that h_c⁻¹ γ h_c' lies in K and has reduction s.
* `New.Shape.Form.besselU`: the Bessel unipotent group 𝖴: the isometries of
  `New.Shape.Form.splitGram` T that are block upper unitriangular for the levels
  `New.BesselIndex.level`, so trivial on the middle block.
* X₀ is the hermitian space on κ with the standard form, all signs +1; U(X₀) is its unitary group.

## Relation to the literature

The file also contains known results stated on this proof's data: Poincaré series along a Bessel
subgroup and their unfolding. See `Lib.DiscreteSeries.Bruhat.FloorGroups`.
-/

noncomputable section

/-!
## Groups of a graded fitting space and source forms in Bessel coordinates

* `New.Filling.Fits.adelicToFin_adelicEquiv_inclX`, `New.Filling.Fits.finiteEquiv_inclX`,
  `New.Filling.Fits.adelicToInf_inclX`: the embeddings of U(X₀) agree.
-/

namespace New.Filling.Fits

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Equiv _root_.GRHReadable.New.Grading

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
variable {ε : 𝔰.BesselIndex → ℤˣ} {l : NumberField.InfinitePlace E → HCParam ε}
  {kw : NumberField.InfinitePlace E → ℕ → ℕ}
variable {V : Space E 𝔰.BesselIndex ε} {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ}
  [DiscreteSeries.UnitarySignFrame 𝔰 ε]

/-- Under `X.adelicEquiv`, the Bessel group of the grading Y corresponds to the Bessel group
`besselS` of the adelic group of S. -/
lemma mem_besselGroup_iff_mem_besselS (X : S.Fits V l kw Y η) {g : New.G E ε} :
    g ∈ Y.besselGroup ↔ X.adelicEquiv g ∈ besselS := by
  -- Both groups prescribe entries `(i, j)` of the same matrix, in the columns `j` of the string
  -- vectors of grade `≥ 0`, to be those of the identity; check each block of columns.
  have h_entry (i j : 𝔰.BesselIndex) :
      (Y.indexEquiv.symm j).isRight ∧ 0 ≤ Y.gradeOf j ∧ Y.gradeOf i ≤ Y.gradeOf j ↔
        BesselIndex.level j ≤ BesselIndex.level i ∧
          (Floors.FloorGroups.floorOf j < 𝔰.n ∧ BesselIndex.level j < 𝔰.n ∨ 𝔰.n < 𝔰.n) := by
    simp only [X.gradeOf_eq_two_mul_sub_level]
    rcases j with j | (j | j) | j <;>
      simp [X.index_eq, BesselIndex.level, Shape.besselIndexEquiv] <;> grind
  exact forall₂_congr fun i j ↦ imp_congr_left (h_entry i j)

/-- At each infinite place v, the embedding `Y.inclX` of the adelic unitary group U(X₀) on κ,
rescaled into `𝔰.G₁`, is the embedding `toBesselH` applied to the component at v. -/
lemma adelicToInf_inclX (X : S.Fits V l kw Y η) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    S.adelicToInf (X.adelicEquiv (Y.inclX a)) =
      fun v : NumberField.InfinitePlace E ↦ toBesselH 𝔰 1
        ⟨a.1 v, signMatrix_one (n := 𝔰.κ) ▸ (a.1 v).property⟩ := by
  -- The diagonal rescaling `basisScale` is 1 on κ, so conjugating by it fixes this block matrix.
  have h_fst (v : NumberField.InfinitePlace E) (i j : 𝔰.κ) :
      ((G.toUnitary a).val i j).1 v = (a.1 v).val i j := rfl
  ext v (i | (i | i) | i) (j | (j | j) | j) <;>
    simp +contextual [adelicToInf_apply, coe_adelicEquiv_inclX, basisScale, toBesselH, h_fst,
      Matrix.one_apply, Nat.Prime.ne_zero, apply_ite Prod.fst, ite_apply]

/-- The change of coordinates `X.weylBesselEquiv` turns the Schur matrix of the transposes of the
g v into right multiplication by the Kronecker product of the local representations. -/
lemma weylBesselEquiv_vecMul (X : S.Fits V l kw Y η)
    (g : NumberField.InfinitePlace E → U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (x : WeylIndex 𝔰.κ kw → ℂ) :
    X.weylBesselEquiv x ᵥ* kroneckerPi (fun v : NumberField.InfinitePlace E ↦
        ((S.besselSystem v).rep (g v) : Matrix (S.besselSystem v).Index (S.besselSystem v).Index ℂ))
          =
      X.weylBesselEquiv
        (schur kw (fun v : NumberField.InfinitePlace E ↦ (g v : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ) *ᵥ x) :=
  X.exists_weylBesselEquiv.choose_spec g x

end New.Filling.Fits

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.BesselFormula
attribute [-instance] _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Bessel function as an integral over `R(F_∞)`

The group `R(F_∞)` is the product of the groups `R` at the infinite places. So the tensor product of
the local Bessel functions, each an integral over `R`, is one integral over `R(F_∞)`.

Notions from other files:
* `GInf E ε` is `G(F_∞)`, one copy of `U(diag ε)` for each infinite place of `E`, and `New.G E ε` is
  the adelic group `G(F_∞) × G(𝔸_f)` of the hermitian space `V`. The group `𝔰.G₁` is the complex
  unitary group of `ϱ` hyperbolic planes, the positive form with basis `𝔰.κ` and a negative vector.
* `S.Fits V l kw Y η`: the grading `Y` of `V` is standardly indexed, the Bessel system of the
  filling data `S` at each infinite place `v` has type `(l v, kw v)`, the kernel `typeKernel l ε` is
  idempotent, and the finite part of `V.x` is described by `S` and the central element `η`.
* `Y.besselGroup` is `R = U ⋊ H`, with `U = Y.unipotent` and `H` the unitary group of `κ`, embedded
  by `Y.inclX`; `Y.leviPart (n * Y.inclX a) = a`, and `Y.besselReal` is the group `R(F_∞)` of the
  real points of `R`.
* `𝔰.besselGraph` is the local group `R`, as pairs `(g, a)` in `G₁ × U(κ)` with `g (embedH a)⁻¹` in
  the local unipotent group `besselU`.
* `S.adelicToInf` takes the components at the infinite places in rescaled bases, and
  `h.realHomeomorph` identifies `G(F_∞)` with the product of copies of `G₁`: at each place it
  changes the basis and multiplies on the left by a fixed element, made from the distinguished
  matrix `V.x` of `V`.
* `𝔰.besselGraphMeasure` is the Haar measure `du dh` on the local group `R`, and
  `(l v).dsCoeffInFrame` is the coefficient of the discrete series of parameter `l v` on `G₁`.
* `S.besselSystem v` is the Bessel system at `v`. Its functions take values in `ℂ^I`, with
  `I = (S.besselSystem v).Index` finite, and `U(κ)` acts on `ℂ^I` by the unitary matrices
  `(S.besselSystem v).rep`. An element of `S.BesselCoord` is a choice of one index in `I` at each
  `v`, so `S.BesselCoord → ℂ` is the tensor product of the spaces `ℂ^I`.
* `WeylIndex 𝔰.κ kw` indexes a basis of the Weyl module of weight `kw`, in which forms take values.
* `h.weylBesselEquiv` is a fixed linear identification of the values of forms with the dual of the
  values of the Bessel function, and `ψ_U` is the generic character of `Y.unipotent`.

## Relation to the literature

Related work on Bessel periods and on second moments is listed in `New.Spanning.Unfolding.Moments`.
-/

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.NumberField

noncomputable section

namespace New

namespace Filling.Fits

open _root_.GRHReadable.New.RealPlace _root_.GRHReadable.New.DiscreteSeries

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {ε : 𝔰.BesselIndex → ℤˣ} {l : InfinitePlace E → HCParam ε}
  {kw : InfinitePlace E → ℕ → ℕ} {V : Space E 𝔰.BesselIndex ε}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ} [UnitarySignFrame 𝔰 ε]

/-! ### The group `R(F_∞)` place by place -/

/-- The homomorphism that takes a real point of the group of `V` to the components at the infinite
places (`S.adelicToInf`) of its image in the adelic group of `S` (`h.adelicEquiv`). At each place it
is a conjugation that carries `U(diag ε)` onto `G₁`. -/
def realCoords (h : S.Fits V l kw Y η) : GInf E ε →* InfinitePlace E → 𝔰.G₁ :=
  S.adelicToInf.comp (h.adelicEquiv.toMonoidHom.comp (MonoidHom.inl _ _))

/-- The homeomorphism `realHomeomorph` turns left translation by `s` into left translation by
`realCoords s`. -/
lemma realCoords_mul_realHomeomorph (h : S.Fits V l kw Y η) (s y : GInf E ε) :
    h.realCoords s * h.realHomeomorph y = h.realHomeomorph (s * y) :=
  (h.realHomeomorph_mul (s, 1) (y, 1)).symm

lemma coe_realCoordsHomeomorph (h : S.Fits V l kw Y η) :
    ⇑h.realCoordsHomeomorph = h.realCoords := by
  simp [funext_iff, realCoordsHomeomorph, mul_inv_eq_iff_eq_mul, realCoords_mul_realHomeomorph]

lemma isEmbedding_realCoords (h : S.Fits V l kw Y η) : Topology.IsEmbedding h.realCoords := by
  simpa only [coe_realCoordsHomeomorph] using h.realCoordsHomeomorph.isEmbedding

/-- Let `g` lie in `Y.unipotent`, the adelic unipotent group of the grading `Y` of `V`. Carry `g` to
the adelic unitary group of `S` by `h.adelicEquiv`. Then its component in `G₁` at each infinite
place `v` lies in `besselU`, the block upper unitriangular subgroup of `G₁`. -/
lemma adelicToInf_mem_besselU (h : S.Fits V l kw Y η) {g : New.G E ε} (hg : g ∈ Y.unipotent)
    (v : InfinitePlace E) :
    S.adelicToInf (h.adelicEquiv g) v ∈ besselU :=
  -- The diagonal change of basis at `v` keeps a matrix unitriangular.
  conj_mem_unitriangular (blockTriangular_diagonal _)
    ((h.mem_unipotent_iff_mem_besselU.mp hg).map_mem_agreeWithOneOn _)

/-- Suppose the hermitian space `V` of signs `ε` with grading `Y` fits the filling data `S` (the
hypothesis `h`), so that `h.adelicEquiv` identifies the adelic unitary group `New.G E ε` of `V` with
that of `S`. A point `g` with trivial finite part lies in the unipotent group `Y.unipotent` if, at
each infinite place, the component in `G₁` (`adelicToInf`) of its image under `h.adelicEquiv` lies
in `besselU`, the block upper unitriangular subgroup of `G₁`. -/
lemma mem_unipotent_of_snd_eq_one (h : S.Fits V l kw Y η) {g : New.G E ε} (h_fin : g.2 = 1)
    (h_inf : ∀ v : InfinitePlace E, S.adelicToInf (h.adelicEquiv g) v ∈ besselU) :
    g ∈ Y.unipotent := by
  refine h.mem_unipotent_iff_mem_besselU.mpr (mem_besselU.2 fun a b hab ↦ Prod.ext ?_ ?_)
  · -- The entries at the infinite places.
    ext v
    have h_entry : ((h.adelicEquiv g).val a b).1 v * (S.basisScale v b / S.basisScale v a) =
        (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) a b := by
      simpa only [S.adelicToInf_apply] using mem_besselU.1 (h_inf v) a b hab
    rcases eq_or_ne a b with rfl | h_ne
    · simpa using h_entry
    · simpa [one_apply, h_ne] using h_entry
  · -- The entries at the finite places.
    have h_matrix : ((h.adelicEquiv g).val a b).2 = V.ratCoordMatrixFin g.2 a b :=
      (congrFun₂ (V.ratCoordMatrixFin_snd g) a b).symm
    simp [h_matrix, h_fin, Space.ratCoordMatrixFin, one_apply, apply_ite]

/-- Let `s` be a real point of the group of `V`, and `a` an adelic point of the unitary group `H` of
the definite form on `𝔰.κ`, embedded by `Y.inclX`. The component in `G₁` at `v` of the adelic point
`(s, 1) * (Y.inclX a)⁻¹` is `realCoords s v`, the component of `(s, 1)`, times the inverse of the
component `a.1 v` of `a`, embedded in `G₁` by `embedH`. -/
lemma adelicToInf_mul_inv_inclX (h : S.Fits V l kw Y η) (s : GInf E ε)
    (a : New.G E (1 : 𝔰.κ → ℤˣ)) (v : InfinitePlace E) :
    S.adelicToInf (h.adelicEquiv ((s, 1) * (Y.inclX a)⁻¹)) v =
      h.realCoords s v * (embedH (unitSignEquiv 𝔰.κ (a.1 v)))⁻¹ := by
  rw [map_mul, map_mul, map_inv, map_inv, h.adelicToInf_inclX]
  -- Both sides put the same matrix into the middle block.
  rfl

/-- The components at the infinite places of an element `s` of `R(F_∞)`: the pair of the component
of `s` in `G₁` and of its Levi part in `U(κ)`. -/
def besselRealToPi (h : S.Fits V l kw Y η) :
    Y.besselReal →* InfinitePlace E → 𝔰.besselGraph :=
  .mk' (fun s v ↦ ⟨(h.realCoords s v, unitSignEquiv 𝔰.κ ((Y.leviPart ⟨(s.1, 1), s.2⟩).1 v)), by
      rw [Shape.mem_besselGraph_iff_mul_inv_mem, ← h.adelicToInf_mul_inv_inclX]
      exact h.adelicToInf_mem_besselU (Y.mul_inv_inclX_leviPart_mem ⟨(s.1, 1), s.2⟩) v⟩)
    fun s t ↦ by
      have h_levi : Y.leviPart ⟨((s * t).1, 1), (s * t).2⟩ =
          Y.leviPart ⟨(s.1, 1), s.2⟩ * Y.leviPart ⟨(t.1, 1), t.2⟩ := by
        rw [← map_mul]
        exact congrArg _ (Subtype.ext (by simp))
      ext v : 3
      · simp
      · simp only [h_levi]
        exact map_mul _ _ _

/-- The component in `G₁` at `v` of `besselRealToPi s` is that of `s`. -/
lemma besselRealToPi_apply_fst (h : S.Fits V l kw Y η) (s : Y.besselReal) (v : InfinitePlace E) :
    (h.besselRealToPi s v).val.fst = h.realCoords s v := rfl

/-- The component in `U(κ)` at `v` of `besselRealToPi s` is that of the Levi part of `s`. -/
lemma besselRealToPi_apply_snd (h : S.Fits V l kw Y η) (s : Y.besselReal) (v : InfinitePlace E) :
    (h.besselRealToPi s v).val.snd =
      unitSignEquiv 𝔰.κ ((Y.leviPart ⟨(s.val, 1), s.property⟩).fst v) := rfl

/-- The map `besselRealToPi` is continuous, as both components at each place are. -/
lemma continuous_besselRealToPi (h : S.Fits V l kw Y η) : Continuous h.besselRealToPi := by
  have h_coords : Continuous h.realCoords := h.isEmbedding_realCoords.continuous
  have h_levi : Continuous fun s : Y.besselReal ↦ Y.leviPart ⟨(s.1, 1), s.2⟩ :=
    Y.continuous_leviPart.comp (by fun_prop)
  refine continuous_pi fun v ↦ continuous_induced_rng.2 ?_
  change Continuous fun s : Y.besselReal ↦
    (h.realCoords s v, unitSignEquiv 𝔰.κ ((Y.leviPart ⟨(s.1, 1), s.2⟩).1 v))
  fun_prop

/-- Suppose the hermitian space `V` with grading `Y` fits the filling data `S`. Then
`besselRealToPi` is surjective: it maps `Y.besselReal`, the real points of the Bessel group
`R = U ⋊ H` of `Y`, onto the product over the infinite places of the local Bessel group
`𝔰.besselGraph`. -/
lemma besselRealToPi_surjective (h : S.Fits V l kw Y η) :
    Function.Surjective h.besselRealToPi := by
  -- Take the real point `s` of `G` and the real point `a` of `H` with the given components. Then
  -- `s a⁻¹` lies in `U` at each place, so `s` lies in `R` and has the Levi part `a`.
  intro q
  obtain ⟨s, hs⟩ : ∃ s : GInf E ε, h.realCoords s = fun v : InfinitePlace E ↦ (q v).val.1 := by
    simpa only [coe_realCoordsHomeomorph] using h.realCoordsHomeomorph.surjective fun v ↦
      (q v).val.1
  let a : GInf E (1 : 𝔰.κ → ℤˣ) := fun v ↦ (unitSignEquiv 𝔰.κ).symm (q v).val.2
  have ha_fin : (Y.inclX (a, 1)).2 = 1 := h.finiteEquiv.injective (by simp [h.finiteEquiv_inclX])
  have h_unip : (s, 1) * (Y.inclX (a, 1))⁻¹ ∈ Y.unipotent := by
    refine h.mem_unipotent_of_snd_eq_one (by simp [ha_fin]) fun v ↦ ?_
    rw [h.adelicToInf_mul_inv_inclX, hs, ContinuousMulEquiv.apply_symm_apply]
    exact Shape.mem_besselGraph_iff_mul_inv_mem.1 (q v).2
  have h_mem : (s, 1) ∈ Y.besselGroup := by
    simpa using mul_mem (Y.unipotent_le_besselGroup h_unip) (Y.inclX_mem_besselGroup (a, 1))
  have h_levi : Y.leviPart ⟨(s, 1), h_mem⟩ = (a, 1) := by
    simpa using Y.leviPart_mul_inclX h_unip (a, 1)
  refine ⟨⟨s, h_mem⟩, ?_⟩
  ext v : 3
  · rw [besselRealToPi_apply_fst, hs]
  · simp [besselRealToPi_apply_snd, h_levi, a]

/-- The group `R(F_∞)` is the product of the groups `R` at the infinite places: `besselRealToPi` as
an isomorphism of topological groups. -/
def besselRealEquiv (h : S.Fits V l kw Y η) :
    Y.besselReal ≃ₜ* (InfinitePlace E → 𝔰.besselGraph) :=
  -- The first components of the image are given by `realCoords`, an embedding of `G(F_∞)`.
  have h_emb : Topology.IsEmbedding h.besselRealToPi :=
    .of_comp h.continuous_besselRealToPi (g := fun q (v : InfinitePlace E) ↦ (q v).val.1)
      (by fun_prop) (h.isEmbedding_realCoords.comp .subtypeVal)
  { h_emb.toHomeomorphOfSurjective h.besselRealToPi_surjective with
    map_mul' := h.besselRealToPi.map_mul }

/-- Suppose the hermitian space `V` with grading `Y` fits the filling data `S` (the hypothesis `h`),
so that `besselRealToPi` identifies `Y.besselReal`, the real points of the Bessel group `R = U ⋊ H`,
with a product of copies of the local Bessel group `𝔰.besselGraph`. The latter has the Haar measure
`𝔰.besselGraphMeasure`, a product of Haar measures on its unipotent and Levi factors. For a real
constant `c`, the integral of any `F` against the product of these measures is `c` times the
integral of `F ∘ besselRealToPi` against the Haar measure `haar` of `Y.besselReal`. -/
lemma exists_integral_pi_eq (h : S.Fits V l kw Y η) :
    ∃ c : ℝ, ∀ F : (InfinitePlace E → 𝔰.besselGraph) → ℂ,
      ∫ q : InfinitePlace E → 𝔰.besselGraph, F q
          ∂(Measure.pi fun _ : InfinitePlace E ↦ 𝔰.besselGraphMeasure) =
        c * ∫ s : Y.besselReal, F (h.besselRealToPi s) ∂haar := by
  -- Both sides come from Haar measures on the product of the local groups, so they are
  -- proportional.
  let μ : Measure (InfinitePlace E → 𝔰.besselGraph) := Measure.pi fun _ ↦ 𝔰.besselGraphMeasure
  let ν : Measure (InfinitePlace E → 𝔰.besselGraph) := haar.map h.besselRealEquiv
  have : MeasurableMul 𝔰.besselGraph := ContinuousMul.measurableMul
  have : μ.IsHaarMeasure := Measure.pi.isHaarMeasure _
  have : ν.IsHaarMeasure := h.besselRealEquiv.isHaarMeasure_map haar
  refine ⟨haarScalarFactor μ ν, fun F ↦ ?_⟩
  have h_map : ∫ q, F q ∂ν = ∫ s : Y.besselReal, F (h.besselRealToPi s) ∂haar :=
    h.besselRealEquiv.toHomeomorph.measurableEmbedding.integral_map F
  calc _ = ∫ q, F q ∂(haarScalarFactor μ ν • ν) := by rw [← isMulLeftInvariant_eq_smul μ ν]
    _ = _ := by rw [integral_smul_nnreal_measure, h_map, NNReal.smul_def, Complex.real_smul]

/-! ### The three factors of the integrand -/

/-- The standard additive character of `E` at `-(M ϖ)⁻¹` times the sum `simpleRootSum` of the
entries at the simple roots of the image of `r` in the adelic group of `S`. Here `M = S.M` is the
product of the two level primes and `ϖ = S.deltaE` is the chosen generator of the different of `E`.
On `R(𝔸)` this is a character that is trivial on `H(𝔸)`; it extends `ψ_U` when the constant
`c = Y.genericConst` of `ψ_U` satisfies `ȷ * c = -(M ϖ)⁻¹`, where `ȷ = WeilData.j` is the purely
imaginary element of `E` fixed by the Weil data. -/
def besselChar (h : S.Fits V l kw Y η) (r : New.G E ε) : ℂ :=
  stdAddChar E (toAdele (-(S.M * S.deltaE : E)⁻¹) * simpleRootSum (h.adelicEquiv r))

/-- Suppose `V` fits `S`. Let `s` be a point of `GInf E ε = ∏_v U(diag ε)`, so that `(s, 1)` is the
adelic point with infinite part `s` and trivial finite part, and let `g_v = realCoords s v` be its
conjugate in the complex unitary group `G₁` at `v`. The inverse of `besselChar (s, 1)` is the
product over `v` of `wave (-simpleRootSum g_v)`. -/
lemma besselChar_inl_inv (h : S.Fits V l kw Y η) (s : GInf E ε) :
    (h.besselChar (s, 1))⁻¹ = ∏ v : InfinitePlace E, wave (-simpleRootSum (h.realCoords s v)) := by
  set x : S.G (𝔸 E) := h.adelicEquiv (s, 1) with hx
  set z : 𝔸 E := toAdele (-(S.M * S.deltaE : E)⁻¹) * simpleRootSum x with hz
  have hx_fin : S.adelicToFin x = 1 := by
    simpa [← hx, mul_assoc, eq_inv_mul_iff_mul_eq] using h.finiteEquiv_eq_conj_adelicToFin (s, 1)
  have hz_fin : z.2 = 0 := by
    simp [hz, ← S.simpleRootSum_adelicToFin, hx_fin, simpleRootSum_eq_zero_of_mem_besselH]
  have hz_inf (v : InfinitePlace E) :
      simpleRootSum (h.realCoords s v) = -Real.pi * 2 * Complex.I * z.1 v :=
    S.simpleRootSum_adelicToInf x v
  -- With `c = 2πi z_v` one has `c - c̄ = 2πi · 2 Re z_v`; multiply over the infinite places.
  have h_wave (v : InfinitePlace E) : wave (-simpleRootSum (h.realCoords s v)) =
      Complex.exp (2 * Real.pi * Complex.I * (2 * (z.1 v).re : ℝ)) := by
    rw [wave, hz_inf, Complex.sub_conj]
    exact congrArg Complex.exp (by simp [Complex.ext_iff, mul_assoc, mul_left_comm])
  calc (h.besselChar (s, 1))⁻¹ = (stdAddChar E z : ℂ)⁻¹ := rfl
    _ = Complex.exp (∑ v, 2 * Real.pi * Complex.I * (2 * (z.1 v).re : ℝ)) := by
        simp [stdAddChar, hz_fin, ← Complex.exp_neg, Finset.mul_sum, mul_assoc, mul_comm Complex.I]
    _ = ∏ v, wave (-simpleRootSum (h.realCoords s v)) := by simp only [Complex.exp_sum, h_wave]

/-- Suppose `V` fits `S` (the hypothesis `h`); in particular the Bessel system `S.besselSystem v` at
`v` has weight `kw v`. Let `ζ` be a vector of the Weyl module of weight `kw`, in the basis indexed
by `WeylIndex 𝔰.κ kw`. A point `a` of `GInf E 1`, the product over `v` of the compact unitary group
`U(κ)` on the index set `𝔰.κ`, acts on `ζ` by `conjWeylRep kw 0 a`, the Schur matrix of the complex
conjugate of `a`; the argument `0` is the exponent of the determinant twist. In the coordinates
`weylBesselEquiv` this action is the transpose of the Kronecker product `kroneckerPi` of the unitary
matrices `(S.besselSystem v).rep` by which `a⁻¹` acts on the values of the local Bessel
functions. -/
lemma weylBesselEquiv_conjWeylRep (h : S.Fits V l kw Y η) (a : GInf E (1 : 𝔰.κ → ℤˣ))
    (ζ : WeylIndex 𝔰.κ kw → ℂ) :
    h.weylBesselEquiv (conjWeylRep kw 0 a ζ) = h.weylBesselEquiv ζ ᵥ*
      kroneckerPi fun v : InfinitePlace E ↦
        ((S.besselSystem v).rep (unitSignEquiv 𝔰.κ (a v))⁻¹).val := by
  have h_transpose (v : InfinitePlace E) :
      (unitSignEquiv 𝔰.κ (a v))⁻¹.val.valᵀ = (a v).val.val.map (starRingEnd ℂ) := by
    rw [← map_inv, coe_unitSignEquiv, ← coe_map_conj_inv_eq_transpose, Subgroup.coe_inv, inv_inv,
      GeneralLinearGroup.val_map_apply]
  simp only [weylBesselEquiv_vecMul, h_transpose]
  simp [conjWeylRep, weylRep]

/-- Suppose `V` with grading `Y` fits `S` (the hypothesis `h`). Let `g`, `y` be points of
`GInf E ε = ∏_v U(diag ε)`, carried to `∏_v G₁` by `realHomeomorph`, and let `u v` be a vector of
the value space `ℂ^I` of the Bessel system at `v`, on which `U(κ)` acts by `rep`. The local
integrand `besselIntegrand l rep x u y` at `(r, a)` in the local Bessel group is
`l.dsCoeffInFrame (x⁻¹ r y) • wave (-simpleRootSum r) • rep a⁻¹ u`. Let `s` be a real point of the
Bessel group of `Y`; its components `besselRealToPi s v` are made with `realCoords`, and
`realCoords s * realHomeomorph y = realHomeomorph (s * y)`. At these components the tensor product
of the integrands, in coordinates `S.BesselCoord`, is the product of the coefficients at
`(realHomeomorph g)⁻¹ * realHomeomorph (s * y)`, times the inverse of `besselChar` at `s`, times the
tensor product of the `u v` moved by the Kronecker product `kroneckerPi` of the matrices `rep` of
the inverse of the Levi part of `s`. -/
lemma prod_besselIntegrand (h : S.Fits V l kw Y η) (g y : GInf E ε)
    (u : ∀ v : InfinitePlace E, EuclideanSpace ℂ (S.besselSystem v).Index) (s : Y.besselReal) :
    (fun i : S.BesselCoord ↦ ∏ v : InfinitePlace E,
      besselIntegrand (l v) (S.besselSystem v).rep (h.realHomeomorph g v) (u v)
        (h.realHomeomorph y v) (h.besselRealToPi s v) (i v)) =
      (∏ v : InfinitePlace E,
          (l v).dsCoeffInFrame ((h.realHomeomorph g v)⁻¹ * h.realHomeomorph (s * y) v)) •
        (h.besselChar (s.val, 1))⁻¹ • (kroneckerPi fun v : InfinitePlace E ↦ ((S.besselSystem v).rep
          (unitSignEquiv 𝔰.κ ((Y.leviPart ⟨(s.val, 1), s.property⟩).fst v))⁻¹).val) *ᵥ
          fun i : S.BesselCoord ↦ ∏ v : InfinitePlace E, u v (i v) := by
  ext i
  simp only [Pi.smul_apply, besselChar_inl_inv, ← realCoords_mul_realHomeomorph,
    kroneckerPi_mulVec_prod _ fun v ↦ (u v).ofLp, smul_eq_mul, ← Finset.prod_mul_distrib]
  -- Factor by factor this is the definition of `besselIntegrand`.
  rfl

/-- **The Bessel function as one integral.** Let `E` be a CM field, fix a unitary matrix that
carries the form of `G₁` to the diagonal form of signs `ε`, and suppose the hermitian space `V` with
grading `Y` and central element `η` fits the filling data `S`; in particular the Bessel system of
`S` at `v` has type `(l v, kw v)`. There are a point `g` of `GInf E ε = ∏_v U(diag ε)` and a linear
form `t` on the Weyl module of weight `kw`, whose basis is indexed by `WeylIndex 𝔰.κ kw`, with the
following property. Evaluate the tensor product `S.besselFn .full` of the local Bessel functions
(not their cuts) at a point `y`, carried to `∏_v G₁` by `realHomeomorph`, and pair it with a vector
`ζ` of the Weyl module, carried to the dual of the values of the Bessel function by
`weylBesselEquiv`. The result is the integral of `conj (typeKernel l ε (g⁻¹ s y)) (besselChar s)⁻¹
t(a ζ)` over `s = n a` in `Y.besselReal`, the real points of the Bessel group `R = U ⋊ H` of `Y`,
against the Haar measure `haar`, whose normalisation is absorbed in `t`. -/
theorem exists_besselFn_eq_integral (h : S.Fits V l kw Y η) :
    ∃ (g : GInf E ε) (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ),
      ∀ (y : GInf E ε) (ζ : WeylIndex 𝔰.κ kw → ℂ),
        h.weylBesselEquiv ζ ⬝ᵥ S.besselFn .full (h.realHomeomorph y) =
          ∫ s : Y.besselReal, conj (typeKernel l ε (g⁻¹ * s.val * y)) *
            ((h.besselChar (s.val, 1))⁻¹ *
              t (conjWeylRep kw 0 (Y.leviPart ⟨(s.val, 1), s.property⟩).fst ζ)) ∂haar := by
  -- Take the point with components `x v` and pair with the tensor product of the vectors `u v`;
  -- the constants `a v`, the formal degrees and the ratio `c` of the Haar measures go into `t`.
  have h_avg (v : InfinitePlace E) :
      ∃ (a : ℝ) (x : 𝔰.G₁) (u : EuclideanSpace ℂ (S.besselSystem v).Index), ∀ y : 𝔰.G₁,
        Integrable (besselIntegrand (l v) (S.besselSystem v).rep x u y) 𝔰.besselGraphMeasure ∧
          (S.besselSystem v).besselFn .full y =
            a • besselAverage (l v) (S.besselSystem v).rep x u y :=
    (h.isDiscreteSeriesBessel v).exists_eq_besselAverage
  choose a x u h_int h_eq using h_avg
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ F : (InfinitePlace E → 𝔰.besselGraph) → ℂ,
      ∫ q, F q ∂(Measure.pi fun _ : InfinitePlace E ↦ 𝔰.besselGraphMeasure) =
        c * ∫ s : Y.besselReal, F (h.besselRealToPi s) ∂haar :=
    h.exists_integral_pi_eq
  obtain ⟨g, rfl⟩ : ∃ g : GInf E ε, h.realHomeomorph g = x := h.realHomeomorph.surjective x
  let w : S.BesselCoord → ℂ := fun i ↦ ∏ v, u v (i v)
  let C : ℂ := (∏ v, (a v : ℂ)) * c / ∏ v, ((l v).formalDegree : ℂ)
  let t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ :=
    C • (dotProductBilin ℂ ℂ).flip w ∘ₗ h.weylBesselEquiv.toLinearMap
  refine ⟨g, t, fun y ζ ↦ ?_⟩
  let f (v : InfinitePlace E) : 𝔰.besselGraph → EuclideanSpace ℂ (S.besselSystem v).Index :=
    besselIntegrand (l v) (S.besselSystem v).rep (h.realHomeomorph g v) (u v) (h.realHomeomorph y v)
  have h_prod (s : Y.besselReal) :
      (fun i : S.BesselCoord ↦ ∏ v, f v (h.besselRealToPi s v) (i v)) =
        (∏ v, (l v).dsCoeffInFrame ((h.realHomeomorph g v)⁻¹ * h.realHomeomorph (s * y) v)) •
          (h.besselChar (s.1, 1))⁻¹ • (kroneckerPi fun v ↦ ((S.besselSystem v).rep
            (unitSignEquiv 𝔰.κ ((Y.leviPart ⟨(s.1, 1), s.2⟩).1 v))⁻¹).1) *ᵥ w :=
    h.prod_besselIntegrand g y u s
  have h_besselFn : S.besselFn .full (h.realHomeomorph y) = (∏ v, (a v : ℂ)) •
      fun i ↦ ∏ v, (∫ s, f v s ∂𝔰.besselGraphMeasure) (i v) := by
    simp [funext_iff, Filling.besselFn, f, h_eq, besselAverage, Finset.prod_mul_distrib]
  have ht (ξ : WeylIndex 𝔰.κ kw → ℂ) : t ξ = C * h.weylBesselEquiv ξ ⬝ᵥ w := rfl
  calc _ = (∏ v, (a v : ℂ)) * c * ∫ s : Y.besselReal,
          h.weylBesselEquiv ζ ⬝ᵥ fun i ↦ ∏ v, f v (h.besselRealToPi s v) (i v) ∂haar := by
        rw [h_besselFn, dotProduct_smul, dotProduct_prod_integral _ fun v ↦ h_int v _, hc,
          smul_eq_mul, mul_assoc]
    _ = _ := by
        -- Compare the integrands at `s` by the factorization `h_prod`.
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        simp only [h_prod, mul_assoc g⁻¹, h.conj_typeKernel, ht, C, weylBesselEquiv_conjWeylRep,
          dotProduct_smul, dotProduct_mulVec, smul_eq_mul]
        field_simp [h.prod_formalDegree_ne_zero]

end Filling.Fits

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.FillingAdmissible
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Shape end GRHReadable.New.Shape
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Filling data for admissible data: fit to Y₀, Bessel bounds, standing hypotheses

For admissible data `D`, the file shows that the filling data `New.Data.filling` fit the space `Y₀`.
It also shows that they satisfy the standing hypotheses `New.Filling.IsAdmissible`, so that the
general filling theorem applies.

## Main definitions and results

* `New.Data.filling_fits`: the filling data `New.Data.filling` fit the space `Y₀`
  (`New.Filling.Fits`).
* `New.Data.sourceFormCoords`: source forms in coordinates, indexed by pairs (class, Bessel
  coordinate).
* `New.Data.goodProjTranslate`: the map from forms of level `M` on `Y₀` to the image of the good
  idempotent `New.Data.e₀`. It is a translation followed by this idempotent, scaled by the order of
  the finite group `𝖦`.
* `New.Data.card_besselSystem_le_pow`, `New.Data.card_besselCoord_le_pow`: the Bessel system at one
  place has at most `b ^ (2 k)` coordinates, and their tensor product at most `b ^ (2 k f)`.
* `New.Data.log_filling_besselDegree_mem_Icc`: two-sided bounds for the logarithm of the degree of
  the Bessel systems.
* `New.Data.card_mul_card_classes_mul_prod_le`, `New.Data.card_sq_mul_mass_mul_prod_le`: two
  products built from group orders, class number, masses, dimensions and degrees are at most
  `(1 + b⁻⁹)` times `New.Filling.mainSecondMoment`. `New.Data.card_mul_prod_frameMass_le` states
  both.

Notions from other files:
* `New.Data.spaceY`: for an index `j`, the hermitian space `Y_j` with its adelic frame, hence its
  lattice `𝖬_j`, chosen as in `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`. Only `j = 0`
  occurs in this file.
* `New.Data.chosenGL`: The finite group 𝖦 = ∏ GL_r(𝔽_w), over the chosen places w above p₀ and p₁.
* `New.Data.targetParameter`: The entry i (from 0) of the target parameter at v: k/2 − 1 − i for
  i < k − 1, and Δ/2 − w_{i+2−k}(v) otherwise, where Δ/2 = `D.halfGap` and
  w_j(v) = `D.liftWeight j v`.
* `New.Filling.besselDegree`: The product over infinite places of the degrees of the Bessel systems.
* `New.Data.logLevelTarget`: a number `λ`, built from the mean of the `log (D.weight v)`, from
  `log (M rootDisc / 2π)` and from `log b`, with `λ ≤ log N ≤ λ + √(log b)`.
-/

noncomputable section

/-! ## Fit to Y₀, source forms in coordinates and the projection to target forms -/

namespace New.Data

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Shape _root_.Unitary _root_.Units

variable {P : Parameters} (D : Data P)

/-- The isomorphism that applies the central translation by `D.latticeScale 0` to a source form on
X₀ and takes its values at the class representatives, in the coordinates of the Bessel systems. -/
def sourceFormCoords :
    ↥D.SourceForm ≃ₗ[ℂ] EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) :=
  LinearEquiv.ofBijective (D.centralRep (D.latticeScale 0))
    (D.centralRep.apply_bijective (D.latticeScale 0)) ≪≫ₗ D.filling_fits.sourceFormCoords

end New.Data

/-!
## Bessel systems: number of coordinates, target parameter and degree

`New.Data.targetParameter v i` is numbered from 0, and `f` is the number of infinite places.
-/

/-!
## Number of classes, mean values and the standing hypotheses

The ratio of the main second moment to the second moment of the Bessel group is computed exactly
(`New.Data.mainSecondMoment_div_identitySecondMoment_eq`). The sizes of the degree, of the ratio of
the masses and of `N` then give the range of this ratio
(`New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc`).
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.SeriesPeriod
attribute [-instance] _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Poincaré map as a Poincaré series of the Bessel function

There are a real point `g₀` and a linear form `t` for which the form `D.poincareAt g₀ t φ`, which
represents the Bessel period of `φ`, is the Poincaré series of the Bessel function; the map
`D.poincare` is defined by such a choice. Pair the series with a form `y` of the conjugate type.
Unfolding gives a sum over the classes `c` of integrals over `U_c \ G(F_∞)`. Insert the integral
formula of the Bessel function, an integral over `R(F_∞)`, and move the quotient by `U_c` to that
variable; the conjugate kernel reproduces `y`, and the sum
`∑_c ∫_{U_c \ R(F_∞)} 𝒲 (s, h_c) y (s g₀, h_c) ds` remains. The period is a multiple of the same
sum, because `[R] / J'` is the disjoint union of the `U_c \ R(F_∞)`.

Notions from other files:
* `S.Fits V l kw Y η`: the space `V` with the grading `Y` and the central element `η` fits the
  filling data `S`; it identifies the adelic group of `V` with that of `S`.
* `h.poincareSeries φ`: the series `g ↦ ∑_a φ_a ∑_{γ ∈ G(F)} h.cutBessel a (γ g)`, where `a` runs
  over the pairs `(c, i)` of a class and a coordinate, and `h.cutBessel (c, i)` is `β_c` times the
  `i`-th coordinate of the Bessel function on `G(F_∞) × h_c J` and zero elsewhere.
* `Y.besselGroup`, `Y.unipotent`, `Y.inclX`: the group `R(𝔸)`, its unipotent radical and the
  inclusion of `H(𝔸)`, the unitary group of the form on the part `𝔰.κ` of the basis;
  `Y.ratBessel` is `R(F)`, `Y.besselReal` is `R(F_∞)`, `Y.besselFin` is `R(𝔸_fin)`, and
  `Y.besselMeasure` computes integrals over `[R] = R(F) \ R(𝔸)`.
* `J = S.stdPrincipalLevel` is the principal level, and `J' = R(𝔸_fin) ∩ J`.
* `h_c = h.classPoint c`, `U_c = S.classUnipotent c`, `β_c = S.classCutoff c`: the image in
  `R(𝔸_fin)` of `c.out * η⁻¹`, with `c.out` the representative of the class `c`; the group of
  rational unipotents `u` with `h_c⁻¹ u h_c ∈ J`; and a weight at the infinite places whose
  translates under `U_c` add up to one. An integral over a quotient by `U_c` is written as an
  integral against `β_c`.
* `h.besselChar`: the character of `R(𝔸)` given by the entries at the simple roots. The hypothesis
  `hj_genericConst` is `ȷ Y.genericConst = -(M ϖ)⁻¹`, with `ȷ = WeilData.j`, `M = S.M`,
  `ϖ = S.deltaE` and `Y.genericConst` the constant of `ψ_U = Y.unipotentChar`; it makes
  `h.besselChar` equal to `ψ_U` on `U(𝔸)`.
* `Y.sourceFn t φ`: the function `𝒲 (u a) = ψ_U (u) t (ǎ_∞⁻¹ φ (a_fin))` on `R(𝔸)`, where `ǎ_∞`
  is the action `conjWeylRep` of the real component `a_∞` of `a`.

## Relation to the literature

Unfolding a Poincaré series against an automorphic form is standard.
-/

noncomputable section

section Fits

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Function _root_.Function _root_.Fin _root_.Matrix.Fin

namespace New.Filling.Fits

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {ε : 𝔰.BesselIndex → ℤˣ} {l : NumberField.InfinitePlace E → HCParam ε}
  {kw : NumberField.InfinitePlace E → ℕ → ℕ} {V : Space E 𝔰.BesselIndex ε}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ} [DiscreteSeries.UnitarySignFrame 𝔰 ε]

/-! ### Rational points and the character of `R(𝔸)` -/

/-- If `V` fits `S` (`h`) and `σ` is a rational point of the unitary group of `S` whose image
`h.ratEquiv σ` lies in the Bessel group `Y.besselGroup`, then `σ` lies in the Bessel subgroup
`besselS`. -/
lemma mem_besselS_of_ratEquiv_mem_besselGroup (h : S.Fits V l kw Y η) {σ : S.G E}
    (hσ : (h.ratEquiv σ : New.G E ε) ∈ Y.besselGroup) : σ ∈ besselS := by
  rw [h.mem_besselGroup_iff_mem_besselS, h.adelicEquiv_ratEquiv] at hσ
  -- The equations that define `besselS` descend from the adeles to `E`.
  intro a b hab
  have h_entry : toAdele ((σ : GL 𝔰.BesselIndex E) a b) =
      (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸 E)) a b := hσ a b hab
  exact toAdele.injective (by simpa [Matrix.one_apply] using h_entry)

/-- The character `h.besselChar` is multiplicative on the Bessel group `R(𝔸)`. -/
lemma besselChar_mul (h : S.Fits V l kw Y η) {r r' : New.G E ε}
    (hr : r ∈ Y.besselGroup) (hr' : r' ∈ Y.besselGroup) :
    h.besselChar (r * r') = h.besselChar r * h.besselChar r' := by
  rw [h.mem_besselGroup_iff_mem_besselS] at hr hr'
  simp only [besselChar, map_mul h.adelicEquiv, simpleRootSum_mul hr hr', mul_add, map_add_eq_mul,
    Circle.coe_mul]

/-- The identification `h.adelicEquiv` of the adelic groups of `V` and `S` carries the inclusion
`Y.inclX` of `H(𝔸)` to the standard inclusion `toBesselH`. -/
lemma adelicEquiv_inclX (h : S.Fits V l kw Y η) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    h.adelicEquiv (Y.inclX a) =
      toBesselH 𝔰 (S.N : 𝔸 E) ⟨(G.toUnitary a).1, by simpa using (G.toUnitary a).2⟩ := by
  -- Both sides act on the block of `a` and fix the other basis vectors; compare the entries.
  have h_mat : (h.adelicEquiv (Y.inclX a)).val.val =
      gradedBlocks Y.indexEquiv Y.indexEquiv a.adeleMatrix 1 := Y.ratCoordMatrix_inclX a
  have h_block (i j : 𝔰.κ) : a.adeleMatrix i j = (G.toUnitary a).1.1 i j := rfl
  refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
  rw [h_mat]
  -- What is left after `simp` compares positions in the string.
  obtain i | (i | i) | i := i <;> obtain j | (j | j) | j := j <;>
    simp [h.index_eq, Shape.besselIndexEquiv, toBesselH, Matrix.one_apply, Fin.ext_iff, h_block] <;>
    lia

/-- The character `h.besselChar` of `R(𝔸)` is trivial on the image under `Y.inclX` of the adelic
unitary group `H(𝔸)` of the standard definite space on `κ`: `h.besselChar (Y.inclX a) = 1`. -/
lemma besselChar_inclX (h : S.Fits V l kw Y η) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    h.besselChar (Y.inclX a) = 1 := by
  rw [besselChar, h.adelicEquiv_inclX, simpleRootSum_eq_zero_of_mem_besselH (toBesselH_mem _),
    mul_zero, map_zero_eq_one, Circle.coe_one]

/-- For `r` in the Bessel group `Y.besselGroup` and any adelic point `a` of the unitary group of the
standard definite space, `h.besselChar` takes the same value at `r * (Y.inclX a)⁻¹` as at `r`. -/
lemma besselChar_mul_inv_inclX (h : S.Fits V l kw Y η) {r : New.G E ε}
    (hr : r ∈ Y.besselGroup) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    h.besselChar (r * (Y.inclX a)⁻¹) = h.besselChar r := by
  rw [← map_inv, h.besselChar_mul hr (Y.inclX_mem_besselGroup _), besselChar_inclX, mul_one]

/-- Suppose `V` with the grading `Y` fits the filling data `S`, and let `h.besselChar r` be the
standard additive character of `E` at `-(M ϖ)⁻¹ σ`. Here `M = S.M`, `ϖ = S.deltaE`, and `σ` is the
sum `simpleRootSum` of the entries of `r` at the simple roots, read in the adelic group of `S`. Let
`c = Y.genericConst` be the constant of the generic character `ψ_U = Y.unipotentChar`, and assume
`ȷ c = -(M ϖ)⁻¹`, with `ȷ = WeilData.j`. Then `h.besselChar u = ψ_U u` for every `u` in
`Y.unipotent`, the unipotent radical of the Bessel group. -/
lemma besselChar_eq_unipotentChar [WeilData E] (h : S.Fits V l kw Y η)
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹) {u : New.G E ε}
    (hu : u ∈ Y.unipotent) :
    h.besselChar u = Y.unipotentChar u := by
  -- With `σ` the sum of the entries at the simple roots, the trace is `c * (σ - star σ)`, and
  -- the standard character at `x` depends only on `(x + star x) / 2`. Take `x = j * c * σ` and use
  -- `star j = -j`, `star c = c`.
  let σ : 𝔸 E := simpleRootSum (h.adelicEquiv u)
  have h_trace : (Y.shift * V.ratCoordMatrix u).trace = toAdele (Y.genericConst : E) *
    (σ - star σ) := by
    have h_mat : V.ratCoordMatrix u = (h.adelicEquiv u).val.val := rfl
    rw [h.shift_eq_smul_besselCharMatrix, smul_mul_assoc, trace_smul, h_mat,
      trace_besselCharMatrix_mul, simpleRootSum_inv _ (h.mem_besselGroup_iff_mem_besselS.mp
        (Y.unipotent_le_besselGroup hu)), star_neg, ← sub_eq_add_neg, smul_eq_mul]
  have h_half : toAdele (WeilData.j / 2 : E) * (toAdele (Y.genericConst : E) * (σ - star σ)) =
    toAdele 2⁻¹ *
      (toAdele (WeilData.j * Y.genericConst : E) * σ + star
        (toAdele (WeilData.j * Y.genericConst : E) * σ)) := by
    simp [Y.genericConst.2, div_eq_inv_mul, sub_eq_add_neg, mul_add, mul_assoc]
  rw [besselChar, Grading.unipotentChar, h_trace, h_half, stdAddChar_inv_two_mul_add_star,
    hj_genericConst]

/-- Let `ȷ c = -(M ϖ)⁻¹`, with `ȷ = WeilData.j`, `c = Y.genericConst`, `M = S.M` and
`ϖ = S.deltaE`, so that `h.besselChar` extends the generic character `ψ_U`. Then `sourceFn t φ` at
`r ∈ R(𝔸)` is `h.besselChar r` times the coefficient `algFormCoeff 1 t φ` at the `H`-part
`Y.leviPart r` of `r`. -/
lemma sourceFn_eq_besselChar_mul [WeilData E] (h : S.Fits V l kw Y η)
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹)
    (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm (E := E) 𝔰.κ kw 0) (r : Y.besselGroup) :
    Y.sourceFn t φ r = h.besselChar r * algFormCoeff 1 t φ (Y.leviPart r) := by
  rw [Grading.sourceFn,
    ← h.besselChar_eq_unipotentChar hj_genericConst (Y.mul_inv_inclX_leviPart_mem r),
    h.besselChar_mul_inv_inclX r.2]

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ComplexConjugate

/-! ### The points `h_c` and the groups `U_c` -/

/-- A finite point `t` lies in the coset `h.classPoint c * S.stdPrincipalLevel` if and only if
`S.inclHFin η * h.finiteEquiv t`, in the lattice basis of `S`, lies in
`S.classRep c * S.principalLevel`. -/
lemma inv_classPoint_mul_mem_iff (h : S.Fits V l kw Y η) (c : S.Classes) (t : Gf E 𝔰.BesselIndex) :
    (h.classPoint c)⁻¹ * t ∈ S.stdPrincipalLevel ↔
      (S.classRep c)⁻¹ * (S.inclHFin η * h.finiteEquiv t) ∈ S.principalLevel := by
  simp [h.mem_stdPrincipalLevel_iff, classPoint, mul_assoc]

/-- For `u` in `S.classUnipotent c`, its image `h.ratEquiv u` in the discrete subgroup of `V` lies
in the Bessel group `Y.besselGroup`. -/
lemma ratEquiv_classUnipotent_mem_besselGroup (h : S.Fits V l kw Y η) {c : S.Classes}
    (u : S.classUnipotent c) : (h.ratEquiv u : New.G E ε) ∈ Y.besselGroup :=
  Y.unipotent_le_besselGroup (h.ratEquiv_mem_unipotent (mem_inf.mp u.2).1)

/-! ### The Bessel function as an integral over `R(F_∞)` -/

/-- Suppose `V` fits `S` and `ȷ Y.genericConst = -(M ϖ)⁻¹`, with `ȷ = WeilData.j`, `M = S.M` and
`ϖ = S.deltaE`, so that `h.besselChar` extends `ψ_U`. Let `ψ` be an algebraic form on `H`, let `t`
be any linear form on its space of values, and let `𝒲` be `sourceFn t` of the translate of `ψ` by
`η`. Let `s = u a` be a real point of `R = U ⋊ H`, so that `a_∞ = (Y.leviPart (s, 1)).1` is the real
component of its `H`-part, and let `h.classSection c s = (s, h_c)`. Then
`𝒲 (s, h_c) = ψ_U (u) t (ǎ_∞⁻¹ ψ (c.out))`, where `ǎ_∞` is the action of `a_∞` by `conjWeylRep` and
`ψ_U (u)` is written `h.besselChar (s, 1)`. -/
lemma sourceFn_classSection [WeilData E] (h : S.Fits V l kw Y η)
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹)
    (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ) (ψ : AlgForm (E := E) 𝔰.κ kw 0) (c : S.Classes)
    (s : Y.besselReal) :
    Y.sourceFn t (algFormRep kw 0 η ψ) (h.classSection c s) =
      h.besselChar (s.1, 1) *
        t (conjWeylRep kw 0 (Y.leviPart ⟨(s.1, 1), s.2⟩).1⁻¹ (ψ.val c.out)) := by
  have h_split : h.classSection c s =
      ⟨(s.1, 1), s.2⟩ * ⟨Y.inclX (1, c.out * η⁻¹), Y.inclX_mem_besselGroup _⟩ := Subtype.ext <| by
    simp [classSection, Grading.besselProdEquiv, classPoint_eq_inclXFin, Y.inclX_inr]
  have h_levi : (Y.leviPart ⟨(s.1, 1), s.2⟩).2 = 1 := Y.leviPart_snd_eq_one rfl
  rw [h_split, Y.sourceFn_mul_inclX, h.sourceFn_eq_besselChar_mul hj_genericConst,
    algFormCoeff_apply, h_levi]
  simp

/-- **The integral formula of the Bessel function, paired with the value of a form on `H`.** Suppose
`V` fits `S` and `ȷ Y.genericConst = -(M ϖ)⁻¹`, with `ȷ = WeilData.j`, `M = S.M` and `ϖ = S.deltaE`.
Then there are a real point `g₀` and a linear form `t` with the following property for every form
`ψ` on `H`, class `c` and real point `x` of the group of `V`. The value of `ψ` at the representative
`c.out`, taken to the coordinates of the Bessel function by the linear isomorphism
`h.weylBesselEquiv`, paired with the full, uncut Bessel function `S.besselFn .full` at the image of
`x` in the real group of `S`, is `∫_{R(F_∞)} conj e (g₀⁻¹ s⁻¹ x) 𝒲 (s, h_c) ds`. Here
`e = typeKernel l ε` is the kernel of the type, `(s, h_c) = h.classSection c s` with `h_c` the
finite point of `c`, and `𝒲 = sourceFn t` of the translate of `ψ` by `η`. -/
theorem exists_dotProduct_besselFn_eq_integral [WeilData E] (h : S.Fits V l kw Y η)
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹) :
    ∃ (g₀ : GInf E ε) (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ),
      ∀ (ψ : AlgForm (E := E) 𝔰.κ kw 0) (c : S.Classes) (x : GInf E ε),
        h.weylBesselEquiv (ψ.val c.out) ⬝ᵥ S.besselFn .full (h.realHomeomorph x) =
          ∫ s : Y.besselReal, conj (typeKernel l ε (g₀⁻¹ * s.1⁻¹ * x)) *
            Y.sourceFn t (algFormRep kw 0 η ψ) (h.classSection c s) ∂haar := by
  -- Invert the variable, as `R(F_∞)` is unimodular, and compare the integrands.
  obtain ⟨g₀, t, h_formula⟩ := h.exists_besselFn_eq_integral
  have := Y.isMulRightInvariant_haar_besselReal_besselFin.1
  have : SecondCountableTopology Y.besselReal := inferInstance
  refine ⟨g₀, t, fun ψ c x ↦ ?_⟩
  rw [h_formula, ← integral_inv_eq_self]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  let s' : Y.besselGroup := ⟨(s.1, 1), s.2⟩
  have h_inv : (⟨((s⁻¹).1, 1), (s⁻¹).2⟩ : Y.besselGroup) = s'⁻¹ := Subtype.ext (by simp [s'])
  have h_char : (h.besselChar ((s⁻¹).1, 1))⁻¹ = h.besselChar (s.1, 1) :=
    inv_eq_of_mul_eq_one_left <| by
      simp [s', ← h.besselChar_mul s'.2 (r' := ((s⁻¹).1, 1)) (s⁻¹).2, ← h.besselChar_inclX 1]
  simp only [h.sourceFn_classSection hj_genericConst, h_char, h_inv, map_inv]
  rfl

/-! ### The period, class by class -/

/-- The finite part of a point of the unipotent group of `Y`, in the lattice basis of `S`, lies in
the Bessel unipotent group `besselU`. -/
lemma adelicToFin_adelicEquiv_mem_besselU (h : S.Fits V l kw Y η) {u : New.G E ε}
    (hu : u ∈ Y.unipotent) : S.adelicToFin (h.adelicEquiv u) ∈ besselU :=
  toLatticeBasis_mem_besselU.mpr ((h.mem_unipotent_iff_mem_besselU.mp hu).map_mem_agreeWithOneOn _)

/-- Suppose `V` fits `S` (`h`) and `S` is admissible. Every point `r` of the Bessel group
`Y.besselGroup` can be moved by a rational point `γ` of `Y.ratBessel` so that the finite part of
`γ * r` lies in `h_c J` for some `c` in `S.Classes`. -/
lemma exists_ratBessel_mul_mem_coset (h : S.Fits V l kw Y η) [S.IsAdmissible] (r : Y.besselGroup) :
    ∃ γ ∈ Y.ratBessel, ∃ c : S.Classes,
      (h.classPoint c)⁻¹ * (γ * r : New.G E ε).snd ∈ S.stdPrincipalLevel := by
  -- Write `r = n a` and `a_fin η = δ c k` with `δ` rational, `c` a class and `k` in the level of
  -- the source forms, and approximate `n` by a rational unipotent `u`. Then `γ = δ⁻¹ u⁻¹` serves.
  let a : New.G E (1 : 𝔰.κ → ℤˣ) := Y.leviPart r
  let n : New.G E ε := r * (Y.inclX a)⁻¹
  obtain ⟨c, δ, k, h_dec⟩ : ∃ (c : S.Classes) (δ : U (stdSpace E 𝔰.κ).J) (k : S.sourceLevel),
      a.2 * η = stdEmbFin δ * c.out * k :=
    exists_eq_map_mul_rep_mul stdEmbFin S.sourceLevel (fun c ↦ c.out_eq) _
  let err (u : S.G E) := (S.inclHFin (a.2 * η))⁻¹ *
    ((S.adelicToFin (h.adelicEquiv n))⁻¹ * S.ratToFin u) * S.inclHFin (a.2 * η)
  obtain ⟨u, hu, h_approx⟩ : ∃ u ∈ besselU, err u ∈ S.principalLevel := exists_besselU_approx
    (h.adelicToFin_adelicEquiv_mem_besselU (Y.mul_inv_inclX_leviPart_mem r)) _
  let δ' : New.G E (1 : 𝔰.κ → ℤˣ) := (stdSpace E 𝔰.κ).ratEmbed δ⁻¹
  have hδ'_fin : δ'.2 = (stdEmbFin δ)⁻¹ := map_inv stdEmbFin δ
  have hu_rat : (h.ratEquiv u⁻¹ : New.G E ε) ∈ Y.ratBessel := mem_inf.mpr
    ⟨(h.ratEquiv u⁻¹).2, Y.unipotent_le_besselGroup (h.ratEquiv_mem_unipotent (inv_mem hu))⟩
  refine ⟨Y.inclX δ' * h.ratEquiv u⁻¹, mul_mem (Y.inclX_mem_ratBessel ⟨δ⁻¹, rfl⟩) hu_rat, c, ?_⟩
  -- Seen from the class `c`, the moved point is `k` divided by the error of the approximation.
  have h_eq : (S.classRep c)⁻¹ * (S.inclHFin η *
      h.finiteEquiv (Y.inclX δ' * h.ratEquiv u⁻¹ * (n * Y.inclX a)).2) =
      S.inclHFin k * (err u)⁻¹ := by
    simp only [finiteEquiv_eq_conj_adelicToFin, map_mul h.adelicEquiv, map_mul S.adelicToFin,
      adelicEquiv_ratEquiv]
    simp [err, adelicToFin_adelicEquiv_inclX, hδ'_fin, eq_mul_inv_of_mul_eq h_dec, ratToFin,
      mul_assoc]
  rw [inv_classPoint_mul_mem_iff, ← inv_mul_cancel_right r.1 (Y.inclX a), h_eq]
  exact mul_mem (IsAdmissible.sourceLevel_eq.le k.2) (inv_mem h_approx)

/-- Let `c`, `d` be classes, `J = S.stdPrincipalLevel` the principal level, and
`U_c = S.classUnipotent c`. Suppose the finite part of `g` lies in `h.classPoint d * J`, `γ` is in
`Y.ratBessel`, and the finite part of `γ g` lies in `h.classPoint c * J`. Then `c = d` and
`γ = h.ratEquiv u` for some `u` in `U_c`. -/
lemma eq_and_exists_classUnipotent_of_mem_coset (h : S.Fits V l kw Y η) [S.IsAdmissible]
    {c d : S.Classes} {g γ : New.G E ε} (hg : (h.classPoint d)⁻¹ * g.2 ∈ S.stdPrincipalLevel)
    (hγ : γ ∈ Y.ratBessel) (hγg : (h.classPoint c)⁻¹ * (γ * g).2 ∈ S.stdPrincipalLevel) :
    c = d ∧ ∃ u : S.classUnipotent c, (h.ratEquiv u : New.G E ε) = γ := by
  obtain ⟨hγ_rat, hγ_bessel⟩ : γ ∈ V.Γ ∧ γ ∈ Y.besselGroup := mem_inf.mp hγ
  obtain ⟨σ, rfl⟩ : ∃ σ : S.G E, (h.ratEquiv σ : New.G E ε) = γ :=
    ⟨h.ratEquiv.symm ⟨γ, hγ_rat⟩, by simp⟩
  have h_mem_level : S.translateByClassReps c d σ ∈ S.principalLevel := by
    rw [inv_classPoint_mul_mem_iff] at hg hγg
    simpa [translateByClassReps, ratToFin, mul_assoc,
      h.finiteEquiv_eq_conj_adelicToFin (h.ratEquiv σ),
      adelicEquiv_ratEquiv] using mul_mem hγg (inv_mem hg)
  obtain ⟨hcd, hσ⟩ := eq_and_mem_classUnipotent_of_besselS
    (h.mem_besselS_of_ratEquiv_mem_besselGroup hγ_bessel) h_mem_level
  exact ⟨hcd, ⟨σ, hσ⟩, rfl⟩

variable [WeilData E]

/-! ### The series represents the period -/

omit [WeilData E] in
/-- The coordinate `(c, i)` of a source form `ψ` is the `i`-th coordinate of its value at the
representative of the class `c`. -/
lemma sourceFormCoords_apply (h : S.Fits V l kw Y η)
    (ψ : levelSpace (algFormRep kw 0) S.sourceLevel) (c : S.Classes) (i : S.BesselCoord) :
    h.sourceFormCoords ψ (c, i) =
      h.weylBesselEquiv ((ψ : AlgForm (E := E) 𝔰.κ kw 0).val c.out) i :=
  rfl

end New.Filling.Fits

end Fits

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.GluingMaps
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.DescentPair end GRHReadable.New.DescentPair
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The first factors and the gluing maps

The first factors `φ″_{ϑ,i}` on `V″` are integral away from `Q` and small for `ϑ = 1`, and their
theta series satisfy `c′_ϑ Ξ_{ϑ,i} = c″ 𝖥_i` with functions `𝖥_i` that do not depend on the twist.
Gluing them to forms on `V°` gives the map `glue_ϑ` to forms on `V_j`. Its adjoint, the period,
satisfies `c′_ϑ glue_ϑ* Θ_{j,ϑ} = Θ°`, where `Θ°` does not depend on the twist and is injective,
because products span. The map `glue_ϑ` keeps integrality away from `Q`, is short for `ϑ = 1`, and
takes the image of `Θ°` to forms orthogonal to the false lifts. The comparison operator, an integer
multiple of `glue_ϑ glue_ϑ*`, is built from it in `New.OneLift.LiftVolumeHeight`.

In the code `φ″` is `firstFactor`, `Ξ` is `firstFactorPairing`, `𝖥` is `choiceFn`, `glue_ϑ` is
`glue j ϑ` and `Θ°` is `periodLift`. The integer `M` is `D.M`, its factor `ϖ` is `D.piM`, and `Q` is
the set of places of the twist `ϑ`.

Notions from other files:
* `descentPair ϑ j`: the spaces `W_j` and `V_j` with the characters and levels for the twist `ϑ`;
  `untwistedDescentPair j` is its untwisted form. The diagram of the values of the forms on `V″` is
  `μ⁺` (`colsPlus`), that on `V°` is `μ⁻` (`colsMinus`).
* `ChoiceIndex j`: the choices `i`, each a matrix `Λ` with a class `h♭` and constant rows.
* `FirstFactorIndex j` indexes the basis of `V″`, `D.SecondFactorIndex` that of `V°`, and
  `D.SecondFactorClasses` is the set of classes of `U(V°)` at the level `J (ϖ²)`.
* `goodLift ϑ j`: the theta lift `Θ_{j,ϑ}` from good forms on `W_j` to forms on `V_j`.
* `normalizedDescent`: the descent, which sends a form on `V_j` to a function on `U(W_j)` by pairing
  it with the theta kernel over the classes of `U(V_j)`.
* `weylGauge`, `weylNormSq`: the gauge at a place over `l` and the squared norm of a vector in a
  representation given by a diagram.

## Relation to the literature

Integral forms pairing with a lift to an explicit L-value (pullback, seesaw) are known in the
literature in low rank.

Related work: Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; Y.-S. Lee,
Hida family of theta lift from U(1) to definite U(2), 2024; Prasanna, Integrality of a ratio of
Petersson norms and level-lowering congruences, 2006.
-/

noncomputable section

namespace New.Rows

open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ComplexConjugate _root_.GRHReadable.New.Data _root_.GRHReadable.New.WeilData _root_.Submodule _root_.Function.Embedding _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

open _root_.LinearMap _root_.Fintype _root_.GRHReadable.New.LevelPlaces _root_.GRHReadable.New.DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

/-! ### Tuples of forms on `V°`, the splitting and the lattices -/

instance instFiniteComplexSecondFactorFormValues : Module.Finite ℂ (SecondFactorFormValues j) := .pi

/-! ### The first factors -/

/-! ### The gluing map and the slices of lifts -/

/-! ### Integrality and size of the gluing map -/

/-! ### Periods of false lifts -/

/-! ### The map `Θ°`, the seesaw identity and the false lifts -/

/-! ### Injectivity of `Θ°` -/

end New.Rows

end
end GRHReadable
end


