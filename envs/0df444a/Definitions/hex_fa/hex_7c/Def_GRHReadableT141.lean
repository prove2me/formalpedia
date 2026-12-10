-- Prove2me | Definitions.hex_fa.hex_7c.Def_GRHReadableT141
-- name    : GRHReadableT141
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:42:54.517733+00:00
-- url     : https://prove2.me/theorems/fa7cc8d1-b0be-575a-9e43-445a3ff014b6
-- title:
--   Definitions bundle GRHReadableT141 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 39 declarations of that development: 1 definition, 2 inductive types or structures and 36 theorems. The definitions and types are `GRHReadable.New.GaloisRep.levelPlaces`, `GRHReadable.New.Variety.IsFixedPair`, `GRHReadable.New.Variety.Model.IsHeckeAction`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.GaloisRep.Main.SeedRepresentation`, `Lib.PadicComparison.CrystallineFrobenius`, `Lib.PadicComparison.HodgeTate.PeriodMap`, `Lib.Shimura.CongruenceRelation.EichlerShimura`, `Lib.Shimura.Eigenspace`, `Lib.Shimura.HeckeTower.Model`, `Lib.Shimura.IntegralModel.PELDataExistence`, `Lib.Shimura.ThetaModuli.UniversalFamily`, `Lib.Shimura.TraceFormula.DefiniteTrace`, `Lib.Shimura.Transfer.Lefschetz`, `Lib.Shimura.Transfer.WeightOccurs`.
--
--   **Imports.** It imports the bundles `GRHReadableT107`, `GRHReadableT118`, `GRHReadableT119` and `GRHReadableT120` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT154`, `GRHReadableT155` and `GRHReadableT156`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_20.hex_19.Def_GRHReadableT107
import Definitions.hex_d7.hex_ec.Def_GRHReadableT118
import Definitions.hex_dc.hex_21.Def_GRHReadableT119
import Definitions.hex_24.hex_88.Def_GRHReadableT120

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.PeriodMap
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The period map for ℓ-adic cohomology on p-adic tests, and Hodge–Tate weights

This file compares the geometric cohomology `New.Variety.ellAdicCohom R Ω n` of an `R`-scheme `Y`
(`Ω` an `R`-algebra on which a group `Γ` acts by ring maps fixing the image of `R`), written
`V^n(Y)`, with the cohomology of the points of `Y` in `p`-adic tests. A vector has weight `h`
(`New.HasHodgeTateWeight`) if Galois acts on it by the `(-h)`-th power of the cyclotomic character.

## Main definitions and results

* `New.Variety.toTwistAlg`: the identity of a `p`-adic test as an `R`-algebra map to its Galois
  twist.
* `New.Variety.exists_period_map`: the period map is natural, Galois equivariant, and bijective for
  proper charted `Y`. It is the pull-back along the comparison of
  `New.Variety.exists_primitive_period_comparison`.
* `New.Variety.exists_hasHodgeTateWeight`: the value of the Hodge–Tate map on a Hodge class comes
  from a vector of weight `h`, naturally in maps to `Y`.

Notions from other files:
* `New.Variety.PadicTest`: A p-adic test c: a non-empty family of cells, whose product is the ring
  `c.ProdRing`, with a ring map from O_C, the integers of ℂ_p, to that product.
* `New.Variety.PadicTest.twist`: For g in G_p, the endofunctor of p-adic tests that keeps the ring
  and precomposes its structure map O_C → c.ProdRing with the action of g.

## Relation to the literature

Known result: The primitive comparison theorem and the period isomorphism. Here coefficients are
constant, schemes are proper and charted (`New.Variety.IsCharted`), cohomology is taken on test
rings, and the maximal ideal is put into the coefficients. The result is deduced from the duality
comparison on products of projective lines, without almost finiteness. Source: P. Scholze, p-adic
Hodge theory for rigid-analytic varieties, Forum Math. Pi 1 (2013), Thm 1.3 and 5.1; for the method,
B. Zavyalov, Poincaré duality in abstract 6-functor formalisms, arXiv 2301.03821, Thm 3.3.3 and
Appl. 1.3.4; Li–Reinecke–Zavyalov, arXiv 2410.08200, §6.4.

Known result: The Hodge–Tate map from Hodge cohomology to p-adic étale cohomology. The target here
is cohomology on test rings, which is not identified with étale cohomology. Only the natural
multiplicative map into the part of weight h is built, from the torsor of lifts modulo the square of
the kernel of Fontaine's map, and bijectivity is not proved. Source: Scholze, p-adic Hodge theory
for rigid-analytic varieties, Forum Math. Pi 1 (2013), Cor. 1.8; the construction follows Bhatt, The
Hodge–Tate decomposition via perfectoid spaces, Arizona Winter School 2017, §3.4.
-/

/-!
## The period map on p-adic tests

The period map compares the geometric `p`-adic cohomology `New.Variety.ellAdicCohom R Ω n` of an
`R`-scheme `Y`, extended to a period ring `K`, with the cohomology of the points of `Y` in `p`-adic
tests (`New.Variety.PadicTest`, `New.Variety.testPoints`) with coefficients `Ψ`. Here `θ` identifies
`Ψ c` with `K ⊗_S (S ⊗_{A_inf} W(c^♭))^`, the hat denoting `p`-adic completion, for an
`A_inf`-algebra `S`.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Function _root_.Function _root_.AlgebraicGeometry _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.TensorProduct.AlgebraTensorModule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.PadicTest _root_.ModuleCat.Algebra _root_.Module

variable {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R OC] [Algebra R Ω]
  {e : Ω →+* PadicAlgCl p} (he : ∀ r : R, e (algebraMap R Ω r) = (algebraMap R OC r : ℂ_[p]))
  {S : Type} [CommRing S] [Algebra Ainf S]
  (K : Type) [CommRing K] [Algebra S K] [Algebra ℚ_[p] K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] ℚ_[p] K] {Ψ : PadicTest ⥤ ModuleCat K}
  (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ) (n : ℕ)
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
  {j : Γ → Gp p} (hj : ∀ (g : Γ) (x : Ω), j g (e x) = e (g • x))

/-- Let `(S, K)` be a period ring pair (`New.Variety.IsPeriodRingPair`: `S` is a `p`-torsion-free,
`p`-adically complete `A_inf`-algebra in which `p` divides `ξ`, and `τ` is a unit in `K`), with `K`
flat over `S`. Let `Ψ` be a functor from `p`-adic tests `B` to `K`-modules, identified by `θ` with
`K ⊗_S (p-adic completion of S ⊗_{A_inf} W(B^♭))`. Let `e : Ω →+* ℚ̄_p` agree with `R → O_C` on `R`,
and let `j : Γ → G_p` satisfy `j g (e x) = e (g • x)`. Then there are `K`-linear maps `J Y` from
`K ⊗ V^n(Y)` to `H^n` of `ℤ[Y(B)]` (the `R`-points of `Y` in tests), with coefficients `Ψ`, that
form a `p`-adic period map (`IsPadicPeriodMap`): natural in `Y`, Galois equivariant, and bijective
for proper charted `Y`. -/
lemma exists_period_map [Algebra ℤ_[p] S] [IsScalarTower ℤ_[p] Ainf S] [IsScalarTower ℤ_[p] S K]
    [Flat S K] (hS : IsPeriodRingPair p S K) :
    ∃ J : ∀ Y : Over (Spec R), K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ →ₗ[K]
      H (freeAb.obj (testPoints.obj Y)) (moduleCoeff Ψ) n, IsPadicPeriodMap he θ hj J := by
  -- `J` is the composite of `K ⊗ V^n(Y) = K ⊗ H^n(Y_Ω, ℤ_p)`, the map `baseChangeMap` that moves
  -- `K` into the coefficients, and the pull-back along the primitive comparison `γ`.
  let E (Y : Over (Spec R)) :=
    equivOfCompatibleSMul ℚ_[p] ℤ_[p] K K (ellAdicCohom R Ω n ⟨Y⟩) ≪≫ₗ cancelBaseChange ..
  -- `γ : K ⊗ W(LC(Spec c[1/p], 𝔽_p)) → Ψ c` sends `a ⊗ w` to `θ (a ⊗ 1 ⊗ w)` (`hγ`); it is
  -- bijective on cohomology as soon as `primitiveMap` is modulo `p`, given flat base change
  -- and finiteness (`hγ_bij`).
  obtain ⟨γ, hγ, hγ_bij⟩ := exists_primitive_period_comparison K θ hS
  have := Flat.trans ℤ_[p] ℚ_[p] K
  algebraize [(algebraMap _ ℂ_[p]).comp e]
  let α (Y : Over (Spec R)) :
      freeAb (testPoints Y) ⟶ genericTest ⋙ freeAb (testIncl ⋙ geomPoints R Ω Y) :=
    freeAbMap (toGenericPoints Ω he Y ≫ whiskerLeft _ (whiskerLeft _ (algToBaseChange Ω Y)))
  let J (Y : Over (Spec R)) : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ →ₗ[K]
      H (freeAb.obj (testPoints.obj Y)) (moduleCoeff Ψ) n :=
    pullₗ γ (α Y) n ∘ₗ
      baseChangeMap K K (freeAb.obj (testIncl ⋙ (geomPoints R Ω).obj Y))
        (asModules (wittLocConst p)) n ∘ₗ (E Y).toLinearMap
  -- On `a ⊗ x` the map `J` is the pull-back of `x` along the comparison `w ↦ γ (a ⊗ w)`.
  let cmp (a : K) : Comparison ellAdicCoeff (moduleCoeff Ψ) :=
    ⟨genericTest, whiskerLeft _ (tensorWith.mk K a _) ≫ coeffMap γ⟩
  have J_tmul (Y : Over (Spec R)) (a : K)
      (x : H (freeAb (testIncl ⋙ geomPoints R Ω Y)) ellAdicCoeff n) :
      J Y ((E Y).symm (a ⊗ₜ x)) = (cmp a).pull (α Y) n x := by
    -- `baseChangeMap` sends `a ⊗ x` to the push-forward of `x` along `w ↦ a ⊗ w`; pulling back
    -- along `γ` after that push-forward is pulling back along the composite `cmp a`.
    simp only [J, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact (pull_push ⟨_, _⟩ (h := rfl) ..).trans (Abelian.Ext.comp_mk₀_id _)
  refine ⟨J, fun W Y f x ↦ ?_, fun Y g σ β hβ x ↦ ?_, fun Y _ _ ↦ ?_⟩
  · -- Naturality in `Y`, checked on pure tensors.
    obtain ⟨x, rfl⟩ := (E Y).symm.surjective x
    induction x with
    | add x y hx hy => simp [hx, hy]
    | tmul a x =>
      rw [J_tmul]
      refine (J_tmul W a (x.map _ _ n)).trans (map_pull_eq_pull_map ?_ n x).symm
      exact freeAb.hom_ext fun _ _ ↦ rfl
  · -- Equivariance, checked on pure tensors.
    obtain ⟨x, rfl⟩ := (E Y).symm.surjective x
    induction x with
    | add x y hx hy => simp [hx, hy]
    | tmul a x =>
      -- The comparisons agree by `hβ`: Witt vectors of locally constant `𝔽_p`-valued functions
      -- are fixed by Frobenius.
      have h_coeff : (cmp (σ a)).coeffHom =
          ((cmp a).trans (Comparison.of (PadicTest.twist (j g)) β)).coeffHom :=
        coeffHom_eq_coeffHom_trans_of_actsAsOnFrobeniusFixed K θ γ hγ hβ a
      refine (J_tmul Y (σ a) (x.map _ _ n)).trans ?_
      rw [J_tmul, pull_trans, ← map_pull_eq_pull_map (Category.id_comp _), H.map_id]
      -- Two steps: the two pull-backs are along the same map of points, as `e` is equivariant;
      -- and along the same comparison, by `h_coeff`.
      refine (congrArg (fun f ↦ (cmp (σ a)).pull f n x)
        (?h_maps : _ = freeAbMap (toTwistPoints he hj g Y) ≫
          (Comparison.of (PadicTest.twist (j g)) β).functor.whiskerLeft (α Y))).trans ?h_cmp
      case h_cmp =>
        exact congrArg (fun φ ↦ Comparison.pull ⟨_, φ⟩ _ n x) h_coeff
      case h_maps =>
        refine freeAb.hom_ext fun c y ↦
          congrArg FreeAbelianGroup.of (baseChangeOf.ext ?_ fun z ↦ ?_)
        · exact congrArg ULift.up (Spec.map_comp_assoc (𝟙 _) ..)
        · -- `genericStructureMap_twist` matches the structure map of the twisted test only up to
          -- instances
          erw [eq_comm, genericStructureMap_twist, smul_coe_Cp, hj]
          rfl
  · -- For `Y` proper and charted each of the three factors is bijective: `E Y` as a linear
    -- equivalence, `baseChangeMap` by flat base change, the pull-back by
    -- `finite_and_primitive_comparison`. The acyclicity hypothesis of the latter is almost descent,
    -- which applies since `p ∣ ξ` in `S`.
    obtain ⟨h_geo, -, h_prim⟩ :=
      finite_and_primitive_comparison Ω (isAcyclicOnPerfect_almostCoeff hS.pFlat_smul_eq_zero) Y
    have h_pts : HasFlatBaseChange (freeAb (testPoints Y)) :=
      (isAffinelyCovered_algPointsOf (ι := algFunctor) (fun c ↦ c.isTest.isComparableRing)
        Y).hasFlatBaseChange
    exact (hγ_bij h_geo h_pts finite_padic_cohomology (h_prim he) n).comp
      ((h_geo ..).comp (E Y).bijective)

end New.Variety

/-! ## Hodge–Tate weights of values of the Hodge–Tate map -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.CrystallineFrobenius
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Crystallinity of p-adic cohomology of charted proper schemes and Frobenius congruences

The `p`-adic cohomology `New.Variety.ellAdicCohom` of a proper scheme `Y` is crystalline when `Y` is
charted (`New.Variety.IsCharted`) over a noetherian ring `R` that maps into the valuation ring of a
`p`-adic place of `Ω`, and over `Ω`. A congruence relation Σ n_i [Frob^{a_i} u_i(x)] = 0 between
maps of proper schemes (`New.Variety.CongruenceRelation`) gives the same relation between the
operators on `New.Period.Bmax ⊗ Vⁿ(Y)`.

## Overview of this theory

Let `R` be a commutative ring and `Ω` a fixed algebraic closure of `ℚ` that is an `R`-algebra. Call
a scheme charted over a ring if it is built from charts étale over tori (`New.Variety.IsCharted`).
Let `Vⁿ(Y)` be `New.Variety.ellAdicCohom` for `ℓ = p`, that is, `ℚ_p ⊗ Hⁿ(Y_Ω, ℤ_p)`. A place above
`p` is given by a valuation ring `A` of `Ω` containing the image of `R`.

* `New.Variety.finite_and_primitive_comparison`: let `Y` be proper over `R` and charted over an
  algebraically closed field `Ω` mapping to `ℂ_p`. Let `M` be a module over the tilt `O♭` of
  `O_{ℂ_p}`, with `B ↦ B ⊗ M` acyclic along tilting at perfect `O♭`-algebras. Then the cohomology of
  `Y_Ω` commutes with flat extension of coefficients, and each `Hⁿ(Y_Ω, 𝔽_p)` is finite. If also `R`
  maps compatibly to `O_{ℂ_p}`, the cohomology of `Y_Ω` with coefficients (locally constant `O♭`)
  `⊗ M` maps bijectively to that of `S ↦ Y(S)`. Here `S` runs over the `p`-adic test rings
  (`New.Variety.PadicTest`), with coefficients `S♭ ⊗ M`.
* `New.Variety.exists_period_map`: let `R` map to `O_{ℂ_p}` compatibly with an embedding `Ω → ℚ̄_p`.
  Let `S` be a `p`-torsion-free, `p`-adically complete `A_inf`-algebra and `K` a flat `S`-algebra
  over `ℚ_p`, as in `IsPeriodRingPair`. There are `K`-linear maps from `K ⊗ Vⁿ(Y)` to `Hⁿ` of
  `T ↦ Y(T)` on test rings `T`, with coefficients built from `K` and `W(T♭)`. These maps are natural
  and Galois-compatible. They are bijective when `Y` is proper and charted over `Ω`.
* `New.Variety.ellAdicCohom.isCrystalline_and_linearFrob_rel`: let `R` be noetherian, `K` a field,
  and `Y` proper and charted over `R` and over `Ω`. Then the decomposition group of `A` over `K`
  acts crystallinely on `Vⁿ(Y)`. Let `W` be proper and charted over `Ω`, with maps `uᵢ : W ⟶ Y`.
  Suppose that `∑ mᵢ [Frob^{aᵢ}(uᵢ x)] = 0` at the field-valued points `x` of the special fibre of
  `W`. Suppose also that each `γᵢ` in the decomposition group acts on the residue field as
  `x ↦ x ^ (1/p^aᵢ)`. Then `∑ mᵢ uᵢ^* ∘ linearFrob(γᵢ, aᵢ) = 0` on `Bmax ⊗ Vⁿ(Y)`.
* `New.Variety.exists_hasHodgeTateWeight`: let `Y` be proper, smooth of relative dimension `d` and
  charted over `Ω`. Let `E` be a field between `R` and `Ω`, and let `E → k → ℚ̄_p` be compatible,
  with a section `ε` of `k → ℚ̄_p`. Fix `h`, a proper `W`, and a class `x` in degree-`q` Hodge
  cohomology of `Y` over `E`. Then there are `v` in `ℂ_p ⊗ V^(q+h)(Y)` and an `ε`-semilinear map `Θ`
  with two properties. First, `v` has Hodge–Tate weight `h` for the decomposition group over `E`.
  Second, `hodgeTateMap h (u^* x) = Θ(u^* v)` for every `u : W ⟶ Y`.

These replace the primitive, crystalline and Hodge–Tate comparison theorems (Faltings, Scholze,
Bhatt–Morrow–Scholze) as used in `Lib.Shimura.Eigenspace`. There is no integral form, no Hodge–Tate
decomposition, and no identification with étale or crystalline cohomology.

`Descent` defines the test rings and proves acyclicity for almost coefficients. `Duality` on powers
of `ℙ¹`, with `Lib.Cohomology.SmoothBaseChange`, extends the comparison from a point to `Y`.
`Primitive` deduces the first result and lifts it to periods by `Completion`; the map is in
`HodgeTate.PeriodMap`. `Crystalline` uses `ToricTower` (roots of one unit at a time) for the
crystalline statement, and `CrystallineFrobenius` treats Frobenius. `HodgeTate` builds the
Hodge–Tate map.

## Main definitions and results

* `New.Variety.exists_cancels_frobPow_locally`: if p divides a power of z and a fixed power of z
  divides the image of 𝔴, then near each maximal ideal of a test the relation holds modulo z.

Notions from other files:
* `New.Variety.Cancels`: the integers m_i add up to zero on every fibre of a family v_i, that is, Σ
  m_i [v_i] = 0 in the free abelian group on the v_i.
* `New.Variety.CongruenceRelation`: Σ m_i [F_i u_i(x)] = 0 (`New.Variety.Cancels`) for every point x
  of W in a field of characteristic p that kills 𝔴, where F_i is the a_i-th iterate of Frobenius.
* `New.Period.Bmax`: The period ring B = B^+[1/μ] (Colmez's B_max, not Fontaine's B_cris), over
  which crystalline representations are defined.
* `New.Period.linearFrob`: β_{s,m}: a chosen B-linear endomorphism of B⊗T agreeing with φ^m
  j(s) ⊗ ρ(s) on D_pcris(T), if one exists (arbitrary otherwise).

## Relation to the literature

Known result: Congruence relation for the crystalline Frobenius. In the literature, characteristic
polynomials are compared through cycle classes. Here a relation among Frobenius twists of maps,
given on points of the special fibre, is carried directly to a relation among operators on
crystalline invariants. Source: Scholl, Motives for modular forms, 1990, Invent. Math. 100, §4.2.3,
through Katz–Messing, Some consequences of the Riemann hypothesis for varieties over finite fields,
1974, Invent. Math. 23, Thm 2(2); for the ramified base, Berthelot–Ogus, F-isocrystals and de Rham
cohomology I, 1983, Invent. Math. 72.
-/

/-!
## A Frobenius relation on p-adic tests modulo an element of O_C

A congruence relation Σ n_i [Frob^{a_i} u_i(x)] = 0 between maps u_i : W → Y of proper R-schemes,
known at points x in fields that kill an ideal 𝔴 (`New.Variety.CongruenceRelation`), is carried over
to points with values in p-adic tests (`New.Variety.PadicTest`), modulo an element z of O_C.
-/

/-!
## Crystallinity and the Frobenius congruence relation

The period map of `New.Variety.exists_period_map` identifies `Bmax ⊗ Vⁿ(Y)` with cohomology on
`p`-adic tests. The classes that come from points over the period ring modulo its ideal
`New.Variety.pdIdeal` span it (`New.Variety.span_range_crysComparison_pull_eq_top`). On such classes
an operator is determined by how it moves those points. The trivial relation `[y] - [y] = 0` gives
Galois invariance.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.WittVector _root_.GRHReadable.New.Period _root_.Fact _root_.CharP _root_.GRHReadable.New.Variety.Comparison _root_.Algebra.TensorProduct _root_.CategoryTheory.ConcreteCategory _root_.GRHReadable.New.Variety.PadicTest _root_.ModuleCat.Algebra _root_.MulSemiringAction _root_.GRHReadable.Function _root_.Function _root_.ULift _root_.CategoryTheory.ULift _root_.GRHReadable.Set _root_.Set

/-- Let `R` be a noetherian ring and `K` a field. Let `Ω` be an algebraic closure of `ℚ` that is an
algebra over `R` and over `K`, compatibly with a map `R → K`. Let `A` be the valuation ring of a
`p`-adic place of `Ω` over `K` (`GaloisRep.PadicPlaceEmbedding`), with `R` mapping into `A`. Let
`Y`, `W` be proper over `R`, charted over `Ω`, and `Y` also charted over `R`. Suppose
`∑ m i [Frob ^ a i (u i x)] = 0` at the field-valued points `x` of `W` that kill the prime of `R` of
elements whose valuation in `A` is `< 1`. Let each `γ i` lie in the decomposition group of `A` in
the Galois group of `Ω` over `K` (`decompGroup`). Suppose its image in `G_p` forms an `IsWeilPair`
with `a i`. (a) The representation of this decomposition group on `Vⁿ(Y)` is crystalline. (b)
`∑ m i • (u i)^* ∘ β i = 0` on `Bmax ⊗ Vⁿ(Y)`, where `β i` is `linearFrob` of this representation
at `γ i` and `a i`. -/
lemma ellAdicCohom.isCrystalline_and_linearFrob_rel {p : ℕ} [ThePrime p] {R : CommRingCat}
    (K : Type) [Field K] [Algebra R Ω] [Algebra K Ω] [Algebra R K] [IsScalarTower R K Ω]
    {A : ClosurePlace} [I : GaloisRep.PadicPlaceEmbedding K A p]
    (hR : ∀ r : R, algebraMap R Ω r ∈ A) {W Y : Over (Spec R)} [IsNoetherianRing R]
    [hY_charted : IsCharted Y R] [IsCharted Y Ω] [IsProper Y.hom] (n : ℕ) [IsProper W.hom]
    [IsCharted W Ω] {ι : Type} [Fintype.{0} ι] (u : ι → (W ⟶ Y)) (a : ι → ℕ)
    (γ : ι → decompGroup Gal(Ω/K) A) (m : ι → ℤ)
    (h_cong : CongruenceRelation m {r : R | A.valuation (algebraMap R Ω r) < 1} p a u)
    (hW : ∀ i : ι, IsWeilPair (I.toGp (γ i)) (a i)) :
    let ρ : Representation ℚ_[p] (decompGroup Gal(Ω/K) A) ((ellAdicCohom R Ω n).obj (.op Y)) :=
      galoisAction R Ω (decompGroup Gal(Ω/K) A) Y n
    -- (a) the cohomology is crystalline
    IsCrystalline ρ ∧
    -- (b) the congruence relation holds for the operators `linearFrob` of the Weil pairs
    ∑ i : ι,
      m i • (((ellAdicCohom R Ω n).map (u i).op).hom.restrictScalars ℤ_[p]).baseChange Bmax ∘ₗ
        linearFrob ρ (γ i) (a i) = 0 := by
  -- The crystalline classes `z` on `Y` give periods `C z` that span. A Weil pair `(toGp s, a)` acts
  -- on `C z` as the pull-back along `Frob ^ a` on points (`h_action`). The case `a = 0` shows that
  -- they are fixed; the relation between the points `Frob ^ a i (u i x)` gives the congruence
  -- relation.
  intro ρ
  -- `φ` is a Frobenius element of the decomposition group; the place `A` is the one induced by `e`.
  obtain ⟨kc, -, -, -, _, ⟨φ, rfl⟩, hφ⟩ := Lift.exists_kummerChart (decompGroup Gal(Ω/K) A)
  -- `I` gives the map `toGp`, the embedding `e`, the equation `(intQpBar p).comap e = A` (which
  -- replaces `A`), the equivariance `hj` of `e`, and `h_completion` (`toGp` is an open embedding).
  obtain @⟨I, e, ⟨rfl, hj⟩, h_completion⟩ := I
  -- The embedding `e` maps `R` into the integers of `ℂ_[p]`; `k` is the residue ring of `R` at the
  -- prime `𝔭` under the maximal ideal.
  let σ : R →+* valRingCp p :=
    ((algebraMap ..).comp (e.comp (algebraMap R Ω))).codRestrict (valRingCp p) (by simpa)
  have hσ (r : R) : (e (algebraMap R Ω r) : ℂ_[p]) = σ r := rfl
  let h_algebra : Algebra R OC := σ.toAlgebra
  let 𝔭 : Ideal R := (IsLocalRing.maximalIdeal _).comap σ
  let k : Type := R ⧸ 𝔭
  have h𝔭 (r : R) : r ∈ 𝔭 ↔ ‖e (algebraMap R Ω r)‖ < 1 := by
    simp [𝔭, valRingCp.dvd_iff_norm_le, isUnit_iff_dvd_one, ← hσ]
  have hp : (p : R) ∈ 𝔭 := by simp [𝔭, out]
  -- The decomposition group fixes `R`, so a Weil pair `(toGp s, f)` forces `z ^ p ^ f = z` on `k`.
  have h_pow {s} {f : ℕ} : IsWeilPair (I.toGp s) f → ∀ z : k, z ^ p ^ f = z :=
    pow_pow_eq_of_isWeilPair hR hj h𝔭
  -- The inverse of `φ` gives a Weil pair with `0 < f`, so the domain `k` is finite: a finite
  -- field of characteristic `p`.
  have hφ' : IsWeilPair (I.toGp φ⁻¹) kc.f := by simpa
  have h_finite : Finite k := finite_of_forall_pow_eq (by simp [one_lt_pow₀, out]) (h_pow hφ')
  let h_field : Field k := (Finite.isField_of_domain k).toField
  have h_charP : CharP k p :=
    (CharP.charP_iff_prime_eq_zero out).mpr (Quotient.eq_zero_iff_mem.mpr hp)
  -- `V` is locally everything in `Y` and is built from pieces étale over tori.
  obtain ⟨V, hV⟩ := hY_charted.exists_isCharting
  -- Choose `x` with `x ^ (M + 1)` dividing the image of `𝔭` and `N` with `p ∣ x ^ N`. By `hM`
  -- the given relation then holds modulo `(p, x)` near every closed point of a test.
  obtain ⟨M, hM⟩ := exists_cancels_frobPow_locally m a u 𝔭 hp
    (by simpa [← h𝔭, comap_apply_lt_one_iff] using h_cong)
  obtain ⟨x, N, hN, hx_dvd⟩ := exists_dvd_pow_and_pow_dvd σ 𝔭 le_rfl M
  -- An `Ainf`-algebra structure on `Amax` for which `integersToPdQuotient` kills `x`, hence `σ 𝔭`.
  -- So `integersToPdQuotient` induces a map `k → Amax ⧸ pdIdeal Amax`, with exactly one lift
  -- `g : W(k) → Amax`.
  obtain ⟨hP, _, h_smul, hx_zero⟩ := exists_crysPeriodAlgebra hN
  have h_ker (r : R) (hr : r ∈ 𝔭) : integersToPdQuotient.comp σ r = 0 := by
    simpa [hx_zero] using map_dvd integersToPdQuotient (hx_dvd r hr)
  let ℓ : k →+* Amax ⧸ pdIdeal Amax := Ideal.Quotient.lift 𝔭 (integersToPdQuotient.comp σ) h_ker
  obtain ⟨g, hg, hg_unique⟩ := hP.existsUnique_witt_lift (cast_eq_zero k p) ℓ
  algebraize [g]
  -- `g` agrees with `integersToPdQuotient` on the Teichmüller lifts of the image of `R`.
  have hr (z : R) : pdQuotientMk Amax (g (teichmuller p (⟦z⟧ : k))) = integersToPdQuotient (σ z) :=
    hg _
  -- The period maps `J` to the cohomology on `p`-adic tests with coefficients `Ψ`: natural in the
  -- scheme, compatible with twists, and bijective on proper charted schemes.
  let Ψ : AbFunctor PadicTest := periodCoeff (p := p)
  choose J hJ using fun n : ℕ ↦ exists_period_map hσ Bmax (.refl _) n hj hP.toIsPeriodRingPair
  -- `Ψ` has Zariski descent, so `V` is dense and `J` followed by restriction to `V` is bijective.
  have h_zar : HasZariskiDescent _ Ψ := (hasPartitions_periodAlg (S := Amax) Bmax
    (.refl _)).hasZariskiDescent (𝟙 _) (by simp) (·.isTest.isComparableRing)
  let V' := V.whisker (algFunctor ⋙ restrictAlg R OC)
  have hV_dense : IsCohomDense Ψ V' := h_zar (hV.1.whisker _)
  let periodEquiv (n : ℕ) :
      Bmax ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ ≃ₗ[Bmax] H (freeAb.obj V'.toFunctor) Ψ n :=
    .ofBijective (H.mapₗ .. ∘ₗ J n Y) ((hV_dense.isCohomEquiv n).comp ((hJ n).bijective Y))
  -- `pullFrob a ha z` is the pull-back of a crystalline class `z` along the reduction of points
  -- followed by `Frob ^ a` (`frobPowHom`); `C z` is the period with
  -- `periodEquiv n (C z) = pullFrob 0 _ z`.
  let pullFrob (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) :=
    crysComparison.pull (freeAbMap (toCrysPoints V (frobPowHom (algebraMap R k) hr a ha))) n
  choose C hC using fun z ↦ (periodEquiv n).surjective (pullFrob 0 pow_one z)
  -- The main step (`map_J_tensorAction_eq_pull`): `(a, toGp s)` together with `ρ s` sends `C z`
  -- to the preimage of `pullFrob a ha z`.
  have h_action (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) s z :
      periodEquiv n (tensorAction Bmax ((.ofAdd a, toGp s) : FrobGal) (ρ s) (C z)) =
        pullFrob a ha z :=
    map_J_tensorAction_eq_pull hσ hj h_smul (algebraMap R k)
      (toRingHom_algebraMap_witt_eq hσ hj h_smul (algebraMap R k) Ideal.Quotient.mk_surjective ℓ
        (fun _ ↦ rfl) hg hg_unique) hr V n (hJ n) C hC a ha s z
  -- The classes `pullFrob 0 _ z` span, since `frobPowHom _ _ 0 _` is an isomorphism; so the
  -- periods `C z` span.
  have h_span : Submodule.span Bmax (.range C) = ⊤ := by
    have h_range : Submodule.span Bmax (.range (pullFrob 0 pow_one)) = ⊤ :=
      span_range_crysComparison_pull_eq_top V _
        (isoOfAppBijective _ (bijective_frobPowHom_zero_app (algebraMap R k) hr)).isIso_hom
        (isCompleteTorsionFree_wittVector k k) hV (irreducible p)
        (fun n ↦ .equiv (equivOfCompatibleSMul _ ℚ_[p] .. ≪≫ₗ periodEquiv n)) n
    -- `using!`: the groups of `pullFrob 0 _` and of `periodEquiv n` agree only after unfolding.
    simpa [← Submodule.map_eq_top_iff (e := periodEquiv n), Submodule.map_span, ← range_comp', hC]
      using! h_range
  -- The case `a = 0` of `h_action` says that every `s` fixes `C z`.
  have h_fixed {𝓕 : Filter _} z : C z ∈ fixedPeriods ρ Bmax 𝓕 :=
    .of_forall fun s ↦ (periodEquiv n).injective ((h_action 0 pow_one s z).trans (hC z).symm)
  have h_crys : IsCrystalline ρ :=
    eq_top_mono (Submodule.span_mono (range_subset_iff.mpr h_fixed)) h_span
  -- The relation on each period `C z` (`sum_linearFrob_apply_eq_zero`).
  exact ⟨h_crys, LinearMap.ext_on_range h_span fun z ↦
    sum_linearFrob_apply_eq_zero hσ hj (algebraMap R k) hr V n (hJ n) h_zar hV_dense C h_crys
      h_fixed h_action h_pow u a γ m hW x hx_zero (hM x N hN hx_dvd) z⟩

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.CongruenceRelation.EichlerShimura
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.ellAdicPull end GRHReadable.New.Variety.ellAdicPull
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The congruence relation and the trivial action of inertia on ℓ-adic cohomology

The Eichler–Shimura argument: a relation between Frobenius twists of points in characteristic p
gives a relation between pull-backs and Galois action on ℓ-adic cohomology.

* `New.Variety.ellAdicCohom.ellAdicPull_frobEnd`: the absolute Frobenius acts trivially on
  cohomology.
* `New.Variety.ellAdicCohom.congruence_relation`: the congruence relation
  `New.Variety.CongruenceRelation` on points gives ∑ mᵢ uᵢ^* g^(−eᵢ) = 0 on Vⁿ(Y), for a Frobenius
  element g.
* `New.Variety.ellAdicCohom.galoisAction_eq_one_of_inertia`: inertia acts trivially (the case q = 1
  of the relation).

The idea: extend classes from Ω to the valuation ring A, then restrict to the special fibre.
`New.Variety.ellAdicCohom` is X ↦ Vⁿ(X) = ℚ_ℓ ⊗ Hⁿ(X_Ω, ℤ_ℓ), with the action
`New.Variety.ellAdicCohom.galoisAction` of Γ; `New.Variety.ellAdicPull` is the pull-back along a map
of free abelian functors (`freeAb` sends a functor to its pointwise free abelian group);
`New.Variety.IsCharted` is the hypothesis on Y that stands in for smoothness: it gives smooth base
change, so that pull-back from A to Ω is bijective on the cohomology of Y.

Notions from other files:
* `New.IsFrob`: σ stabilises the valuation subring A and σx ≡ x^q modulo the maximal ideal for all x
  in A; for q = 1 this is membership in the inertia group.
* `New.Variety.mapOnTests`: For a map u: X → Y of set-valued functors on rings, its restriction to a
  map of functors on test rings.
* `New.Variety.ellAdicCoeff`: The coefficient `ℤ_ℓ`: a test ring `A` goes to the Witt vectors of the
  ring of locally constant functions `Spec A → 𝔽_ℓ`.

## Relation to the literature

Known result: Smooth proper reduction gives unramified ℓ-adic cohomology, and Frobenius relations
pass to it. Here the base is the valuation ring of a place. Source: Stacks project, Tags 0GKD (SGA4
XVI 2.2) and 03SN (SGA5 XV); Deligne, Formes modulaires et représentations ℓ-adiques, Sém. Bourbaki
355 (1969).
-/

namespace New.Variety.ellAdicCohom

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CommRingCat _root_.GRHReadable.New.Variety.ellAdicPull _root_.GRHReadable.New.Variety.Comparison

variable {ℓ : ℕ} [ThePrime ℓ]
  {R : CommRingCat} [Algebra R Ω]
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
  {A : ClosurePlace} (hR : ∀ r : R, algebraMap R Ω r ∈ A) (hℓ : IsUnit (ℓ : A))
  {W Y : Over (Spec R)} [IsCharted Y R] [IsProper Y.hom]
  {n p f : ℕ} [Fact p.Prime] (hp : A.valuation p < 1)
  {U : PointFunctor} (hU_char : ∀ B : CommRingCat, U B → (p : B) = 0) (j : ℕ)

include hR hℓ hp

/-- Inertia acts trivially. Let Ω be an algebraic closure of ℚ and an R-algebra, A ⊂ Ω a valuation
ring that contains the image of R (`hR`), with a prime p in its maximal ideal (`hp`) and ℓ a unit
(`hℓ`). For Y proper over R and as in `New.Variety.IsCharted`, the inertia group of A acts
trivially on Vⁿ(Y). -/
lemma galoisAction_eq_one_of_inertia {g : Γ} (hg : g ∈ inertiaGroup Γ A) :
    galoisAction R Ω Γ Y n g = 1 := by
  ext x
  -- apply `congruence_relation` to `g⁻¹`, a Frobenius for `p ^ 0`: the relation on points reads
  -- `-[y] + [y] = 0`
  have h_cong : CongruenceRelation ![-1, 1] (algebraMap R Ω ⁻¹' A.nonunits) p
      (fun i : Fin 2 ↦ i * 0) ![𝟙 Y, 𝟙 Y] := by simp [CongruenceRelation, Cancels]
  simpa [neg_add_eq_iff_eq_add] using
    congruence_relation hR hℓ hp (f := 0) (inv_mem hg) ![𝟙 Y, 𝟙 Y] Fin.val ![-1, 1] h_cong x

end New.Variety.ellAdicCohom
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.HeckeTower.Model
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Properties of a Kuga–Sato tower, Hecke operators at split places, torsion counts and levels

The structure `New.Variety.Model` collects the geometry of a tower of Kuga–Sato varieties that the
point count uses. K(𝔑) denotes the principal level `New.Variety.levelGU n 𝔑`. τ_{w,j} denotes the
Hecke element `New.Variety.heckeSum` at a safe split place w of E. The file shows that these
elements lie in the Hecke algebra of K(𝔑). It counts the `I`-torsion of the adelic module
`New.AdelicTorsion E n`: it has N(I) ^ card n elements, where N(I) is the norm of the ideal I. It
proves finiteness statements for multiplication by integers on the abelian schemes of a family
`X : New.ThetaFamily D Z τ`.

## Main definitions and results

* `New.Variety.Model`: the tower of varieties with its properties.
* `New.Variety.asAlgebraHom_heckeSum`: τ_{w,j} acts on K(𝔑)-fixed vectors as a central element times
  the j-th Hecke operator of GL_n(E_w); `New.Variety.tauHecke` is τ_{w,j} in the Hecke algebra.
* `New.Variety.Model.exists_isHeckeAction`: the commuting operators on F(Z), for the base Z of a
  model and a functor F with descent.
* `New.card_torsionBySet_adelicTorsion`: for `I ≠ 0` the `I`-torsion of `New.AdelicTorsion E n` has
  `N(I) ^ card n` elements.
* `New.Variety.exists_level_conj_mem`: a principal level deep enough for finitely many isogenies.

Notions from other files:
* `New.Variety.SplitFinPlace`: The finite places w of E with w̄ ≠ w, that is, those split over the
  maximal real subfield.
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Variety.conjAtSplit w g`: for a split place w, the adelic matrix that is g⁻ᵀ at w, the
  conjugate of g at w̄, and 1 elsewhere.
* `New.Variety.heckeSum n k w j`: the Hecke element τ_{w,j}, the sum of
  `New.Variety.invHeckeIsogeny w U` over the subspaces U of dimension j.
* `New.Variety.IsSafe`: Safe places w of E: the place u of ℚ(√−d₀) below w satisfies
  `New.GaloisRep.IsSplitPrimeToDisc`, and 𝔑 lies neither in w nor in any place above ū.

## Relation to the literature

Known result: Hecke algebra of a pair acting by correspondences on the base of a tower. Here only a
semigroup acts, and only far enough up the tower, and the algebra is a subalgebra of the group ring.
The cohomology theory may be any functor to modules for which the base is the invariants of each
cover. Source: Shimura, Introduction to the arithmetic theory of automorphic functions, 1971, ch. 3
and 7–8.

See also `Lib.Shimura.IntegralModel.TowerExistence`, `Lib.Shimura.Uniformisation.AppellHumbert` and
`Lib.Shimura.AbelianScheme.IsogenyFlatness`.
-/

noncomputable section

/-!
## The tower of varieties and its required properties

Conventions: `New.Variety.levelGU n 𝔑` is the principal level K(𝔑) in the similitude group
`New.Variety.GU`; `New.Variety.GUPlus` is the monoid of similitudes with integral inverse;
`New.Variety.ModuliPoint E n ν` is the type of analytic points a = (frame, reflection, ν marked
vectors), with isomorphisms `New.Variety.ModuliPoint.IsLevelIso` and the action a·(g, α)
`New.Variety.ModuliPoint.act`.
-/

/-!
## Hecke elements τ_{w,j} at safe split places and their operators

* `New.Variety.conj_conjAtSplit`, `New.Variety.conjAtSplit_dualComponent` (with its two parts
  `New.Variety.conjAtSplit_dualComponent_mem_levelGU` and
  `New.Variety.commute_inv_conjAtSplit_dualComponent_mul`): the embedding `New.Variety.conjAtSplit`
  of GL_n(E_w) into the similitudes `New.Variety.GU` and its retraction `New.Variety.dualComponent`.
-/

section LocalHecke

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Module _root_.Matrix.Module _root_.WithZero _root_.Valued

namespace New.Variety

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype n] [DecidableEq n]
  {𝔑 : 𝓞 E} {d₀ : ℕ} [HasQuadSubfield d₀ E]
  {k W : Type} [CommRing k] [AddCommGroup W] [Module k W]
  {π : Representation k (GL n (𝔸f E)) W} {w : SplitFinPlace E} (g : GL n (LocField w.1))
  (s s' : SafePlace 𝔑 × ℕ) {x : W}

/-! ### The level, place by place -/

/-! ### The Hecke elements -/

/-- The element τ_{w,j} of the Hecke algebra keeps the vectors fixed by K(𝔑). -/
lemma asAlgebraHom_tauHecke_mem_levelSpace (h : x ∈ levelSpace π (levelGU n 𝔑)) :
    π.asAlgebraHom (tauHecke s).val x ∈ levelSpace π (levelGU n 𝔑) :=
  (heckeSum_mem_heckeAlgebra s).right h

/-- Let π be a representation of GL_n(𝔸f E) on the k-module W, and let s = (w, j) and s' be pairs of
a split place of E that is safe for the level 𝔑 (`SafePlace 𝔑`) and a natural number. The Hecke
elements τ_{w,j} = `tauHecke s` and `tauHecke s'` of level K(𝔑) over k then act through π by
commuting operators on any vector `x` fixed by K(𝔑) = `levelGU n 𝔑`, the similitudes in GL_n(Ô_E)
congruent to 1 modulo 𝔑. -/
lemma asAlgebraHom_tauHecke_comm (h : x ∈ levelSpace π (levelGU n 𝔑)) :
    π.asAlgebraHom (tauHecke s).val (π.asAlgebraHom (tauHecke s').val x) =
      π.asAlgebraHom (tauHecke s').val (π.asAlgebraHom (tauHecke s).val x) := by
  -- By `asAlgebraHom_heckeSum`, τ_{w,j} is a central element `z w j` times a Hecke operator
  -- `H w j`.
  let z (w : SafePlace 𝔑) (j : ℕ) : GL n (𝔸f E) := centralScalar (uniformizerNorm w.val ^ j)⁻¹
  let H (w : SafePlace 𝔑) (j : ℕ) (y : W) : W := heckeGL (π.comp (conjAtSplit w.val)) j y
  have h_central (w : SafePlace 𝔑) (j : ℕ) (g : GL n (𝔸f E)) (y : W) :
      π (z w j) (π g y) = π g (π (z w j) y) :=
    LinearMap.congr_fun ((commute_scalar_GL _ g).symm.map π).eq y
  -- The inner central element moves out of the outer Hecke operator.
  have h_prod (w : SafePlace 𝔑) (i : ℕ) (w' : SafePlace 𝔑) (j : ℕ) :
      π.asAlgebraHom (tauHecke (w, i)).val (π.asAlgebraHom (tauHecke (w', j)).val x) =
        π (z w i) (π (z w' j) (H w i (H w' j x))) :=
    calc
      _ = π (z w i) (H w i (π.asAlgebraHom (tauHecke (w', j)).val x)) :=
        asAlgebraHom_heckeSum (w, i) (asAlgebraHom_tauHecke_mem_levelSpace (w', j) h)
      _ = π (z w i) (H w i (π (z w' j) (H w' j x))) :=
        congrArg (fun y ↦ π (z w i) (H w i y)) (asAlgebraHom_heckeSum (w', j) h)
      _ = π (z w i) (π (z w' j) (H w i (H w' j x))) :=
        congrArg (π (z w i)) (map_heckeFun (π := π.comp (conjAtSplit w.val)) (π (z w' j))
          (by simp) fun g ↦ h_central w' j (conjAtSplit w.val g) (H w' j x)).symm
  -- Through the inverse transpose, `π` is a representation of the unitary group in which `x` is
  -- spherical at every safe place; there the Hecke operators commute.
  let ρ : Representation k (Gf E n) W := π.comp (invTransposeGL.toMonoidHom.comp (U 1).subtype)
  have h_sph (w : SafePlace 𝔑) : x ∈ sphericalAt ρ (w.val : FinPlace E) :=
    (mem_sphericalAt_iff w.val.property).mpr (SafePlace.mem_levelSpace_conjAtSplit (w, 0) h)
  obtain ⟨⟨w, i⟩, w', j⟩ := s, s'
  have h_comm : H w i (H w' j x) = H w' j (H w i x) :=
    heckeSplit_comm w.val.property w'.val.property i j (h_sph w) (h_sph w')
  rw [h_prod, h_prod, h_comm, h_central]

end

open _root_.LinearMap _root_.Submodule

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E} {d₀ : ℕ}
  [HasQuadSubfield d₀ E] {k : Type} [CommRing k] {ν : ℕ} {R : Subalgebra (𝓞 E) E}
  (T : Model n d₀ 𝔑 ν R)
  (F : (Over (AlgebraicGeometry.Spec (CommRingCat.of R)))ᵒᵖ ⥤ ModuleCat.{2} k)

/-- The operators t(w, j) on F(Z), indexed by a safe place w and a natural number j, are the action
of the Hecke elements τ_{w,j}, read on the level `I w`. -/
structure Model.IsHeckeAction (I : SafePlace 𝔑 → Finset (nonZeroDivisors (𝓞 E) × GUPlus E n))
    (t : SafePlace 𝔑 × ℕ → Module.End k (F.obj (Opposite.op T.base))) : Prop where
  /-- The operators commute. -/
  commute (s s' : SafePlace 𝔑 × ℕ) : Commute (t s) (t s')
  /-- Pulled back to the level `I w`, t(w, j) is the sum of the legs over τ_{w,j}. -/
  legPullback_comp (w : SafePlace 𝔑) (j : ℕ) :
    T.legPullback F (I w) ⟦1⟧ ∘ₗ t (w, j) = cosetSum (T.legPullback F (I w)) (heckeSum n k w j)
  /-- On deep levels, a word L in the Hecke elements acts as the same word in the operators: for a
  ring k', b ∈ k'[G] supported on `GUPlus E n` and Ψ additive, the sum of Ψ of the legs over
  b · L(τ) is the sum over b of Ψ of the legs composed with L(t). -/
  eventually_cosetSum_mul_prod (k' : Type) [CommRing k'] (L : List (SafePlace 𝔑 × ℕ))
      {b : MonoidAlgebra k' (GL n (𝔸f E))} (hb : b ∈ spanOn k' (GUPlus E n)) :
    ∀ᶠ i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n) in Filter.atTop,
      ∀ {N : Type 2} [AddCommGroup N] [Module k' N]
      (Ψ : (F.obj (Opposite.op T.base) →ₗ[k] F.obj (Opposite.op (T.cover i))) →+ N),
      cosetSum (fun q : GL n (𝔸f E) ⧸ levelGU n 𝔑 ↦ Ψ (T.legPullback F i q))
        (b * (L.map tauHecke).prod.val) =
        cosetSum (fun q : GL n (𝔸f E) ⧸ levelGU n 𝔑 ↦ Ψ (T.legPullback F i q ∘ₗ (L.map t).prod)) b

variable {T : Model n d₀ 𝔑 ν R}
  {F : (Over (AlgebraicGeometry.Spec (CommRingCat.of R)))ᵒᵖ ⥤ ModuleCat.{2} k}

/-- Suppose the level `I w` has legs for all `invHeckeIsogeny w U`, and each t(w, j), pulled back to
the level `I w`, is the sum of the legs over τ_{w,j} (`cosetSum`: the legs at the cosets of the
terms of τ_{w,j}, weighted by their coefficients). Then on deep levels a word in the Hecke elements
acts as the same word in the operators t. -/
lemma Model.eventually_cosetSum_mul_prod_of_legPullback_comp
    {I : SafePlace 𝔑 → Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)}
    (hI : ∀ (w : SafePlace 𝔑) (U : Submodule (ResField (w.val : FinPlace E))
      (n → ResField (w.val : FinPlace E))), invHeckeIsogeny w.val U ∈ T.legIndices (I w))
    {t : SafePlace 𝔑 × ℕ → Module.End k (F.obj (Opposite.op T.base))}
    (ht : ∀ (w : SafePlace 𝔑) (j : ℕ),
      T.legPullback F (I w) ⟦1⟧ ∘ₗ t (w, j) = cosetSum (T.legPullback F (I w)) (heckeSum n k w j))
    (k' : Type) [CommRing k'] (L : List (SafePlace 𝔑 × ℕ))
    {b : MonoidAlgebra k' (GL n (𝔸f E))} (hb : b ∈ spanOn k' (GUPlus E n)) :
    ∀ᶠ i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n) in Filter.atTop,
      ∀ {N : Type 2} [AddCommGroup N] [Module k' N]
      (Ψ : (F.obj (Opposite.op T.base) →ₗ[k] F.obj (Opposite.op (T.cover i))) →+ N),
      cosetSum (fun q : GL n (𝔸f E) ⧸ levelGU n 𝔑 ↦ Ψ (T.legPullback F i q))
        (b * (L.map tauHecke).prod.val) =
        cosetSum (fun q ↦ Ψ (T.legPullback F i q ∘ₗ (L.map t).prod)) b := by
  -- Induction on the word `L`; for its first letter, induction on `b` in the span. For a single
  -- element `g`, a deep level has a map `f` that translates the legs by `g`
  -- (`eventually_translate`), and pulling `ht` back along `f` removes the letter.
  induction L generalizing b with
  | nil => simp [End.one_eq_id]
  | cons s L ih =>
    obtain ⟨w, j⟩ := s
    induction hb using span_induction with
    | zero => simp [cosetSum, cosetFn]
    | add b b' _ _ hb hb' =>
      filter_upwards [hb, hb'] with i h_b h_b' N _ _ Ψ
      -- both sides are additive in `b`: add the two cases
      simpa [add_mul, cosetSum, cosetFn] using congrArg₂ (· + ·) (h_b Ψ) (h_b' Ψ)
    | smul c b _ hb =>
      filter_upwards [hb] with i h_b N _ _ Ψ
      -- both sides are linear in `b`: scale the case of `b` by `c`
      simpa [cosetSum, cosetFn] using congrArg (c • ·) (h_b Ψ)
    | mem b hb =>
      have h_supp : b * (tauHecke (w, j)).val ∈ spanOn k' (GUPlus E n) :=
        spanOn.mul (subset_span hb) (heckeSum_mem_heckeAlgebra (w, j)).left
          fun g₁ hg₁ g₂ hg₂ ↦ mul_mem hg₁ hg₂
      obtain ⟨g, hg, rfl⟩ := hb
      filter_upwards [ih h_supp, T.eventually_translate (I w) hg] with i h_ih ⟨hg_s, f, hf⟩ N _ _ Ψ
      -- On a deep level, `f` translates the legs by `g`; pull `ht w j` back along `f`.
      have h_leg :
          ∑ U ∈ {U : Submodule (ResField (w.val : FinPlace E)) (n → ResField (w.val : FinPlace E)) |
              finrank (ResField (w.val : FinPlace E)) U = j},
            T.legPullback F i ↑(g * invHeckeIsogeny w.val U) ∘ₗ (L.map t).prod =
              T.legPullback F i g ∘ₗ (t (w, j) * (L.map t).prod) := by
        -- apply `F.map f.op` to `ht w j` at `(L.map t).prod y`
        ext y
        have h_apply := LinearMap.congr_fun (ht w j) ((L.map t).prod y)
        simpa [← F.map_comp_apply, ← op_comp, legPullback, hf, hI, T.one_mem, cosetSum, cosetFn,
          heckeSum] using congrArg (F.map f.op) h_apply.symm
      -- Remove the word `L` by `h_ih`; what is left is the sum over `g * tauHecke (w, j)`.
      calc
        _ = cosetSum (fun q ↦ Ψ (T.legPullback F i q)) (MonoidAlgebra.of k' (GL n (𝔸f E)) g *
              (tauHecke (w, j)).val * (L.map tauHecke).prod.val) := by simp [cosetSum, cosetFn]
        _ = cosetSum (fun q ↦ Ψ (T.legPullback F i q ∘ₗ (L.map t).prod))
              (MonoidAlgebra.of k' (GL n (𝔸f E)) g * (tauHecke (w, j)).val) := h_ih Ψ
        _ = cosetSum (fun q ↦ Ψ (T.legPullback F i q ∘ₗ (((w, j) :: L).map t).prod))
              (MonoidAlgebra.of k' (GL n (𝔸f E)) g) := by
          simpa [tauHecke, cosetSum, cosetFn, heckeSum] using congrArg Ψ h_leg

/-! ### The operators on the base of a model -/

/-- Let `T` be a model of the Kuga–Sato tower over `R`, with base Z = `T.base`, schemes
W_i = `T.cover i` over levels `i`, legs W_i → Z and finite deck groups Δ_i = `T.deckGroup i`, and
let F be a contravariant functor to k-modules. Suppose each pull-back along the leg of 1 is
injective with image containing the Δ_i-invariants, and that for every safe place w and subspace U
of the residue-field space, `invHeckeIsogeny w U` lies in `T.legIndices (I w)`, the set of matrices
g whose legs p_g at level `I w` the fields of `T` speak about. Then the Hecke elements act on F(Z)
by commuting operators, in the sense of `New.Variety.Model.IsHeckeAction`.

Known result: Hecke algebra of a pair and its action by correspondences on the base of a tower. -/
lemma Model.exists_isHeckeAction
    (h_inj : ∀ i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n),
      Function.Injective (T.legPullback F i ⟦1⟧))
    (h_descent : ∀ (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n))
      (y : F.obj (Opposite.op (T.cover i))),
      (∀ δ : T.deckGroup i, F.map (T.deck i δ).asHom.op y = y) → y ∈ (T.legPullback F i ⟦1⟧).range)
    {I : SafePlace 𝔑 → Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)}
    (hI : ∀ (w : SafePlace 𝔑) (U : Submodule (ResField (w.val : FinPlace E))
      (n → ResField (w.val : FinPlace E))), invHeckeIsogeny w.val U ∈ T.legIndices (I w)) :
    ∃ t : SafePlace 𝔑 × ℕ → Module.End k (F.obj (Opposite.op T.base)), T.IsHeckeAction F I t := by
  -- The sum of the legs over τ_{w,j} is invariant under the deck group, since the function of
  -- τ_{w,j} on the cosets is left invariant under the level. So it factors through the injective
  -- pull-back along the leg of 1, and this defines t(w, j).
  have exists_t (w : SafePlace 𝔑) (j : ℕ) : ∃ t : Module.End k (F.obj (Opposite.op T.base)),
      T.legPullback F (I w) ⟦1⟧ ∘ₗ t = cosetSum (T.legPullback F (I w)) (heckeSum n k w j) := by
    refine ⟨_, codRestrictOfInjective_comp _ _ (h_inj _) fun x ↦ h_descent _ _ fun δ ↦ ?_⟩
    -- `δ` moves the leg at `q` to the leg at `κ * q`, for some `κ` in the level.
    obtain ⟨κ, hδ⟩ := T.deck_comp_leg (I w) δ
    -- The image `a` of τ_{w,j} in the permutation module on the cosets is fixed by `κ`.
    let ρ := Representation.ofMulAction k (GL n (𝔸f E)) (GL n (𝔸f E) ⧸ levelGU n 𝔑)
    let a : MonoidAlgebra k (GL n (𝔸f E) ⧸ levelGU n 𝔑) :=
      ρ.asAlgebraHom (heckeSum n k w j) (MonoidAlgebra.single ⟦1⟧ 1)
    have h_fixed : ρ κ a = a :=
      (asAlgebraHom_tauHecke_mem_levelSpace (w, j) single_one_mem_levelSpace κ).trans (one_smul k a)
    -- sum the legs against the coefficients of `ρ κ a = a`
    simpa [ρ, a, ← F.map_comp_apply, ← op_comp, legPullback, hδ, hI, cosetSum, cosetFn, heckeSum]
      using congrArg (fun b ↦ Finsupp.linearCombination k (T.legPullback F (I w)) b.coeff x) h_fixed
  choose t₀ ht using exists_t
  let t (s : SafePlace 𝔑 × ℕ) : Module.End k (F.obj (Opposite.op T.base)) := t₀ s.1 s.2
  have h_word := eventually_cosetSum_mul_prod_of_legPullback_comp (t := t) hI ht
  refine ⟨t, fun s s' ↦ ?_, ht, h_word⟩
  -- Commutation: on a deep level, a word of two letters at `b = 1` computes a product `t a * t b`,
  -- and the two products of `tauHecke` act alike on the trivial coset.
  have h_deep (a b : SafePlace 𝔑 × ℕ) : ∀ᶠ i in Filter.atTop, T.legPullback F i ⟦1⟧ ∘ₗ (t a * t b) =
      cosetSum (T.legPullback F i) (tauHecke a * tauHecke b : heckeAlgebra n k 𝔑).val := by
    filter_upwards [h_word k [a, b] (b := 1) (subset_span ⟨1, (GUPlus E n).one_mem, rfl⟩)]
      with i hi
    simpa [cosetSum, cosetFn] using (hi (AddMonoidHom.id _)).symm
  obtain ⟨i, h_left, h_right⟩ := ((h_deep s s').and (h_deep s' s)).exists
  refine (cancel_left (h_inj i)).mp ?_
  rw [h_left, h_right]
  -- `↓`: the fixed coset vector must be recognised before `cosetSum` unfolds around it
  simp [asAlgebraHom_tauHecke_comm s, ↓single_one_mem_levelSpace, cosetSum, cosetFn]

end New.Variety

end LocalHecke

/-!
## Adelic torsion and multiplication by integers

Degrees and torsion on the abelian schemes of a family `X : New.ThetaFamily D Z τ`.

`New.ThetaObject X T` is a point `T ⟶ Z` of the base `Z` of the family. For such a point `y`,
`y.groupScheme` is the abelian scheme over `T` pulled back along it, and `𝟙_ _ ⟶ y.groupScheme` is
the group of its sections. `New.AdelicTorsion E n` is the module `(𝔸f E / Ô E)ⁿ`, an adelic model of
`(E / 𝓞 E)ⁿ`.
-/

/-! ## Levels for finitely many isogenies, torsion classes and finite index -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Transfer.Lefschetz
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Variety.ModuliPoint end GRHReadable.New.Variety.ModuliPoint
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# h-null Hecke elements and the Lefschetz formula as a sum over marked pairs

Translates the geometric vanishing of local terms on a tower of Kuga–Sato varieties into a vanishing
of a sum over marked pairs, which involves only the Hecke function.

* `New.Variety.IsNullHecke`: h-nullity of a Hecke element, a condition on regular elements.
* `New.Variety.OccursInWeight`: a system of eigenvalues θ occurs in weight h.
* `New.Variety.Model.isNullHecke_of_isNullFamily`: h-null on deep levels of the tower implies
  h-null.

Idea: coincidences of two maps to the base are grouped by their marked pair; each fibre has (number
of lattice solutions) · (order of the deck group) points, and the number of solutions cancels the
denominator of the local term.

Notions from other files:
* `New.Variety.GUPlus`: the monoid of similitudes `g` whose inverse has integral entries, that is,
  which enlarge the standard lattice.
* `New.Variety.heckeAlgebra`: the Hecke algebra, the subalgebra of elements ∑ a_g [g] of k[G]
  supported on `GUPlus E n` whose function ∑ a_g 1_{g·levelGU n 𝔑} is left `levelGU n 𝔑`-invariant.
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Variety.Model`: the tower of Kuga–Sato varieties over `R`, given by a list of properties.
* `New.Variety.IsNeat`: the level 𝔑 is neat: 𝔑 ≠ 0 and, whenever `x` is a signed frame with `ℓ` for
  some form (`New.Variety.IsSignedFrame`), every y in GL_n(E) with x⁻¹yx in `levelGU n 𝔑` that fixes
  ℓ under `New.Variety.ratConj` equals 1.

## Relation to the literature

Known; see `Lib.Shimura.Transfer.WeightOccurs` for sources.
-/

namespace New.Variety

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Polynomial _root_.Polynomial _root_.LinearMap _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New.Variety.ModuliPoint _root_.QuotientAddGroup

variable {E : Type} [Field E] [CMBase E] {d₀ : ℕ}
  {n : Type} [Fintype n] [DecidableEq n] [HasQuadSubfield d₀ E]
  {𝔑 : 𝓞 E} {ν : ℕ} {R : Subalgebra (𝓞 E) E} (X : Model n d₀ 𝔑 ν R)

/-- Let the reflections of `p` and `p'` be those of the marked elements `t` and `t'`. The triples of
`(p.frame, t)` and `(p'.frame, t')` have the same class if and only if some `w` conjugates `t'` to
`t` and is an isomorphism from `p'` to `p`, once the vectors of `p` are replaced by the `w P'_j`. -/
lemma triple_class_eq_iff {p p' : ModuliPoint E n ν} {t t' : GL n E × n}
    (ht : p.reflection = eigenReflection True t.fst t.snd)
    (ht' : p'.reflection = eigenReflection True t'.fst t'.snd) :
    tripleClass 𝔑 p.frame t = tripleClass 𝔑 p'.frame t' ↔
      ∃ w : GL n E,
        (w * t'.fst * w⁻¹, t'.snd) = t ∧
        p'.IsLevelIso (levelGU n 𝔑) w {p with markedPoint j := realVecAction w (p'.markedPoint
          j)} := by
  refine Quotient.eq.trans (exists_congr fun w ↦ Prod.ext_iff.trans ?_)
  change (⟦toFinGL w * p'.frame⟧ : _ ⧸ levelGU _ 𝔑) = ⟦p.frame⟧ ∧ (w * t'.fst * w⁻¹, t'.snd) = t ↔ _
  refine and_comm.trans (and_congr_right fun e ↦ (eq_comm.trans QuotientGroup.eq).trans ?_)
  -- The condition on the reflections follows from `e`; the one on the vectors is trivial.
  simp [ht', ht, ← e, mul_assoc, isLevelIso_iff, ratConj_eigenReflection]

/-- If the Hecke function of `b` is non-zero at `invAutInFrame z x` and `β` is an integer of `E`,
then the lattice of `x` lies in `solutionLattice x z β`, `det (1 - 2 β z) ≠ 0`, and the number of
solutions modulo the lattice is the product of the `σ (det (1 - 2 β z))` over the complex
embeddings `σ`. -/
lemma frameLattice_le_solutionLattice_and_card {b : heckeAlgebra n ℂ 𝔑} {x : GL n (𝔸f E)}
    {z : GL n E} (hz : heckeCosetFn b (invAutInFrame z x) ≠ 0) (β : 𝓞 E) :
    frameLattice x ≤ solutionLattice x z β ∧
    (1 - ((2 * β : 𝓞 E) : E) • (z : Matrix n n E)).det ≠ 0 ∧
    Nat.card (SolutionQuotient x z β) =
      ∏ σ : E →+* ℂ, σ (1 - ((2 * β : 𝓞 E) : E) • (z : Matrix n n E)).det := by
  -- `invAutInFrame z x = x⁻¹ z⁻¹ x` lies in `GUPlus E n`, so its inverse `x⁻¹ z x` is integral.
  have h_int (k l : n) :
      (x⁻¹.val * (z : Matrix n n E).map (algebraMap E (𝔸f E)) * x.val :) k l ∈ Ô E := by
    simpa [mul_assoc] using (heckeAlgebra.mem_GUPlus_of_ne_zero hz).2 k l
  exact relIndex_comap_one_sub_two_smul h_int β rfl

/-- The pair `t = (z, μ)` is fixed at the point `p` for the Hecke element `b` and the multipliers
`2 α`: the Hecke function of `b` is non-zero at `invAutInFrame z p.frame`, the reflection of `p` is
the reflection of `z` marked by `μ`, and every vector `p.markedPoint j` lies in
`solutionLattice p.frame z (α j)`. -/
structure IsFixedPair (b : heckeAlgebra n ℂ 𝔑) (α : Fin ν → 𝓞 E) (p : ModuliPoint E n ν)
    (t : GL n E × n) : Prop where
  /-- The Hecke function of `b` is non-zero at `invAutInFrame t.fst p.frame`. -/
  heckeCosetFn_ne_zero : heckeCosetFn b (invAutInFrame t.fst p.frame) ≠ 0
  /-- The reflection of `p` is the reflection of `t.fst` marked by `t.snd`. -/
  reflection_eq : p.reflection = markedReflection t.fst t.snd
  /-- Every vector of `p` is a solution of `P ≡ 2 α_j t.fst P` modulo the lattice. -/
  mem_solutionLattice (j : Fin ν) : p.markedPoint j ∈ solutionLattice p.frame t.fst (α j)

/-- An isomorphism `z` from `p` to `p'` carries a fixed pair `t` of `p` to the fixed pair
`(z t.fst z⁻¹, t.snd)` of `p'`. -/
lemma IsFixedPair.conj {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {p p' : ModuliPoint E n ν} {z : GL n E} {t : GL n E × n}
    (hz : p.IsLevelIso (levelGU n 𝔑) z p') (ht : IsFixedPair b α p t) :
    IsFixedPair b α p' (z * t.fst * z⁻¹, t.snd) := by
  have h_ne : heckeCosetFn b (invAutInFrame (z * t.fst * z⁻¹) p'.frame) ≠ 0 := by
    rw [← heckeAlgebra.heckeCosetFn_conj hz.mem_level]
    simpa [mul_assoc] using ht.heckeCosetFn_ne_zero
  have h_refl : p'.reflection = markedReflection (z * t.fst * z⁻¹) t.snd := by
    simp [← hz.reflection_eq, ht.reflection_eq, ratConj_eigenReflection]
  refine ⟨h_ne, h_refl, fun j ↦ ?_⟩
  -- `z` maps solutions for `p` to solutions for `p'`, and `z P_j ≡ P'_j` modulo the lattice.
  -- The level group lies in `congruenceGL`, whose elements have integral matrices.
  obtain ⟨-, h_intGL, -⟩ := hz.mem_level
  have h_image : realVecAction z (p.markedPoint j) ∈ solutionLattice p'.frame (z * t.fst * z⁻¹)
    (α j) := by
    simpa [solutionLattice, mul_sub, sub_mul, mul_assoc, Matrix.map_sub, map_smul'] using
      realVecAction_mem_frameLattice h_intGL.isIntMatrix (ht.mem_solutionLattice j)
  have h_le : frameLattice p'.frame ≤ solutionLattice p'.frame (z * t.fst * z⁻¹) (α j) :=
    (frameLattice_le_solutionLattice_and_card h_ne (α j)).left
  simpa using sub_mem h_image (h_le (hz.sub_mem_lattice j))

/-- At a neat level and for a regular `b`, let `invAutInFrame z p.frame` (that is,
`p.frame⁻¹ z⁻¹ p.frame`) lie in the coset `γ`, at which the Hecke function of `b` is non-zero, and
let `z` fix the reflection of `p` and make the vectors of `p` solutions. Then exactly one pair `t`
is fixed at `p` with `invAutInFrame t.fst p.frame` in `γ`: `t.fst` is `z` by neatness, and the mark
`t.snd` is unique by regularity. -/
lemma existsUnique_isFixedPair (h_neat : IsNeat n 𝔑) {b : heckeAlgebra n ℂ 𝔑}
    (h_reg : IsRegularHecke b) (α : Fin ν → 𝓞 E) {p : ModuliPoint E n ν}
    {γ : GL n (𝔸f E) ⧸ levelGU n 𝔑} (hγ : heckeCosetFn b γ ≠ 0) {z : GL n E}
    (hzγ : (invAutInFrame z p.frame : GL n (𝔸f E) ⧸ levelGU n 𝔑) = γ)
    (hzℓ : ratConj z p.reflection = p.reflection)
    (hzP : ∀ j : Fin ν, p.markedPoint j ∈ solutionLattice p.frame z (α j)) :
    ∃! t : GL n E × n,
      IsFixedPair b α p t ∧ (invAutInFrame t.fst p.frame : GL n (𝔸f E) ⧸ levelGU n 𝔑) = γ := by
  have h_ne : heckeCosetFn b (invAutInFrame z p.frame) ≠ 0 := by rwa [hzγ]
  -- By regularity, the reflection of `p` is the reflection of `z` marked by exactly one `μ`.
  obtain ⟨μ, hμ⟩ : ∃ μ : n, ∀ j : n, p.reflection = markedReflection z j ↔ μ = j := by
    obtain ⟨μ, -, hμ⟩ := (isReflection_markedReflection_and_exists_eq_iff (h_reg h_ne)).right _
      p.isReflection hzℓ
    exact ⟨μ, hμ⟩
  refine ⟨(z, μ), ⟨⟨h_ne, (hμ μ).mpr rfl, hzP⟩, hzγ⟩, ?_⟩
  rintro ⟨z', μ'⟩ ⟨ht, htγ⟩
  -- `z * z'⁻¹` fixes the frame modulo the level and the reflection, so it is `1` by neatness.
  have h_mem_level : p.frame⁻¹ * toFinGL (z * z'⁻¹) * p.frame ∈ levelGU n 𝔑 := by
    simpa [← htγ, QuotientGroup.eq, mul_assoc] using hzγ
  have h_fix : ratConj (z * z'⁻¹) p.reflection = p.reflection := by
    simpa [ht.reflection_eq, ratConj_eigenReflection, mul_assoc] using hzℓ
  obtain rfl : z = z' :=
    mul_inv_eq_one.mp (h_neat.eq_one_of_mem_levelGU p.isSignedFrame h_mem_level h_fix)
  exact Prod.ext rfl ((hμ μ').mp ht.reflection_eq).symm

/-- At a fixed pair `t` of `p`, the value at `1` of the local term at `2 α` is the number of
solutions modulo the lattice: the Lagrange factor of `localTerm` is `1` at `1`, and the other
factors multiply to `∏ j, ∏ σ, σ (det (1 - 2 α_j t.fst))`. -/
lemma eval_one_localTerm {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t) :
    (localTerm (2 * α) (t.fst : Matrix n n E).charpoly t.snd).eval 1 =
      Nat.card (∀ j : Fin ν, SolutionQuotient p.frame t.fst (α j)) := by
  simp [frameLattice_le_solutionLattice_and_card ht.heckeCosetFn_ne_zero, lieRoots, apply_ite,
    RingHom.map_det, localTerm,
    (numberedRoots _ _).injective, eval_prod, eval_multiset_prod, Nat.card_pi, Matrix.map_sub,
    map_smul', det_one_sub_smul_eq_prod_roots, charpoly_map]

/-- For `γ` with representative in `GUPlus E n`, the point `p · (γ, 2 α)` is isomorphic to `p` by
`z` exactly when `invAutInFrame z p.frame` lies in the coset `γ`, `z` fixes the reflection of `p`,
and the vectors of `p` are solutions of `P ≡ 2 α_j z P` modulo the lattice. -/
lemma isLevelIso_act_iff {γ : GL n (𝔸f E) ⧸ levelGU n 𝔑} (hγ : γ.out ∈ GUPlus E n)
    (α : Fin ν → 𝓞 E) {p : ModuliPoint E n ν} (z : GL n E) :
    (act p ⟨γ.out, hγ⟩ (2 * α)).IsLevelIso (levelGU n 𝔑) z p ↔
      (invAutInFrame z p.frame : GL n (𝔸f E) ⧸ levelGU n 𝔑) = γ ∧
      ratConj z p.reflection = p.reflection ∧
      ∀ j : Fin ν, p.markedPoint j ∈ solutionLattice p.frame z (α j) := by
  simp [solutionLattice, act, sub_mem_comm_iff,
    Quotient.mk_eq_iff_out.trans QuotientGroup.leftRel_apply, isLevelIso_iff, mul_assoc,
    Matrix.map_sub, map_smul', sub_mulVec, smul_mulVec]

/-- At a fixed pair `t` of `p`, the local term at `2 α` does not vanish at `1`. -/
lemma eval_one_localTerm_ne_zero {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t) :
    (localTerm (2 * α) (t.fst : Matrix n n E).charpoly t.snd).eval 1 ≠ 0 := by
  have h_det (j : Fin ν) : (1 - ((2 * α j : 𝓞 E) : E) • (t.fst : Matrix n n E)).det ≠ 0 :=
    (frameLattice_le_solutionLattice_and_card ht.heckeCosetFn_ne_zero (α j)).right.left
  simpa [eval_one_localTerm ht, frameLattice_le_solutionLattice_and_card ht.heckeCosetFn_ne_zero,
    Nat.card_pi, prod_ne_zero_iff] using h_det

/-- At a fixed pair `t` of `p`, the frame of `p` is signed for the reflection of `t.fst` marked by
`t.snd`. -/
lemma IsFixedPair.isSignedFrame {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t) :
    IsSignedFrame p.frame (markedReflection t.fst t.snd) := by
  simpa only [← ht.reflection_eq] using p.isSignedFrame

open scoped _root_.Classical in
/-- A class `c` of marked triples whose term for `b` is non-zero is the class of a fixed pair: the
pair of `c` at the point with the frame of `c`, the reflection of the pair, and the vectors `0`. -/
lemma exists_isFixedPair_of_countTerm_ne_zero {b : heckeAlgebra n ℂ 𝔑}
    (h_reg : IsRegularHecke b) (α : Fin ν → 𝓞 E) {ω : E[X] → n → ℂ}
    {c : MulAction.orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n)}
    (hc : countTerm True b ω c ≠ 0) :
    ∃ p : ModuliPoint E n ν, IsFixedPair b α p c.out.snd ∧
      tripleClass 𝔑 p.frame c.out.snd = c := by
  obtain ⟨h_sig, h_term⟩ := ite_ne_right_iff.mp hc
  have h_ne := left_ne_zero_of_mul h_term
  let p : ModuliPoint E n ν := ⟨_, _, 0, h_sig,
    (isReflection_markedReflection_and_exists_eq_iff (h_reg h_ne)).left _⟩
  refine ⟨p, ⟨h_ne, rfl, fun j ↦ zero_mem _⟩, ?_⟩
  -- `simp` unfolds `p` and the coset of `c.out.fst.out`; what is left is `⟦c.out⟧ = c`.
  simp [p, tripleClass]
  exact c.out_eq

/-- Moving a point of level `i` by a deck transformation does not change its image under
`X.leg i ⟦1⟧`. -/
lemma Model.comp_leg_eq_of_comp_deck_eq {i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)}
    {p : ModuliPoint E n ν} {y : specOver R ℂ ⟶ X.cover i} {δ : X.deckGroup i}
    (e : X.point i p ≫ (X.deck i δ).asHom = y) :
    X.point i p ≫ X.leg i ⟦1⟧ = y ≫ X.leg i ⟦1⟧ := by
  rw [← e, Category.assoc, (X.covering i).comp_eq]

/-- Let `t` be a fixed pair of `p` and `t'` one of `p'`, with the same class of triples. Then the
point of `p'` on level `i` is the point of `p` with its vectors replaced by solutions `u`, moved
by a deck transformation `δ`. -/
lemma Model.point_mem_range_of_class_eq (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n))
    {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E} {p p' : ModuliPoint E n ν} {t t' : GL n E × n}
    (ht : IsFixedPair b α p t) (ht' : IsFixedPair b α p' t')
    (h_cl : tripleClass 𝔑 p'.frame t' = tripleClass 𝔑 p.frame t) :
    X.point i p' ∈ Set.range fun u : (∀ j : Fin ν, SolutionQuotient p.frame t.fst (α j)) ×
      X.deckGroup i ↦
      X.point i {p with markedPoint j := (u.fst j).out} ≫ (X.deck i u.snd).asHom := by
  -- `w` moves the vectors of `p'` to solutions, and `X.deckGroup i` is transitive on the fibres.
  obtain ⟨w, e, hw⟩ := (triple_class_eq_iff ht.reflection_eq ht'.reflection_eq).mp h_cl.symm
  have h_sol (j : Fin ν) : realVecAction w (p'.markedPoint j) ∈ solutionLattice p.frame t.fst
    (α j) := by
    rw [← e]
    exact (ht'.conj hw).mem_solutionLattice j
  let u (j : Fin ν) : SolutionQuotient p.frame t.fst (α j) := ⟦⟨_, h_sol j⟩⟧
  have h_rel : p'.IsLevelIso (levelGU n 𝔑) w {p with markedPoint j := (u j).out} :=
    ⟨hw.mem_level, hw.reflection_eq, fun j ↦ (eq_iff_sub_mem.mp (u j).out_eq.symm :)⟩
  have h_base : X.point i {p with markedPoint j := (u j).out} ≫ X.leg i ⟦1⟧ = X.point i p' ≫ X.leg i
    ⟦1⟧ :=
    ((X.point_eq_iff i _ _).mpr ⟨w, h_rel⟩).symm
  obtain ⟨δ, hδ, -⟩ := (X.covering i).torsor ℂ _ _ (congrArg (·.left) h_base)
  exact ⟨(u, δ), Over.OverMorphism.ext hδ⟩

/-- Let `t` be a fixed pair of `p`. If the point of `p'` on level `i` is the point of `p` with its
vectors replaced by solutions, moved by a deck transformation, then some fixed pair `t'` of `p'`
has the class of triples of `t`. -/
lemma Model.exists_isFixedPair_of_point_eq
    (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n))
    {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E} {p p' : ModuliPoint E n ν} {t : GL n E × n}
    (ht : IsFixedPair b α p t) (u : (∀ j : Fin ν, SolutionQuotient p.frame t.fst (α j)) ×
      X.deckGroup i)
    (hu : X.point i {p with markedPoint j := (u.fst j).out} ≫ (X.deck i u.snd).asHom = X.point i
      p') :
    ∃ t' : GL n E × n, IsFixedPair b α p' t' ∧ tripleClass 𝔑 p'.frame t' = tripleClass 𝔑 p.frame
      t := by
  -- An isomorphism `w` from the moved point to `p'` carries `t` to a fixed pair of `p'`.
  obtain ⟨w, hw⟩ := (X.point_eq_iff i _ _).mp (X.comp_leg_eq_of_comp_deck_eq hu)
  have h_fixed_u : IsFixedPair b α {p with markedPoint j := (u.fst j).out} t :=
    ⟨ht.heckeCosetFn_ne_zero, ht.reflection_eq, fun j ↦ (u.fst j).out.prop⟩
  exact ⟨_, h_fixed_u.conj hw, (triple_class_eq_iff (h_fixed_u.conj hw).reflection_eq
    ht.reflection_eq).mpr ⟨w, rfl, hw.mem_level, hw.reflection_eq, by simp⟩⟩

/-- At a neat level, two fixed pairs of the same point with the same class of triples are equal:
the isomorphism between them given by the class is `1`. -/
lemma eq_of_isFixedPair_of_class_eq (h_neat : IsNeat n 𝔑) {b : heckeAlgebra n ℂ 𝔑}
    {α : Fin ν → 𝓞 E} {p : ModuliPoint E n ν} {t t' : GL n E × n} (ht : IsFixedPair b α p t)
    (ht' : IsFixedPair b α p t') (h_cl : tripleClass 𝔑 p.frame t = tripleClass 𝔑 p.frame t') :
    t' = t := by
  obtain ⟨w, e, hw⟩ := (triple_class_eq_iff ht.reflection_eq ht'.reflection_eq).mp h_cl
  obtain rfl : w = 1 := h_neat.eq_one_of_mem_levelGU p.isSignedFrame hw.mem_level hw.reflection_eq
  simpa using e

/-- At a fixed pair `t` of `p`, `t.fst` fixes the reflection of `p`. -/
lemma IsFixedPair.ratConj_reflection_eq {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t) :
    ratConj t.fst p.reflection = p.reflection := by
  simp [ht.reflection_eq, ratConj_eigenReflection]

/-- Let `t` be a fixed pair of `p` with `invAutInFrame t.fst p.frame` in the coset `γ`, whose
representative `γ.out` lies in `GUPlus E n` and in `X.legIndices i`. Then at the point of `p` on
level `i`, the local term at `2 α` is a tangent polynomial at `y = X.point i p` for `X.leg i ⟦1⟧`
and `X.leg i γ.out ≫ X.mulMap (2 α)` (`X.tangent`). -/
lemma Model.isTangentPoly_localTerm (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n))
    {b : heckeAlgebra n ℂ 𝔑} (h_reg : IsRegularHecke b) (α : Fin ν → 𝓞 E)
    {γ : GL n (𝔸f E) ⧸ levelGU n 𝔑} (hγ : γ.out ∈ GUPlus E n) (hγ_level : γ.out ∈ X.legIndices i)
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t)
    (ht_coset : (invAutInFrame t.fst p.frame : GL n (𝔸f E) ⧸ levelGU n 𝔑) = γ)
    {y : specOver R ℂ ⟶ X.cover i} (hy : X.point i p = y) :
    IsTangentPoly X.dimension ((algPoints ℂ (CommRingCat.of R)).map (X.leg i ⟦1⟧))
      ((algPoints ℂ (CommRingCat.of R)).map (X.leg i γ.out ≫ X.mulMap (2 * α)))
      ⟨y⟩ (localTerm (2 * α) (t.fst : Matrix n n E).charpoly t.snd) := by
  subst hy
  have h_iso : (act p ⟨γ.out, hγ⟩ (2 * α)).IsLevelIso (levelGU n 𝔑) t.fst p :=
    (isLevelIso_act_iff hγ α t.fst).mpr
      ⟨ht_coset, ht.ratConj_reflection_eq, ht.mem_solutionLattice⟩
  exact X.tangent i ⟨γ.out, hγ⟩ (2 * α) p t.fst t.snd hγ_level (h_reg ht.heckeCosetFn_ne_zero)
    ht.reflection_eq h_iso

/-- The fibres of the classes of coincidences. Let `q` lift the points of level `i`, `S` be a set
of pairs `⟨c, y⟩` (coset, point) as in `mem_S_iff`, and `r s` the fixed pair of `s` (`hr`,
`r_unique`). For a fixed pair `t` of `p`, the pairs in `S` with the class of `t` correspond, by
their points, to the points of `p` with solutions as vectors, moved by a deck transformation. -/
lemma Model.bijOn_points_setOf_class_eq (h_neat : IsNeat n 𝔑)
    (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {q : (specOver R ℂ ⟶ X.cover i) → ModuliPoint E n ν}
    (hq : ∀ y : specOver R ℂ ⟶ X.cover i, X.point i (q y) = y)
    {S : Set ((_ : (heckeCosetFn b).support) × PointsIn (X.cover i) (CommAlgCat.of ℂ ℂ))}
    (mem_S_iff : ∀ (c : (heckeCosetFn b).support) (y : specOver R ℂ ⟶ X.cover i),
      ⟨c, ⟨y⟩⟩ ∈ S ↔ ∃ z : GL n E,
        invAutInFrame z (q y).frame = (c : GL n (𝔸f E) ⧸ levelGU n 𝔑) ∧
        ratConj z (q y).reflection = (q y).reflection ∧
        ∀ j : Fin ν, (q y).markedPoint j ∈ solutionLattice (q y).frame z (α j))
    {r : ((_ : (heckeCosetFn b).support) × PointsIn (X.cover i) (CommAlgCat.of ℂ ℂ)) → GL n E × n}
    (hr : ∀ s ∈ S, IsFixedPair b α (q s.snd.down) (r s) ∧
      invAutInFrame (r s).fst (q s.snd.down).frame = (s.fst : GL n (𝔸f E) ⧸ levelGU n 𝔑))
    (r_unique : ∀ s ∈ S, ∀ t : GL n E × n, IsFixedPair b α (q s.snd.down) t ∧
      invAutInFrame t.fst (q s.snd.down).frame = (s.fst : GL n (𝔸f E) ⧸ levelGU n 𝔑) → t = r s)
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t) :
    {s ∈ S | tripleClass 𝔑 (q s.snd.down).frame (r s) = tripleClass 𝔑 p.frame t}.BijOn
      (fun s ↦ s.snd.down)
      (Set.range fun u : (∀ j : Fin ν, SolutionQuotient p.frame t.fst (α j)) × X.deckGroup i ↦
        X.point i {p with markedPoint j := (u.fst j).out} ≫ (X.deck i u.snd).asHom) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Into the range (`Model.point_mem_range_of_class_eq`).
    rintro s ⟨hs, h_cl⟩
    have h_mem := X.point_mem_range_of_class_eq i ht (hr s hs).left h_cl
    rwa [hq s.snd.down] at h_mem
  · -- Injective: by neatness the point determines the pair, and the pair determines the coset.
    rintro ⟨c, ⟨y⟩⟩ ⟨hs, h_cl⟩ ⟨c', ⟨y'⟩⟩ ⟨hs', h_cl'⟩ h_points
    obtain rfl : y = y' := h_points
    have h_pair : r ⟨c, ⟨y⟩⟩ = r ⟨c', ⟨y⟩⟩ :=
      eq_of_isFixedPair_of_class_eq h_neat (hr _ hs').left (hr _ hs).left (h_cl'.trans h_cl.symm)
    have h_coset := (hr _ hs).right
    rw [h_pair] at h_coset
    rw [show c = c' from Subtype.ext (h_coset.symm.trans (hr _ hs').right)]
  · -- Onto: an isomorphism `w` with `q y` carries `t` to a pair for `q y`, which gives the coset.
    rintro y ⟨u, hu⟩
    obtain ⟨t', h_fixed, h_cl'⟩ := X.exists_isFixedPair_of_point_eq i ht u (hu.trans (hq y).symm)
    let c : (heckeCosetFn b).support :=
      ⟨_, Finsupp.mem_support_iff.mpr h_fixed.heckeCosetFn_ne_zero⟩
    have h_mem : ⟨c, ⟨y⟩⟩ ∈ S :=
      (mem_S_iff c y).mpr ⟨_, rfl, h_fixed.ratConj_reflection_eq, h_fixed.mem_solutionLattice⟩
    refine ⟨⟨c, ⟨y⟩⟩, ⟨h_mem, ?_⟩, rfl⟩
    rwa [← r_unique _ h_mem _ ⟨h_fixed, rfl⟩]

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Eigenspace
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.instHasProjEmbeddingHomSchemeObjOverMap _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.IsEigenQuotient end GRHReadable.New.Variety.IsEigenQuotient
namespace GRHReadable.New.Variety.ellAdicCohom end GRHReadable.New.Variety.ellAdicCohom
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Eigenquotients for Hecke eigensystems and the Galois representations they cut out

Let `ρ i` be finitely many finite-dimensional `ℚ_ℓ`-representations of `Γ`, with operators `T i s`
and scalars `θ s` in `ℚ̄_ℓ`. The eigenquotient is the largest quotient of `ℚ̄_ℓ ⊗ ⨁ V i` on which
each `T i s` acts by `θ s`. It is given in a basis by `r : Γ → GL_N(ℚ̄_ℓ)` and maps `F i`. If the
`ρ i` are crystalline, then it is crystalline, and a relation between `T` and Frobenius gives a
polynomial that kills Frobenius on it. Suppose moreover that the `T i s` commute with each other and
with `Γ`, and that `γ : ℚ̄_ℓ → ℂ_ℓ` agrees with `a ∈ Gal(ℚ̄_ℓ/ℚ_ℓ)`. If `u` is not a Hodge–Tate jump
of `r` at `γ`, then some polynomial in `T` that is `1` at the conjugate eigenvalues `a ∘ θ` kills
the vectors of weight `u`. These results are applied to the `ℓ`-adic cohomology of a
`New.Variety.Model` to obtain a Galois representation from a system `θ` of Hecke eigenvalues.

## Overview of this theory

Let `E` be a CM field strictly containing `K₀ = ℚ(√-d)`, with `d ≡ 3` mod 4. Let `v₀` be the base
infinite place of a CM type `Φ` of `E`, and let `𝔑` be a nonzero neat level in `𝓞_E`. A finite place
`w` of `E` over a place `u` of `K₀` is *safe* if `u` is split and prime to `d`, and `𝔑` is prime to
`w` and `ū`. The unitary similitude group, of rank `n ≥ 1`, has signature `(1, n - 1)` at `v₀` and
is definite at the other infinite places.

* `New.Variety.exists_model`: an integral model `Z` of Kuga–Sato type for this group, with level
  covers and the congruence relation at safe places. It lives over a localisation `R ⊆ E` of `𝓞_E`
  whose maximal ideals lie over primes good for the PEL data. The inputs are PEL data
  (`New.Variety.exists_pel`) and a family of abelian schemes over such `R`
  (`New.Variety.ThetaNull.nonempty_universalFamily`), for which no universal property is proved. If
  `E` contains a primitive root of unity of order `7! = 5040`, the PEL data exist for a suitable CM
  type and for every nonzero `𝔑` divisible by an integer `N ≠ 0`, which can be taken prime to any
  given finite set of places.
* `New.Variety.exists_isCoefficientSystem`: let `n` be odd, `κ` a weight, and `Φ` a CM type in which
  `Φ v₀` differs on `K₀` from every other `Φ v`. Take a Hecke eigenform of neat level on the
  definite side, with coefficients in an extension of the weight `κ` to `GL_n(E)` that the theorem
  supplies. At one split place it is of cuspidal type. At another split place it is spherical, and
  there the level is pro-`p` Iwahori, `p` being the residue characteristic of that place. Then its
  Hecke eigenvalues `θ` at safe places occur, in the sense of `New.Variety.OccursInWeight`, in
  weight `z + μ` for each jump `z` of `κ` at `Φ v₀`. The jumps are integers given by `New.jumps`.
  Here `μ ∈ ℕ` does not depend on the form or the level.
* `New.Variety.Model.exists_galois_rep`: let `ℓ` be a prime, `ιℓ : ℂ ≃ ℚ̄_ℓ`, and `θ` a system of
  Hecke eigenvalues at safe places. Let `R` be a localisation of `𝓞_E` at elements prime to the safe
  places. Take a model `Z` over `R` and weights `h ≥ 0` in which `θ` occurs. Then there is a
  continuous `ρ : Gal(Ē/E) → GL_m(ℚ̄_ℓ)` of undetermined dimension `m`; the proof cuts it out of the
  cohomology of `Z`. At safe places `ρ` is unramified or crystalline, and the Hecke polynomial of
  `ιℓ ∘ θ` kills geometric Frobenius. If the place over `ℓ` induced by `ιℓ` and the given embedding
  of `E` into `ℂ` is safe, the jumps (Hodge–Tate weights) of `ρ` at that embedding include the given
  weights. Other embeddings and multiplicities are not controlled.

This theory proves the cases that are used of PEL integral models (Kottwitz) and of the geometric
step in the Galois representations of cuspidal forms on `GL_n` (Shin). A direct comparison of two
finite counts replaces the description of automorphic forms on unitary groups via `GL_n` (Labesse).
No moduli functor is represented, nothing is transferred to `GL_n`, and no dimension is computed
here.

1. `ComplexTheta`, `AbelianScheme`, `ThetaGroup`, `Uniformisation`: theta functions and the complex
   uniformisation.
2. `GoodReduction`, `ThetaNormality`, `ArcExtension`: good reduction along a valuation ring of `ℂ`.
3. `ThetaModuli`, `Deformation`: the closure of the theta-null points of the PEL abelian varieties
   carries a family of abelian schemes and is smooth.
4. `HeckeTower` (the list of properties of a model), `CongruenceRelation`, `IntegralModel`: level
   covers, the congruence relation and the model.
5. `TraceFormula`, `Transfer`: the comparison with the definite unitary group. Last, `Eigenspace`:
   the Galois representation.

## Main definitions and results

* `New.Variety.IsEigenQuotient`, `New.Variety.exists_isEigenQuotient`: the definition; existence and
  continuity.
* `New.Variety.IsEigenQuotient.isCrystalline`: `r` is crystalline if the `ρ i` are.
* `New.Variety.IsEigenQuotient.isKilledBy`: a relation between `T` and Frobenius gives a polynomial
  that kills Frobenius on `r`.
* `New.Variety.IsEigenQuotient.exists_sum_baseChange_eq_zero_of_jump_eq_zero`: let the `ρ i` be
  crystalline and the `T i s` commute with each other and with `Γ`. If `u` is not a Hodge–Tate jump
  of `r` at an embedding `γ` given by `a ∈ Gal(ℚ̄_ℓ/ℚ_ℓ)`, some polynomial in `T` that is `1` at
  `a ∘ θ` kills the vectors of weight `u`.

Notions from other files:
* `New.Period.IsCrystalline`: T is crystalline: the elements of B⊗T fixed by all of Γ span B⊗T over
  B.
* `New.HasHodgeTateWeight`: The element y of C_p⊗T (over Z_p) has Hodge–Tate weight u:
  (j(g)⊗ρ(g))y = χ(j(g))^(−u)·y for all g in Γ, with χ the cyclotomic character.
* `New.Period.jump`: The multiplicity of the Hodge–Tate jump u at γ: the dimension over Q̄_p (zero
  if infinite) of the space `New.Period.hodgeTateMaps` of forms of weight u: γ-semilinear f :
  T → C_p with f(gx) = χ(g)^(−u)·g f(x) for g near 1.
* `New.Period.IsKilledBy`: The polynomial P over R kills (s, m): T is potentially crystalline and
  P(β_{s,m}) = 0 on B⊗T, the coefficients acting through T.
* `New.Period.linearFrob`: β_{s,m}: a chosen B-linear endomorphism of B⊗T agreeing with φ^m
  j(s) ⊗ ρ(s) on D_pcris(T), if one exists (arbitrary otherwise).

## Relation to the literature

Known result: Galois representation cut out of cohomology by a Hecke eigensystem, and the
Eichler-Shimura relation. Here the representation is a quotient of total cohomology rather than an
isotypic part. No dimension or semisimplicity is stated, only good reduction, annihilation by the
Hecke polynomial and the occurrence of given Hodge-Tate weights. Source: Deligne, Formes modulaires
et représentations l-adiques, Sém. Bourbaki 355 (1969), Thm 4.9; Harris and Taylor, The geometry and
cohomology of some simple Shimura varieties (2001), ch. VII; Wedhorn, Congruence relations on some
Shimura varieties, J. reine angew. Math. 524 (2000).
-/

/-!
## The largest quotient on which Hecke operators act by an eigensystem

In `New.Variety.IsEigenQuotient.isCrystalline`, `New.Variety.IsEigenQuotient.isKilledBy` and
`New.Variety.IsEigenQuotient.exists_sum_baseChange_eq_zero_of_jump_eq_zero`, the instance
`[OverGp Γ ℓ]` gives a map `toGp : Γ → Gal(ℚ̄_ℓ/ℚ_ℓ)` with open image. B denotes the period ring
`New.Period.Bmax`. In the notions glossed in the head, `T` is the module (`V i` or `ℚ̄_ℓ ^ N`), `j`
is `toGp`, and `(s, m)` is `(g, f)`.
-/

/-!
## The Galois representation attached to a Hecke eigensystem of a model

The result `New.Variety.Model.exists_galois_rep` builds a Galois representation from a system `θ` of
Hecke eigenvalues. In the proof, this representation is the largest quotient
(`New.Variety.IsEigenQuotient`) of the `ℓ`-adic cohomology of the base of a `New.Variety.Model` on
which the Hecke operators act by `θ`. The Hecke polynomial comes from the congruence relation of the
model. The jumps come from the Lefschetz formula and the Hodge–Tate map.
-/

section GaloisRep

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety _root_.GRHReadable.Finset _root_.Finset _root_.Module _root_.Matrix.Module _root_.IsLocalization _root_.Submodule _root_.GRHReadable.New.Variety.ellAdicCohom _root_.LinearMap _root_.Module.Flat _root_.Filter _root_.GRHReadable.New.Variety.IsEigenQuotient _root_.ModuleCat.Algebra _root_.Int _root_.Finset.Int

open scoped _root_.NumberField

/-- Eichler–Shimura at `ℓ`. Let `T` act on `V^n(Z) = H^n(X.base)` as follows: over `Bmax`, `T(w, j)`
followed by pull-back along `X.leg (l w) ⟦1⟧` equals the sum of pull-backs along the legs at
`invHeckeIsogeny w c`, over subspaces `c` of dimension `j` (`hT_pull_cris`). Pull-backs along
`X.leg i ⟦1⟧` are injective (`h_inj`). Let `(r, F)` be the largest quotient on which `T` acts by
`ιℓ ∘ θ` for the decomposition group of `A` over the safe place `w`, with `R` integral at `A` and
crystalline cohomology. Then for `s` a geometric Frobenius at `A` and `(s, k)` a Weil pair, the
Hecke polynomial of `ιℓ ∘ θ` at `w` kills `decompRep r A` at `(s, k)`. -/
lemma New.Variety.Model.isKilledBy_heckePoly_of_isEigenQuotient {E : Type} [Field E] [CMBase E]
    {a d₀ : ℕ} [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {ν : ℕ} {R : Subalgebra (𝓞 E) E}
    (X : Model (Fin a) d₀ 𝔑 ν R) {ℓ : ℕ} [NeZero a] [ThePrime ℓ] [Algebra E Ω]
    (M : Submonoid (𝓞 E)) [IsLocalization M R] [PadicIso ℓ] (θ : SafePlace 𝔑 → ℕ → ℂ)
    {w : SafePlace 𝔑} {A : ClosurePlace} (hA : IsPlaceOver A w.val.val)
    (hR : ∀ x : CommRingCat.of R, algebraMap (CommRingCat.of R) Ω x ∈ A)
    {l : SafePlace 𝔑 → Finset (nonZeroDivisors (𝓞 E) × GUPlus E (Fin a))}
    (hl : ∀ (w : SafePlace 𝔑) (U : Submodule (ResField w.val.val) (Fin a → ResField w.val.val)),
      invHeckeIsogeny w.val U ∈ X.legIndices (l w))
    (h_inj : ∀ (n : ℕ) (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E (Fin a))),
      Function.Injective ((ellAdicCohom (.of R) Ω n).map (X.leg i ⟦1⟧).op))
    {T : ∀ n : Set.Iic (X.dimension + X.dimension),
      SafePlace 𝔑 × ℕ → End ℚ_[ℓ] ((ellAdicCohom (.of R) Ω n).obj (.op X.base))}
    (hT_pull_cris : ∀ (n : Set.Iic (X.dimension + X.dimension)) (w : SafePlace 𝔑) (j : ℕ)
      (x : TensorProduct ℤ_[ℓ] Bmax ((ellAdicCohom (.of R) Ω n).obj (.op X.base))),
      (((ellAdicCohom (.of R) Ω n).map (X.leg (l w) ⟦1⟧).op).hom.restrictScalars ℤ_[ℓ]).baseChange
          Bmax (((T n (w, j)).restrictScalars ℤ_[ℓ]).baseChange Bmax x) =
        ∑ c ∈ Finset.univ.filter
            fun c : Submodule (ResField w.val.val) (Fin a → ResField w.val.val) ↦
              finrank (ResField w.val.val) c = j,
          (((ellAdicCohom (.of R) Ω n).map
            (X.leg (l w) ⟦invHeckeIsogeny w.val c⟧).op).hom.restrictScalars
              ℤ_[ℓ]).baseChange Bmax x)
    {N : ℕ} {r : Gal(Ω/E) →* GL (Fin N) (PadicAlgCl ℓ)}
    {F : ∀ n : Set.Iic (X.dimension + X.dimension),
      (ellAdicCohom (.of R) Ω n).obj (.op X.base) →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ}
    (h_cut : Variety.IsEigenQuotient
      (fun n : Set.Iic (X.dimension + X.dimension) ↦
        galoisAction (.of R) Ω (decompGroup Gal(Ω/E) A) X.base n) T
      (ιℓ ∘ ↿θ) (r.comp (decompGroup Gal(Ω/E) A).subtype) F)
    (h_crys : ∀ [PadicPlaceEmbedding E A ℓ] (n : ℕ),
      IsCrystalline (galoisAction (.of R) Ω (decompGroup Gal(Ω/E) A) X.base n))
    {s : Gal(Ω/E)} (hs : IsFrob A w.val.val.q s⁻¹) [place : PadicPlaceEmbedding E A ℓ]
    {hs' : s ∈ decompGroup Gal(Ω/E) A} {k : ℕ} (h_weil : IsWeilPair (place.toGp ⟨s, hs'⟩) k) :
    IsKilledBy (decompRep r A) ⟨s, hs'⟩ k (heckePoly w.val.val.q a fun j : ℕ ↦ ιℓ (θ w j)) := by
  have Z_smooth := X.smooth
  have Z_proper := X.proper
  have W_projective := X.projective
  have W_reduced := X.isReduced
  have W_smooth i := (X.covering i).smoothOfRelativeDimension_baseChange X.dimension
  have R_noetherian : IsNoetherianRing R := isNoetherianRing M R inferInstance
  have Z_charted_int : IsCharted X.base R := ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  have Z_charted : IsCharted X.base Ω := ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  have W_charted i : IsCharted (X.cover i) Ω :=
    ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  -- the residue characteristic `t` with `N w = t ^ f`, and the congruence relation above `A`
  obtain ⟨t, f, -, ht_mem, ht_prime, hq⟩ := w.val.val.asIdeal.exists_prime_and_absNorm_eq_pow
  have t_prime : Fact t.Prime := ⟨ht_prime⟩
  have ht_val : A.valuation t < 1 := hA.valuation_natCast_lt_one_iff.mpr ht_mem
  have h_cong := X.congruence _ w.prop _ (algebraMap R Ω ⁻¹' A.nonunits) (fun c ↦ (hA c).mpr) (hl w)
  rw [heckePoly]
  norm_cast at h_cong ⊢
  -- the same as away from `ℓ`, with the crystalline Frobenius
  have hk : w.val.val.q = ℓ ^ k := by
    refine h_weil.eq_pow_of_isFrob ?_
    rw [← map_inv]
    exact place.isFrob_iff.mpr hs
  refine h_cut.isKilledBy (w, ·) (h_crys ·) h_weil fun n y ↦ ?_
  have h_rel :=
    (isCrystalline_and_linearFrob_rel E hR n _ _ _ _ (h_cong hk) fun _ ↦ h_weil.pow _).2
  apply lTensor_preserves_injective_linearMap
    (((ellAdicCohom (.of R) Ω n).map (X.leg (l w) ⟦1⟧).op).hom.restrictScalars ℤ_[ℓ])
    (h_inj n (l w))
  simpa [← baseChange_eq_ltensor, hT_pull_cris, sum_filter, sum_comm, (finrank_le _).trans_eq,
    ↓LinearMap.sum_apply, smul_sum] using! LinearMap.congr_fun h_rel y

end GaloisRep
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.IntegralModel.PELDataExistence
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
namespace GRHReadable.New.Variety.ThetaNull end GRHReadable.New.Variety.ThetaNull
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Existence of PEL data at levels good at all safe places, with the form ξ and a Lagrangian

PEL data (`New.PEL`) are the arithmetic input of the moduli problem; this file constructs them.

* `New.Variety.exists_lagrangian`: an isotropic set lies in a self-annihilating subgroup.
* `New.Variety.IsSafeGoodPEL`: PEL data of given rank, level and `β`, good at all safe places.
* `New.Variety.exists_pel`: PEL data of any nonzero rank at every nonzero level divisible by some
  `N` that lies in none of the places of a given finite set `B`, good at all safe places.

Conventions: `CMBase E` is a CM type `Φ` together with a base place `v₀`; `Φ v` is the embedding the
CM type picks at `v`, `ψf` the standard character of the finite adeles, `xiForm ξ x y = ξ yᴴ x`,
`Ô E` the integral finite adeles, and `torsionClass` the quotient map onto
`AdelicTorsion E (Fin n)`, whose kernel is the vectors with entries in `Ô E`.

Notions from other files:
* `New.HasPrimitiveRoot5040`: `E` contains a primitive root of unity of order `7! = 5040`.
* `New.Variety.IsSafe 𝔑 w` (for `ℚ(√−d)` in `E`): the place u of ℚ(√−d) below w contains some
  (1 + √−d)/2 − b, b ∈ ℤ, that is coprime to its conjugate, and 𝔑 lies neither in w nor in any place
  above ū.

## Relation to the literature

Known; see `Lib.Shimura.IntegralModel.TowerExistence` for sources.
-/

namespace New.Variety

open _root_.NumberField _root_.NumberField.InfinitePlace _root_.FractionalIdeal _root_.Algebra _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.New.Variety.ThetaNull _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.GRHReadable.New.QuadField _root_.Quotient _root_.Ideal.Quotient

/-- PEL data with `β = (1 + √-d) / 2` are good at a place `w` that is safe for their level
(`New.Variety.IsSafe`) and contains neither `D.paddedNorm` nor the order of `D.dualTorsion`. -/
lemma pel_good_of_safe {d : ℕ} {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] [HasPrimitiveRoot5040 E] (D : PEL E)
    (hβ : D.β = algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d)) {w : FinPlace E}
      (hw : IsSafe D.level w)
    (hr_notMem : ↑D.paddedNorm ∉ w.asIdeal) (hT_notMem : ↑(Nat.card D.dualTorsion) ∉ w.asIdeal) :
    D.IsGoodAt w.asIdeal := by
  -- Let `u` be the split place of `QuadField d` below `w`, of prime norm `p = u.q`, containing
  -- `betaK d - b`; a second place `v` of `E` lies over `u`.
  obtain ⟨h_split, hw𝔑, h_conj𝔑⟩ := hw
  let u : FinPlace (QuadField d) := w.below (QuadField d)
  obtain ⟨v, hv_below, hv_ne, -⟩ := h_split.exists_place_above_ne w w
  obtain ⟨hp, h_over⟩ :
      u.q.Prime ∧ ∀ u' : FinPlace (QuadField d), u' = u ∨ u' = star u ↔ ↑u.q ∈ u'.asIdeal :=
    h_split.isSplit_and_prime_q.2
  obtain ⟨b, hb, h_coprime⟩ :
      ∃ b : ℤ, betaK d - b ∈ u.asIdeal ∧ IsCoprime (betaK d - b) (star (betaK d - b)) := h_split
  have h_star : star D.β = 1 - algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d) := by
    simpa [hβ] using D.star_beta
  have hp_mem : ↑u.q ∈ u.asIdeal := (h_over u).mp (.inl rfl)
  have hp_mem_w : (u.q : 𝓞 E) ∈ w.asIdeal := by simpa [u] using hp_mem
  refine ⟨⟨hr_notMem, hT_notMem⟩, u.q, b, hp, hp_mem_w, ?hβ_sub_mem, ?h_coprime_star, ?_, v,
    mt v.ext hv_ne, ?h_mem_v⟩
  case hβ_sub_mem => simpa [hβ, u, mapRingHom_algebraMap_eq] using hb
  case h_coprime_star => simpa [h_star, ← hβ] using h_coprime.map (algebraMap _ (𝓞 E))
  case h_mem_v => simpa [u, ← hv_below, hβ, mapRingHom_algebraMap_eq] using And.intro hp_mem hb
  -- No prime `P` contains both the level and `w * (p, star β - b)`.
  refine (coprime_of_no_prime_ge fun P h𝔑P h_prod hP ↦ ?_).sup_eq
  simp only [Submodule.span_singleton_le_iff_mem, span_insert, hP.mul_le, sup_le_iff] at h𝔑P h_prod
  obtain h_le | ⟨hpP, hbP⟩ := h_prod
  · exact hw𝔑 (by rwa [← w.isMaximal.eq_of_le hP.ne_top' h_le] at h𝔑P)
  -- `P` lies over `u` or `star u`, and not over `u`: `betaK d - b` is prime to its conjugate.
  let P' : FinPlace E := ⟨P, hP, fun h_bot ↦ D.level_ne_zero (h_bot.le h𝔑P)⟩
  obtain h_eq | h_eq : P'.below (QuadField d) = u ∨ P'.below (QuadField d) = star u :=
    (h_over _).mpr (by simpa)
  · have h_star_mem : star (betaK d - b) ∈ u.asIdeal := by
      simpa [u, ← h_eq, h_star, mapRingHom_algebraMap_eq] using hbP
    exact IsPrime.notMem_of_isCoprime_of_mem h_coprime hb h_star_mem
  · exact h_conj𝔑 P' h_eq h𝔑P

/-- Let the CM type of `E` pick, at every infinite place `v ≠ v₀`, an embedding whose restriction to
`QuadField d` differs from that of `Φ v₀`. Then for a finite set `B` of places some `N ≠ 0` lies in
no place of `B`, and every nonzero level `𝔑` divisible by `N` carries PEL data of rank `n` that are
good at every place safe for `𝔑` (`IsSafeGoodPEL`). -/
lemma exists_forall_dvd_exists_isSafeGoodPEL (n : ℕ) {d : ℕ} {E : Type} [Field E] [CMBase E]
    [HasQuadSubfield d E] [NeZero n] [HasPrimitiveRoot5040 E]
    (h_restrict : ∀ v : InfinitePlace E, v ≠ v₀ →
      (Φ v).comp (algebraMap (QuadField d) E) ≠ (Φ v₀).comp (algebraMap (QuadField d) E))
    (B : Finset (FinPlace E)) :
    ∃ N : ℕ+, (∀ w ∈ B, ↑N ∉ w.asIdeal) ∧
      ∀ 𝔑 : 𝓞 E, 𝔑 ≠ 0 → ↑N ∣ 𝔑 → ∃ D : PEL E, IsSafeGoodPEL d n 𝔑 D := by
  -- Take `s` a large factorial, `r = s + 1`, the form `r ^ 2 ξ` with `ξ` from
  -- `exists_star_eq_neg_and_im_pos`, its dual group `T`, a Lagrangian through the `r`-torsion, and
  -- `N = r ^ (j + 1) * #T`. The point is that `#T`, like `r`, is prime to `s`, hence odd and prime
  -- to the norms of the places in `B`.
  let incl : QuadField d →+* E := algebraMap (QuadField d) E
  let β : 𝓞 E := algebraMap (𝓞 (QuadField d)) (𝓞 E) (betaK d)
  have hβ : (β : E) = incl ((1 + sqrtNegD d) / 2) := rfl
  have h_star : star β = 1 - β := by
    simp [hβ, ← map_star_CM, RingOfIntegers.ext_iff, map_ofNat]
    ring
  obtain ⟨r₀, h_pad⟩ : ∃ r₀ : ℕ, ∀ r ≥ r₀, HasPadding E r 1 ∧ HasPadding E r β :=
    ((eventually_hasPadding 1).and (eventually_hasPadding β)).exists_forall_of_atTop
  let s : ℕ := (r₀ + B.sup FinPlace.q + 2)!
  have hs_large : r₀ + B.sup FinPlace.q + 2 ≤ s := self_le_factorial _
  let r : ℕ := s.succ
  obtain ⟨ξ, c, hξ_star, hξ_im, hξ_int, m, hm, hmξ⟩ :=
    exists_star_eq_neg_and_im_pos (E := E) (s := s) (by omega)
  -- The `r`-torsion is isotropic for the pairing `ψf (r ^ 2 ξ yᴴ x)`, and lies in a Lagrangian `Λ`.
  obtain ⟨Λ, hΛ_tors, hΛ⟩ := exists_lagrangian_xiForm (n := n) (r := r) hξ_star hξ_int
  have h_tors {x : Fin n → 𝔸f E} (hx : torsionClass x = 0) : torsionClass (r • x) = 0 := by
    rw [map_nsmul, hx, smul_zero]
  -- A subgroup that contains the integral vectors is the preimage of its image.
  have mem_map (A : AddSubgroup (Fin n → 𝔸f E)) (hA : ∀ x, torsionClass x = 0 → x ∈ A)
      (x : Fin n → 𝔸f E) :
      torsionClass x ∈ A.map torsionClass.toAddMonoidHom ↔ x ∈ A :=
    SetLike.ext_iff.1 (A.comap_map_eq_self (f := torsionClass.toAddMonoidHom) hA) x
  -- `T` is the image of the dual `T₀` of the integral vectors.
  let T₀ : AddSubgroup (Fin n → 𝔸f E) := dualOfIntegral n (r ^ 2 * ξ)
  let T : AddSubgroup (AdelicTorsion E (Fin n)) := T₀.map torsionClass.toAddMonoidHom
  -- The integer `(s c - 1) r ^ 2` kills `T`, as `m ξ = s c - 1` with `m` in the different.
  have hT_le : T ≤ (Submodule.torsionBySet (𝓞 E) (AdelicTorsion E (Fin n))
      (span {(s * c - 1) * (r : 𝓞 E) ^ 2})).toAddSubgroup :=
    map_dualOfIntegral_le_torsionBySet hm hmξ
  have h_card : s.Coprime (Nat.card T) := coprime_card_of_le_torsionBySet hT_le
  have h_odd : Odd (Nat.card T) :=
    (h_card.of_dvd_left (dvd_factorial two_pos le_add_self)).odd_of_left
  have h_finite : Finite T := (card_pos_iff.mp h_odd.pos).right
  -- `j` is the degree bound that the field `isCutDegree` of `PEL` asks for.
  obtain ⟨j, hj⟩ : ∃ j, IsCutDegree T j r (thetaRanks T r) := (eventually_isCutDegree ..).exists
  refine ⟨⟨r ^ j.succ * Nat.card T, by bound [h_odd.pos]⟩, fun w hw ↦ ?_, fun 𝔑 h𝔑 hN ↦ ?_⟩
  · -- The norm of `w` lies in `w` and divides `s`, which is prime to `N`.
    have h_dvd : w.q ∣ s := dvd_factorial w.one_lt_q.le (by grind [Finset.le_sup])
    exact natCast_notMem_of_coprime w h_dvd (.mul_right (by simp [r]) h_card)
  -- If `r ^ l • t ∈ T` with `l ≤ j`, then `r ^ l * #T` kills `t`, and it divides the level.
  have h_level (l : ℕ) (hl : l ≤ j) (t : AdelicTorsion E (Fin n)) (ht : r ^ l • t ∈ T) :
      t ∈ Submodule.torsionBy (𝓞 E) _ 𝔑 := by
    apply Submodule.torsionBy_le_torsionBy_of_dvd _ _
      ((mul_dvd_mul_right (pow_dvd_pow r hl.step) (Nat.card T)).natCast.trans hN)
    simpa [-cast_mul, cast_smul_eq_nsmul, mul_nsmul] using nsmul_relIndex_mem ⊥ ht
  -- Two distinct embeddings of the quadratic field `QuadField d` are conjugate.
  have h_conj (v : InfinitePlace E) (hv : v ≠ v₀) :
      ComplexEmbedding.conjugate ((Φ v).comp incl) = (Φ v₀).comp incl :=
    conjugate_comp_eq_of_comp_ne (h_restrict v hv)
  obtain ⟨h_pad_one, h_pad_beta⟩ := h_pad r (by omega)
  let D : PEL E :=
    { β, level := 𝔑, paddedNorm := r, dualTorsion := T, ξ := r ^ 2 * ξ, rank := n
      exponentBound := j
      lagrangian := Λ.map torsionClass.toAddMonoidHom
      star_beta := h_star, level_ne_zero := h𝔑, odd_card := h_odd, nonempty := ⟨0⟩
      three_le_paddedNorm := by omega
      isCutDegree := hj
      mem_torsionBy_level := h_level
      mem_dualTorsion := mem_map T₀ fun x hx z hz ↦
                  ψf_xiForm_eq_one_of_torsionClass_eq_zero hξ_int (h_tors hx) (h_tors hz)
      mem_lagrangian := by simpa only [mem_map Λ fun x hx ↦ hΛ_tors (h_tors hx)] using hΛ
      torsion_mem_lagrangian := Quot.ind fun x hx ↦ ⟨x, hΛ_tors hx, rfl⟩
      hasPadding_one := h_pad_one
      hasPadding_beta := h_pad_beta
      xi_im_pos v := by simpa [sq, re_Φ_eq_zero_of_star_eq_neg hξ_star] using hξ_im v
      xi_re_eq_zero v := by simp [sq, re_Φ_eq_zero_of_star_eq_neg hξ_star]
      emb_beta_eq_of_ne v hv := by
        simpa [hβ, h_star, map_ofNat] using
          congrArg star (DFunLike.congr_fun (h_conj v hv) (sqrtNegD d))
      emb_star_beta_ne := by simp [hβ, ← map_star_CM, neg_eq_self, Subtype.ext_iff, NeZero.ne] }
  refine ⟨D, rfl, rfl, rfl, fun w hw ↦ ?_⟩
  -- `r` and `#T` divide `N`, which divides the level, and the level is not in `w`.
  obtain ⟨-, h𝔑_notMem, -⟩ := id hw
  have h_units : ↑D.paddedNorm ∉ w.asIdeal ∧ ↑(Nat.card D.dualTorsion) ∉ w.asIdeal := by
    simpa [D, ← eq_zero_iff_mem] using h𝔑_notMem ∘ w.asIdeal.mem_of_dvd hN
  exact pel_good_of_safe D rfl hw h_units.left h_units.right

/-- Existence of PEL data. Let `d % 4 = 3`, let the CM field `E ⊇ QuadField d = ℚ(√-d)` satisfy
`HasPrimitiveRoot5040 E`, let `n ≠ 0`, `σ` an embedding `E →+* ℂ`, `B` a finite set of places. Some
CM type `Ψ` has `Ψ.Φ Ψ.v₀ = σ` and `Ψ.Φ v ≠ Ψ.Φ Ψ.v₀` on `QuadField d` for `v ≠ Ψ.v₀`, and some
`N ≠ 0` in no place of `B` is such that every nonzero level `𝔑` divisible by `N` carries PEL data as
in `IsSafeGoodPEL`: rank `n`, `β = (1 + √-d) / 2`, good at every place safe for `𝔑`. -/
lemma exists_pel (n : ℕ) {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
    [HasQuadSubfield d E] [NeZero n] [HasPrimitiveRoot5040 E] (σ : E →+* ℂ)
    (B : Finset (FinPlace E)) :
    ∃ Ψ : CMBase E,
      (Ψ.Φ Ψ.v₀ = σ ∧
       ∀ v : InfinitePlace E, v ≠ Ψ.v₀ →
         (Ψ.Φ v).comp (algebraMap (QuadField d) E) ≠
           (Ψ.Φ Ψ.v₀).comp (algebraMap (QuadField d) E)) ∧
      ∃ N : ℕ+, (∀ w ∈ B, ↑N ∉ w.asIdeal) ∧
        ∀ 𝔑 : 𝓞 E, 𝔑 ≠ 0 → ↑N ∣ 𝔑 → ∃ D : PEL E, IsSafeGoodPEL d n 𝔑 D := by
  obtain ⟨Ψ, hΨ_base, hΨ_restrict⟩ := exists_cmBase_restrict_ne (d := d) σ
  exact ⟨Ψ, ⟨hΨ_base, hΨ_restrict⟩, exists_forall_dvd_exists_isSafeGoodPEL n hΨ_restrict B⟩

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.TraceFormula.DefiniteTrace
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.Variety.DefiniteClass end GRHReadable.New.Variety.DefiniteClass
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Trace formula for algebraic forms, finiteness of signed frame classes, the definite side

This file gives a trace formula for a Hecke operator on a finite-dimensional space of algebraic
forms, computed from class representatives with weights. It also shows that only finitely many
double cosets GL_n(E) x (GU ∩ V), with V an open subgroup, contain a signed frame. These results
serve the definite side of the comparison of traces. There the trace of a regular Hecke element on
forms supported on definite frames is written as a sum over orbits of triples.

## Main definitions and results

* `New.trace_eq_weighted_sum`: the trace of the twisted Hecke operator `T` on a finite-dimensional
  space of algebraic forms, from representatives `r i` with weights `w i`.
* `New.Variety.finite_isSignedFrame_classes`: for an open subgroup V, only finitely many double
  cosets GL_n(E) x (GU ∩ V) contain a signed frame.
* `New.Variety.definiteForms`: the forms with values in a representation `ξ` of `GL n E` that
  are left `GL n E`-equivariant, vanish off the definite frames and are right invariant under the
  level.
* `New.Variety.definiteForms.rep`: the action of the Hecke algebra `New.Variety.heckeAlgebra` on it.
* `New.Variety.finite_definiteForms`, `New.Variety.finite_support_countTerm_definite`,
  `New.Variety.trace_definiteForms_eq_finsum_countTerm`: finite dimension, finite support and the
  trace formula.

Notions from other files:
* `New.levelSpace π K`: The vectors fixed by the subgroup `K` under the representation `π`; here
  `π` is `New.rightRegular`, the action of `G` on functions `G → W` by right translation.
* `New.Variety.GU`: The unitary similitudes: the `g ∈ GL_n(𝔸f E)` with `c • gᴴ g = ε • 1` for some
  rational `c > 0` and unit `ε` of `Ẑ`, that is, the frames of the forms `c • 1`.
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Variety.IsRegularHecke`: a(x⁻¹y⁻¹xK) ≠ 0 forces the characteristic polynomial of `y` to
  be separable.
* `New.Variety.IsNeat`: The level 𝔑 is neat: 𝔑 ≠ 0 and, whenever `x` is a signed frame with `ℓ` for
  some form (`New.Variety.IsSignedFrame`), every y in GL_n(E) with x⁻¹yx in `levelGU n 𝔑` that fixes
  ℓ under `New.Variety.ratConj` equals 1.

## Relation to the literature

Known; see `Lib.Shimura.TraceFormula.MarkedDefiniteSums` and
`Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

noncomputable section

/-!
## Trace of a Hecke operator from weighted class representatives

The identity of a space `M` of equivariant forms is written as a weighted sum of maps that factor
through `W` by evaluation at representatives `r i`; the trace then moves over to `W`.
-/

/-!
## Finiteness of double cosets carrying signed frames

An element `x` is a frame for a rational matrix β (`New.Variety.IsFrameFor`) if xᴴ β x is a unit of
Ẑ times the identity. `New.Variety.IsSignedFrame x ℓ` asks for such a β that is positive definite at
all infinite places other than the base place v₀ given by `CMBase E`, and such that β ℓ is positive
definite at v₀.
-/

/-!
## Definite forms, their Hecke action and their trace

Conventions: `New.Variety.IsSignedFrame x 1` says that `x` is a frame for a rational form that is
positive definite at every infinite place (a definite frame).
-/

section DefiniteTrace

open _root_.GRHReadable.Set _root_.Set _root_.DoubleCoset _root_.Quotient _root_.Set.Quotient _root_.Submodule

open scoped _root_.NumberField

namespace New.Variety

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E} {W : Type}
  [AddCommGroup W] [Module ℂ W] (ξ : Representation ℂ (GL n E) W)

open _root_.GRHReadable.New.Variety.DefiniteClass

variable [Module.Finite ℂ W]

/-- The trace formula on the definite side. Let `W` be finite-dimensional, `𝔑` neat and `a` a
regular Hecke element. Suppose `tr ξ(y⁻¹) = ∑ i, w P i` whenever the characteristic polynomial `P`
of `y` is separable. Then the trace of `a` on definite forms is the sum, over all orbits of triples,
of the definite terms `countTerm False a w` (the flag `False` selects definite frames). On the orbit
of `(x_j K, y⁻¹, μ)` this term is `heckeCosetFn a (x_j⁻¹ y x_j) * w (y⁻¹).charpoly μ`
(`countTerm_orbit`). -/
lemma trace_definiteForms_eq_finsum_countTerm (hN : IsNeat n 𝔑) {a : heckeAlgebra n ℂ 𝔑}
    {w : Polynomial E → n → ℂ} (ha : IsRegularHecke a)
    (hw : ∀ y : GL n E, y.val.charpoly.Separable →
      (ξ y⁻¹).trace ℂ W = ∑ i : n, w y.val.charpoly i) :
    (definiteForms.rep 𝔑 ξ a).trace ℂ (definiteForms 𝔑 ξ) =
      ∑ᶠ c : MulAction.orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n),
        countTerm False a w c := by
  -- Only the orbits of the triples `(x_j K, y⁻¹, μ)` count, and these orbits are distinct.
  have h_orbits : ∑ᶠ c, countTerm False a w c =
      ∑ᶠ (j : DefiniteClass n 𝔑) (y : GL n E) (μ : n), countTerm False a w (orbit (j, y, μ)) := by
    rw [← finsum_curry₃ (fun p ↦ countTerm False a w (orbit p))
        ((finite_support_countTerm_definite hN a w).preimage (orbit_injective hN).injOn),
      ← finsum_mem_range (orbit_injective hN), finsum_mem_def,
      indicator_eq_self.mpr (support_countTerm_subset_range_orbit a w)]
  -- Either the coefficient of `a` vanishes, or `y` is regular and `hw` applies.
  have h_term (j : DefiniteClass n 𝔑) (y : GL n E) :
      heckeCosetFn a (j.frame⁻¹ * toFinGL y * j.frame) * (ξ y).trace ℂ W =
        ∑ᶠ μ : n, countTerm False a w (orbit (j, y, μ)) := by
    simp_rw [finsum_eq_sum_of_fintype, countTerm_orbit, ← Finset.mul_sum]
    by_cases h_coeff : heckeCosetFn a (j.frame⁻¹ * toFinGL y * j.frame) = 0
    · rw [h_coeff, zero_mul, zero_mul]
    · have h_separable : (y⁻¹).val.charpoly.Separable :=
        ha (x := j.frame) (by simpa only [invAutInFrame, inv_inv] using h_coeff)
      rw [← hw y⁻¹ h_separable, inv_inv]
  rw [trace_definiteForms_eq_finsum_definiteClass ξ hN a, h_orbits]
  simp_rw [h_term]

end New.Variety

end DefiniteTrace

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.UniversalFamily
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.ProjSpace end GRHReadable.New.ProjSpace
namespace GRHReadable.New.ThetaObject end GRHReadable.New.ThetaObject
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.ThetaTori.PeriodMap end GRHReadable.New.ThetaTori.PeriodMap
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Existence of the universal theta family over a smooth projective base

`New.Variety.ThetaNull.nonempty_universalFamily` shows, when `R` is a localization of `𝓞 E` at a
submonoid of non-zero-divisors and every maximal ideal of `R` lies over a good prime for `D`
(`IsGoodOver D R`), that the type `New.Variety.UniversalFamily D R` of universal objects is
nonempty. A universal object is a family of theta-embedded abelian schemes for the PEL data `D`
(`New.ThetaFamily`) over a projective `R`-scheme that is smooth of relative dimension
`card D.Index - 1`. Its fibres at a dense set of complex points are the theta tori
(`New.ThetaTori.ThetaTorus`) of all analytic families (`New.Variety.AnalyticFamily`). Its
uniformisations are holomorphic in the parameter and in the fibre.

The base is the reduced closure of the theta coordinates of the level points in a product of
projective spaces. `New.Variety.exists_thetaFamily_of_points` puts a family on it, using good
reduction at the level points. Smoothness comes from the immersion of the balls and the tangent
bound.

Notions from other files:
* `New.ThetaObject.TorusModel`: a model of a fibre of the family on the complex torus of a polarised
  period map, with its uniformisation and its theta functions `θ`.
* `LineBundle.IsHomogeneousCoords L t v`: `v` are homogeneous coordinates of the point `t` for `L`:
  `t` lies in the chart `j` of `L` exactly when `v j` is a unit, and there the transition function
  to the chart `k` is `v k / v j`. For a linear system (`IsLinearSystem`), the transition functions
  are regular on the charts and give homogeneous coordinates.
* `ReducedClosure`: the reduced Zariski closure `W` of a family of tuples of complex points in a
  product of schemes, with its complex points `point a`, which are dense.
* `PEL.IsGoodAt D w`: the prime `w` of `𝓞 E` is good for the data `D`: it contains neither
  `D.paddedNorm` nor the order of `D.dualTorsion`, and it contains a prime number `p` and `D.β - b`
  for an integer `b` with `D.β - b` coprime to `star D.β - b`, and two further conditions hold
  (see its definition).

## Relation to the literature

Known result: Moduli of abelian varieties by theta values via theta-null embedding and universal
family. Here the base is the closure of the theta values at the level points of PEL tori, not a
locus cut out by quartic relations; the family on it comes from
`New.Variety.exists_thetaFamily_of_points`. Source: D. Mumford, On the equations defining abelian
varieties II, Invent. Math. 3 (1967) 75-135; theta groups in part I, Invent. Math. 1 (1966) 287-354.
-/

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.NumberField _root_.IsLocalRing _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.New _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.ThetaTori _root_.CategoryTheory.Over _root_.GRHReadable.New.ProjSpace _root_.FaithfulSMul _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.NumberField.Ideal _root_.IsPrime _root_.Ideal.IsPrime _root_.GRHReadable.New.ThetaTori.PeriodMap _root_.And

noncomputable section

namespace New.Variety.ThetaNull

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {R : Subalgebra (𝓞 E) E}

namespace ThetaClosure

section AnyParameters

variable [Fintype D.levelTorsion] {B : Type} {y : B → FamilyParameter D} (C : ThetaClosure R y)

/-- The theta coordinates of the level point `ω` at the parameter `y b` are homogeneous
coordinates of the complex point at `b` for the bundle of the factor `ω`. -/
lemma isHomogeneousCoords_complexPoint (b : B) (ω : D.levelTorsion) :
    (C.coordBundle ω).IsHomogeneousCoords (C.complexPoint b) ((y b).levelCoords ω) := by
  -- The bundle is pulled back along the projection to the factor `ω`, which sends the point at `b`
  -- to `levelPoint R ω (y b)`.
  rw [IsHomogeneousCoords.pull_iff, ← comp_left, C.point_comp_proj]
  exact isHomogeneousCoords_levelPoint ω (y b)

variable [IsNoetherianRing R] {κ : Type} [Finite κ] {j : κ → B}

/-- Let `R` be a noetherian `𝓞 E`-subalgebra of the CM field `E`, with the PEL data `D` good at its
maximal ideals. If finitely many points `j i` are dense in the closure `C`, then every point `z`
specialises to the centre of an arc through one of them, and the arc lies over a good prime. -/
lemma exists_arc_isGoodAt (hR_good : IsGoodOver D R)
    (h_dense : IsDenseFamily fun i : κ ↦ C.complexPoint (j i)) (z : C.scheme.left) :
    ∃ (i : κ) (v : Valuation ℂ NNReal) (α : Spec (.of v.valuationSubring) ⟶ C.scheme.left),
      specMap v.valuationSubring.subtype ≫ α = C.complexPoint (j i) ∧
      z ⤳ α (closedPoint v.valuationSubring) ∧
      D.IsGoodAt
        ((maximalIdeal v.valuationSubring).comap (Spec.preimage (α ≫ C.toIntegers)).hom) := by
  -- By properness `z` specialises to a point `w` over a maximal ideal `m` of `R`.
  have h_noeth : IsLocallyNoetherian C.scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian C.scheme.hom
  obtain ⟨m, hm, hzm⟩ := (C.scheme.hom z).asIdeal.exists_le_maximal (C.scheme.hom z).isPrime.ne_top
  obtain ⟨w, hzw, hw⟩ : ∃ w : C.scheme.left, z ⤳ w ∧ C.scheme.hom w = ⟨m, hm.isPrime⟩ :=
    C.scheme.hom.isClosedMap.specializingMap
      ((PrimeSpectrum.le_iff_specializes _ ⟨m, hm.isPrime⟩).mp hzm)
  -- An arc from one of the dense complex points `j i` has `w` as its closed point.
  obtain ⟨i, v, α, hα, rfl⟩ := exists_valuative_arc_of_isDenseFamily _ h_dense w
  refine ⟨i, v, α, hα, hzw, ?_⟩
  -- The ideal in question is the prime of `𝓞 E` below `m`.
  have h_ideal :
      (maximalIdeal v.valuationSubring).comap (Spec.preimage (α ≫ C.toIntegers)).hom =
        (C.scheme.hom (α (closedPoint v.valuationSubring))).asIdeal.comap (algebraMap (𝓞 E) R) :=
    congrArg (fun f ↦ (f (closedPoint _)).asIdeal) (Spec.map_preimage (α ≫ C.toIntegers))
  rw [h_ideal, hw]
  exact hR_good m hm

end AnyParameters

end ThetaClosure

end New.Variety.ThetaNull

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Transfer.WeightOccurs
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Coefficient systems from weights and the degrees where Hecke eigensystems occur

A weight `κ` gives a coefficient system on `GL_a(E)`. Its Hecke eigensystems occur in the degrees
given by the jumps of `κ`, in the sense of `New.Variety.OccursInWeight`: the local terms of the
Lefschetz side do not all cancel.

`Φ v` is the embedding that the CM type chooses at `v`, and `v₀` is the base infinite place fixed by
`New.CMBase E`.

* `New.Variety.occursInWeight_of_isTestEigenform`: the Hecke eigenvalues of a test eigenform occur,
  if the character of the coefficients is given by a Schur polynomial and powers of the determinant.
* `New.Variety.exists_isCoefficientSystem`: the coefficient system attached to a weight, and the
  occurrence of the eigensystems of its test vectors.

Notions from other files:
* `New.Weight`: For `κ : Weight E` and an infinite place `v` of `E`, `κ.1 v h` is the number of
  columns of height `h` of a Young diagram, and `κ.2 v` is an integer exponent of the determinant.
* `New.Variety.entryConj`: The endomorphism of the unitary group {g : gᴴg = 1} of matrices over R
  indexed by `n` that applies the involution of R to each entry.
* `New.jumps`: The multiset {j − 1 − λ_j} if σ is in the CM type, else {λ_j + a − j}, 1 ≤ j ≤ a,
  with λ the highest weight of κ at σ.
* `New.Space.weightRep`: The representation of the rational unitary group on coordinate vectors of
  weight `(κ.1, κ.2)`, through its components at the infinite places and `New.conjWeylRep`.

## Relation to the literature

Known result: Transfer of eigensystems between unitary inner forms differing at a real place. Only
the occurrence is proved here, namely that the Hecke eigensystem of a definite form occurs, in each
Hodge weight, on the variety for signature (1, n-1), with n odd and a cuspidal type at one split
place. It is proved by comparing two finite counts, without stabilisation. Source: Harris and
Labesse, Conditional base change for unitary groups, Asian J. Math. 8 (2004), Thm 2.1.2; Labesse,
Changement de base CM et séries discrètes (2011), Thm 5.4; count as in Goresky and MacPherson, The
topological trace formula (2003), and Shimura, On the trace formula for Hecke operators, Acta Math.
132 (1974).
-/

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.IsAlgClosed _root_.LinearMap _root_.Submodule _root_.GRHReadable.New.QuadField _root_.Fin _root_.Matrix.Fin

/-- For unitary `y`, `twistedWeylRep κ p m y` is the action of `ȳ` in weight `κ`. -/
lemma New.Variety.weightRep_entryConj_eq_twistedWeylRep {E : Type} [Field E] [CMType E] {a : ℕ}
    (κ : Weight E) (p : InfinitePlace E → Prop) (m : ℕ) (y : U (1 : Matrix (Fin a) (Fin a) E)) :
    (stdSpace E (Fin a)).weightRep κ.1 κ.2 (entryConj y) = twistedWeylRep κ p m y.val := by
  -- The determinant has norm one, and both branches of the embedding at `v` are `Φ v y`; on the
  -- other side `entryConj` and `stdSpace_weightRep_apply` each conjugate the entries once.
  have h_unitary : y.val.valᴴ * 1 * y.val.val = 1 := y.prop
  have h_norm (v : InfinitePlace E) :
      Φ v y.val.val.det * starRingEnd ℂ (Φ v y.val.val.det) = 1 := by
    simpa [mul_comm] using congrArg (fun M : Matrix (Fin a) (Fin a) E ↦ Φ v M.det) h_unitary
  have h_embedding : extendedEmbedding p y.val =
      fun v ↦ .map ((Φ v).comp (starRingEnd E)) (entryConj y).val := by
    ext v
    simp [extendedEmbedding, entryConj, invTransposeGL, transposeGL, starRingEnd_apply (R := E),
      apply_ite, Matrix.ite_apply, ← map_inv, inv_eq_left_inv y.prop]
  refine LinearMap.ext fun w ↦ (stdSpace_weightRep_apply (entryConj y) w).trans ?_
  simp [twistedWeylRep, twistedWeylMatrix, prod_embeddings_eq_prod_pairs, h_norm, h_embedding]
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SeedRepresentation
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Seed representations: odd rank, a cuspidal type and free jumps

The Galois representation of a form `f` of odd rank on the definite unitary group, under two extra
local hypotheses: a cuspidal type at a split place and free jumps.

* `New.GaloisRep.exists_rep_of_cuspidal_type`: under these hypotheses, there is a continuous
  representation with the characteristic polynomials of Frobenius given by the Hecke polynomials of
  `f`, spherical at a further split place outside the ramification.

The proof transfers `f` to a form on the definite frames on which the centre acts by a character
(`New.GaloisRep.exists_central_eigenform`), realizes its Hecke eigenvalues in the cohomology of a
PEL model for each complex embedding of `E`, and joins the representations so obtained into one of
rank `a` (`New.GaloisRep.exists_galRep_charpoly_eq_of_forall_embedding`).

Notions from other files:
* `New.jumps κ N σ`: the multiset {j − 1 − λ_j} if σ is in the CM type, else {λ_j + N − j},
  1 ≤ j ≤ N, with λ the highest weight of κ at the place v of σ: λ_j = `κ.2 v` + Σ_{j ≤ h < N}
  `κ.1 v h`.
* `New.Variety.definiteForms 𝔑 ξ`: the functions `φ` on `GL n (𝔸f E)` with `φ (y x) = ξ y (φ x)` for
  rational `y`, zero off the definite frames, and right invariant under the level `levelGU n 𝔑`.
* `New.Variety.IsSafe 𝔑 w`: the place of `QuadField d` below `w` satisfies `IsSplitPrimeToDisc`, and
  `𝔑` lies neither in `w` nor in any place above the conjugate of that place.
* `New.GaloisRep.IsSphericalAbove r R J w P`: at every place above `w`, `r` is unramified or
  crystalline, its jumps are related to the multisets `J` by `R` (`OccursIn`: each member of `J` is
  among its jumps; `Eq`: they are exactly its jumps), and `P` kills its geometric Frobenius
  elements.
* `New.HasNoSmallRelations e`: two families of natural numbers with the same sum, at most
  `(n + 1) ^ 2`, and the same sum weighted by the `e i`, are equal.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank` for sources.
-/

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New _root_.GRHReadable.New.Variety _root_.GRHReadable.New.Period _root_.IsLocalization _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Gf

/-- The submonoid of the integers of `E` that lie in no place `u` with `G u` is disjoint from the
place `w` exactly when `G w` holds. -/
lemma New.GaloisRep.disjoint_iInf_primeCompl_iff {E : Type} [Field E] [NumberField E] [IsCMField E]
    (G : FinPlace E → Prop) (w : FinPlace E) :
    Disjoint (⨅ (u : FinPlace E) (_ : G u), u.asIdeal.primeCompl : Submonoid (𝓞 E)).carrier
        w.asIdeal ↔ G w := by
  -- An element `y` lying in `w` and in no other place is such an integer unless `G w` holds.
  -- It is a level with prescribed places `{w}`, for the whole group and the integer `N = 1`.
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 E, ∀ u : FinPlace E, y ∈ u.asIdeal ↔ u = w := by
    obtain ⟨y, -, hy_mem, -⟩ :=
      exists_levelGU_invTransposeGL_le (n := Unit) isOpen_univ le_top (S := {w})
        (fun u hu ↦ Or.inl hu) 1
    exact ⟨y, by simpa [Ideal.one_notMem] using hy_mem⟩
  simp only [Set.disjoint_left, Submonoid.mem_carrier, SetLike.mem_coe, Submonoid.mem_iInf,
    Ideal.mem_primeCompl_iff]
  constructor
  · intro h_disj
    by_contra hG_w
    have hy_notMem (u : FinPlace E) (hG_u : G u) : y ∉ u.asIdeal := by
      rw [hy u]
      rintro rfl
      exact hG_w hG_u
    exact h_disj hy_notMem ((hy w).mpr rfl)
  · exact fun hG_w z hz ↦ hz w hG_w

open _root_.Classical in
/-- The place `w₁` together with the places `u` of `S` or conjugate to a place of `S` such that
the conjugate of the place of `QuadField d` below `u` is neither the place below `w₀` nor the
place below `w'`. The seed construction takes a level that lies exactly in these places and in the
places that contain an integer `N`. -/
noncomputable def New.GaloisRep.levelPlaces {E : Type} [Field E] [NumberField E]
    [IsCMField E] (d : ℕ) [HasQuadSubfield d E] (S : Finset (FinPlace E)) (w₀ w₁ w' : FinPlace E) :
    Finset (FinPlace E) :=
  insert w₁ {u ∈ S ∪ S.image star |
    star (u.below (QuadField d)) ∉ [w₀.below (QuadField d), w'.below (QuadField d)]}

/-- Rational unitary matrices act on a form through its coefficient system. Let `f` be a form of
weight `κ` on the unitary group, and let `ξ y` be the action of `ȳ` in weight `κ` for unitary `y`
(`hξ`). Then every rational unitary `y` acts on `f` by left translation by
`embFin (entryConj y)`, whose inverse transpose is `toFinGL y`. -/
lemma New.GaloisRep.exists_apply_mul_eq_of_mem_unitary {E : Type} [Field E] [CMType E]
    {a : ℕ} {κ : Weight E} {f : Gf E (Fin a) → WeylIndex (Fin a) κ.1 → ℂ}
    (hf : f ∈ (stdSpace E (Fin a)).forms κ)
    {ξ : Representation ℂ (GL (Fin a) E) (WeylIndex (Fin a) κ.1 → ℂ)}
    (hξ : ∀ y : U (1 : Matrix (Fin a) (Fin a) E),
      (stdSpace E (Fin a)).weightRep κ.1 κ.2 (entryConj y) = ξ y.val)
    (y : GL (Fin a) E) (hy : y ∈ U (1 : Matrix (Fin a) (Fin a) E)) :
    ∃ c : Gf E (Fin a),
      (∀ u : Gf E (Fin a), f (c * u) = ξ y (f u)) ∧ invTransposeGL c.val = toFinGL y := by
  refine ⟨(stdSpace E (Fin a)).embFin (entryConj ⟨y, hy⟩), fun u ↦ ?_, ?_⟩
  · simpa [hξ] using hf.right (entryConj ⟨y, hy⟩) u
  · -- `erw`: the form `(stdSpace E (Fin a)).J` of the standard space is `1` only by unfolding
    erw [stdSpace_embFin]
    rfl

/-- An embedding `s` of `E` that induces a safe place `w` (`IsSafe 𝔑 w`) restricts on `QuadField d`
to the embedding given by `ε`, if `𝔑 ∈ w₀` and `v`, the place of `ε`, lies over the same place of
`QuadField d` as `w₀`. Otherwise `s` restricts to its conjugate, and `w₀` would lie above the
conjugate of the place below `w`, which a safe place forbids. -/
lemma New.GaloisRep.comp_algebraMap_eq_of_isSafe {ℓ : ℕ} {E : Type} {d : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E] {𝔑 : 𝓞 E} {w w₀ v : FinPlace E} (hw : IsSafe 𝔑 w)
    (h𝔑_w₀ : 𝔑 ∈ w₀.asIdeal)
    (hv_below : v.below (QuadField d) = w₀.below (QuadField d)) {ε : Ω →+* PadicAlgCl ℓ}
    (hε : placeOfEmb (ε.comp (algebraMap E Ω)) = v) {s : E →+* ℂ} (hs : inducedPrime s = w) :
    s.comp (algebraMap (QuadField d) E) =
      (ιℓ.symm.toRingHom.comp (ε.comp (algebraMap E Ω))).comp (algebraMap (QuadField d) E) := by
  -- `QuadField d` has one infinite place, so `s` restricts to the embedding of `ε` or to its
  -- conjugate.
  obtain ⟨-, -, hw_conj⟩ := hw
  refine (InfinitePlace.mk_eq_iff.mp (by subsingleton)).resolve_right fun h ↦ hw_conj w₀ ?_ h𝔑_w₀
  ext x
  -- `x` lies in a place exactly when its image has norm below `1`; compare the two embeddings.
  simpa [← hv_below, ← hs, ← hε, map_star_CM] using
    congrArg (fun z : ℂ ↦ ‖ιℓ z‖ < 1) (RingHom.congr_fun h x).symm

open _root_.Classical in
/-- A principal level inside the stabiliser of `f`: if `f` has an open stabiliser and is fixed by
the integral points trivial at `S ∋ w₀`, and each place of `insert w₁ S` or its conjugate lies in
`levelPlaces d S w₀ w₁ w'`, then some multiple `𝔑` of `N` lies exactly in the places containing `N`
and those of that set, and each `u` whose inverse transpose lies in `levelGU (Fin a) 𝔑` fixes `f`,
is `≡ 1` modulo `w₀` and lies in `proIwahori` at `w₁`. -/
lemma New.GaloisRep.exists_levelGU_le_rightStabilizer {ℓ : ℕ} {E : Type} {d : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E] {a : ℕ} {W : Type} {f : Gf E (Fin a) → W → ℂ}
    (hf_open : IsOpen ((rightStabilizer f : Subgroup (Gf E (Fin a))) : Set (Gf E (Fin a))))
    {S : Finset (FinPlace E)} (hf_off : ∀ k ∈ stdLevel E (Fin a) ⊓ Gf.trivialOn (Fin a) S,
      rightRegular ℂ (Gf E (Fin a)) (W → ℂ) k f = f)
    {w₀ w₁ w' : FinPlace E} (hS : w₀ ∈ S)
    (h_cover : ∀ w ∈ insert w₁ S, w ∈ levelPlaces d S w₀ w₁ w' ∨ star w ∈ levelPlaces d S w₀ w₁ w')
    (N : ℕ+) :
    ∃ 𝔑 : 𝓞 E, ((N : ℕ) : 𝓞 E) ∣ 𝔑 ∧
      (∀ w : FinPlace E, 𝔑 ∈ w.asIdeal ↔ ((N : ℕ) : 𝓞 E) ∈ w.asIdeal ∨
        w ∈ levelPlaces d S w₀ w₁ w') ∧
      ∀ u : Gf E (Fin a), invTransposeGL u.val ∈ levelGU (Fin a) 𝔑 →
        u ∈ rightStabilizer f ∧ Gf.atPlace w₀ u ∈ localCongruence (Fin a) w₀ 0 ∧
          Gf.atPlace w₁ u ∈ proIwahori := by
  let H : OpenSubgroup (Gf E (Fin a)) := ⟨rightStabilizer f, hf_open⟩ ⊓
    (.comap _ (continuous_atPlace w₀) ⟨localCongruence _ _ 0, isOpen_localCongruence⟩ ⊓
      .comap _ (continuous_atPlace w₁) ⟨proIwahori, isOpen_proIwahori⟩)
  have hH : stdLevel E _ ⊓ Gf.trivialOn _ ↑(insert w₁ S) ≤ H.toSubgroup := fun k hk ↦
    ⟨congrFun (hf_off k (hk.imp_right (by simp))), by simp [mem_trivialOn.mp hk.2, hS]⟩
  exact exists_levelGU_invTransposeGL_le H.isOpen' hH h_cover N

/-- At a safe place `w`, the Hecke element `heckeSum` of index `j` acts on `ψ` by the eigenvalue
`t w j` of `f` (`ht_eig`) times `ω` of the inverse of `uniformizerNorm w ^ j`: the linear maps `L`,
with `L w hw f = ψ`, carry the local Hecke operator over from `f` (`hL`), and the central scalar
acts through `ω` (`hψ_cen`). -/
lemma New.GaloisRep.asAlgebraHom_heckeSum_eq_smul {E : Type} {d : ℕ} [Field E] [CMBase E]
    [EmbeddedNumberField E] [HasQuadSubfield d E] {n W : Type} [Fintype n] [DecidableEq n]
    [AddCommGroup W] [Module ℂ W] {𝔑 : 𝓞 E} {f : Gf E n → W}
    {ξ : Representation ℂ (GL n E) W} {ψ : GL n (𝔸f E) → W}
    (hψ_mem : ψ ∈ Variety.definiteForms 𝔑 ξ) {ω : (𝔸f (QuadField d))ˣ →* ℂ}
    (hψ_cen : ∀ x : (𝔸f (QuadField d))ˣ,
      rightRegular ℂ (GL n (𝔸f E)) W (centralScalar x) ψ = ω x • ψ)
    (L : (w : SplitFinPlace E) → 𝔑 ∉ (star w.val).asIdeal → (Gf E n → W) →ₗ[ℂ] GL n (𝔸f E) → W)
    (hL : ∀ (w : SplitFinPlace E) (hw : 𝔑 ∉ (star w.val).asIdeal)
      (g : GL n (LocField (w : FinPlace E))),
      rightRegular ℂ (GL n (𝔸f E)) W (conjAtSplit w g) ψ =
        L w hw (rightRegular ℂ (Gf E n) W (ofSplitPlace w.prop g) f))
    {t : SafePlace 𝔑 → ℕ → ℂ}
    (ht_eig : ∀ (w : SafePlace 𝔑) (j : ℕ),
      heckeSplit (rightRegular ℂ (Gf E n) W) w.val.prop j f = t w j • f)
    (w : SafePlace 𝔑) (j : ℕ) :
    (rightRegular ℂ (GL n (𝔸f E)) W).asAlgebraHom (heckeSum n ℂ w.val j) ψ =
      (t w j * (ω (uniformizerNorm w.val))⁻¹ ^ j) • ψ := by
  obtain ⟨-, -, hw_conj⟩ := w.prop
  have hw : 𝔑 ∉ (star w.val.val).asIdeal := hw_conj _ (below_star ..)
  have hL_f : L _ hw f = ψ := by simpa using (hL _ hw 1).symm
  let π := (rightRegular ℂ (GL n (𝔸f E)) W).comp (conjAtSplit w.val)
  have h_equiv (g : GL n (LocField (w.val : FinPlace E))) :
      L _ hw (((rightRegular ℂ (Gf E n) W).comp (ofSplitPlace w.val.prop)) g f) =
        π g (L _ hw f) := by
    simpa [hL_f, π] using (hL _ hw g).symm
  -- `L` intertwines the local actions on `f` and `ψ`, hence the Hecke operators.
  have h_eig : heckeGL π j ψ = t w j • ψ :=
    calc heckeGL π j ψ = heckeGL π j (L _ hw f) := by rw [hL_f]
      _ = L _ hw (heckeSplit (rightRegular ℂ (Gf E n) W) w.val.prop j f) :=
        (map_heckeFun _ (isHeckeFunction_basicDoubleCoset j).1 h_equiv).symm
      _ = t w j • ψ := by rw [ht_eig, map_smul, hL_f]
  -- `heckeSum` at `(w, j)` is the `j`-th Hecke operator at `w`, then a central scalar.
  rw [asAlgebraHom_heckeSum (w, j) hψ_mem.right, h_eig, map_smul, hψ_cen]
  simp [smul_smul]
end GRHReadable
end


