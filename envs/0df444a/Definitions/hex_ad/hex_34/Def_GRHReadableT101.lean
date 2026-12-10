-- Prove2me | Definitions.hex_ad.hex_34.Def_GRHReadableT101
-- name    : GRHReadableT101
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:31:57.796232+00:00
-- url     : https://prove2.me/theorems/ad3448af-1b94-54de-bcc0-375808112439
-- title:
--   Definitions bundle GRHReadableT101 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 22 declarations of that development: 22 theorems.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.TraceFormula.ChangingSigns`, `Lib.Cohomology.ProjectiveLine.ConstantLineFormula`, `Lib.Cohomology.ProjectiveLine.TiltedLineFormula`, `Lib.Cohomology.ProperBaseChange.Theorem`, `Lib.Cohomology.SmoothBaseChange`, `Lib.Cyclotomic.Kolyvagin.DerivativeCocycles`, `Lib.GaloisRep.Main.CuspidalTypes`, `Lib.General.NumberTheory.GaussValuation`, `Lib.PadicComparison.Duality.GoodPairs`, `Lib.PadicComparison.Duality.LineIntegration`, `Lib.Shimura.HeckeTower.Model`.
--
--   **Imports.** It imports the bundles `GRHReadableT077`, `GRHReadableT078`, `GRHReadableT083`, `GRHReadableT084`, `GRHReadableT085` and `GRHReadableT087` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT118`, `GRHReadableT119`, `GRHReadableT122` and `GRHReadableT124`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_fb.hex_1a.Def_GRHReadableT077
import Definitions.hex_8b.hex_4a.Def_GRHReadableT078
import Definitions.hex_35.hex_71.Def_GRHReadableT083
import Definitions.hex_7a.hex_66.Def_GRHReadableT084
import Definitions.hex_1e.hex_53.Def_GRHReadableT085
import Definitions.hex_08.hex_9d.Def_GRHReadableT087

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.ChangingSigns
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Types of frames with a similitude, and the permutation of orbits that changes signs

Let E be a CM field with CM type Φ and y ∈ GL_n(E). If the characteristic polynomial of y is
separable, its roots under an embedding into ℂ are numbered by `New.Variety.numberedRoots`.
`New.Variety.MarkedTriple` K Z is the set of triples (xK, y, μ), x ∈ GL_n(𝔸_f), y ∈ GL_n(E) and
μ ∈ Z; z ∈ GL_n(E) acts on it by (xK, y, μ) ↦ (zxK, zyz⁻¹, μ).

* `New.Variety.IsEllipticSimilitude`: y has irreducible characteristic polynomial and is a
  similitude of a form β with multiplier ν, all of whose eigenvalues r satisfy r r̄ = ν.
* `New.Variety.HasSignType`: y is an elliptic similitude of a form β whose Gram matrix in the finite
  frame x satisfies a given condition, with signs ε on the eigenvectors of y at each infinite place.
* `New.Variety.exists_hasSignType_mul_iff`: for signs η of product 1, moving the frame by a suitable
  finite adelic matrix U changes the signs by η, and these moves permute the orbits of marked
  triples.

Notions from other files:
* `Φ w`: the embedding of E into ℂ that the CM type chooses at the infinite place w.
* `𝔸f E`: the ring of finite adeles of E.

## Relation to the literature

Known; see `Lib.Adelic.TraceFormula.TraceComparison` for sources.
-/

open _root_.Equiv _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.ComplexOrder _root_.Algebra _root_.NumberField.InfinitePlace _root_.MulAction _root_.AdjoinRoot _root_.GRHReadable.Finset _root_.Finset _root_.Equiv.Finset _root_.GRHReadable.RingHom _root_.RingHom _root_.Algebra.RingHom _root_.Lagrange _root_.IsAlgClosed _root_.GRHReadable.Function _root_.Function

namespace New.Variety

variable {E n Z : Type} [Field E] [Fintype n] [DecidableEq n] {y : GL n E}

variable [CMType E]

/-- Let y be an elliptic similitude with multiplier ν₀ and characteristic polynomial P, and let η be
signs of total product 1. There are polynomials δ, c over E and g over the finite adeles with four
properties: δ is prime to P; δ has the signs η at the numbered roots of P; modulo P the product
X c is the constant ν for each ν that is r r̄ for all complex roots r of P; and modulo P the product
of ḡ(c) and g is δ, where ḡ has the conjugate coefficients. -/
lemma exists_coprime_sign_dvd_norm_sub {ν₀ : ℚ} {β : Matrix n n E}
    (h : IsEllipticSimilitude ν₀ y β) {η : InfinitePlace E → n → ℤˣ}
    (hη : ∏ w : InfinitePlace E, ∏ i : n, η w i = 1) :
    ∃ (δ c : E[X]) (g : (𝔸f E)[X]),
      IsCoprime y.val.charpoly δ ∧
      (∀ (w : InfinitePlace E) (i : n),
        0 < (η w i : ℂ) * (δ.map (Φ w)).eval (numberedRoots (Φ w) y.val.charpoly i)) ∧
      (∀ ν : ℚ, (∀ σ : E →+* ℂ, ∀ r ∈ (y.val.charpoly.map σ).roots, r * star r = ν) →
        y.val.charpoly ∣ X * c - C (ν : E)) ∧
      y.val.charpoly.map (algebraMap E (𝔸f E)) ∣
        (g.map (starRingEnd (𝔸f E))).comp (c.map (algebraMap E (𝔸f E))) * g -
          δ.map (algebraMap E (𝔸f E)) := by
  -- In the CM field `L = E[X]/(P)`, class field theory gives `x ∈ Lˣ` with the signs `η` and a
  -- finite idele `u` with `x u ū = 1`. Then `δ` represents `x` and `g` represents `u⁻¹`.
  let P : E[X] := y.val.charpoly
  have hP : Fact (Irreducible P) := ⟨h.irreducible_charpoly⟩
  have : IsCMField (AdjoinRoot P) := isCMField_adjoinRoot_of_forall_root_mul_star_eq h.root_mul_star
  let : CMType (AdjoinRoot P) := ⟨⟩ -- `Φ` comes from the default `PlaceEmbedding` instance
  have h_root_eval (w : InfinitePlace E) (i : n) : P.eval₂ (Φ w) (numberedRoots (Φ w) P i) = 0 := by
    simpa [charpoly_map, eval_map] using isRoot_numberedRoots hP.out.separable (Φ w) i
  -- the embeddings of `L` over `Φ w`, one for each root; they give distinct infinite places
  let φ (w : InfinitePlace E) (i : n) : AdjoinRoot P →+* ℂ := lift _ _ (h_root_eval w i)
  let s (v : InfinitePlace (AdjoinRoot P)) : ℤˣ := ∏ (w) (i) with .mk (φ w i) = v, η w i
  have hs : ∏ v, s v = 1 := by rw [prod_fiberwise, prod_product, hη]
  obtain ⟨x, u, h_pos, h_norm⟩ := Cohomology.exists_sign_principalIdele_mul_norm_eq_one hs
  obtain ⟨δ, hδ⟩ : ∃ δ : E[X], AdjoinRoot.mk P δ = x.val := mk_surjective _
  obtain ⟨c, hc⟩ : ∃ c : E[X], AdjoinRoot.mk P c = star (root P) := mk_surjective _
  obtain ⟨g, hg⟩ : ∃ g : (𝔸f E)[X], aeval (algebraMap _ (𝔸f (AdjoinRoot P)) (root P)) g = ↑u⁻¹ :=
    aeval_root_finAdele_surjective y.val.charpoly_monic _
  refine ⟨δ, c, g, ?_, fun w i ↦ ?_, fun ν h_circle ↦ ?_, ?_⟩
  · rw [hP.out.coprime_iff_not_dvd, ← mk_eq_zero, hδ]
    exact x.ne_zero
  · -- only `(w, i)` lies over the place of `φ w i`
    have hs_eq : s (.mk (φ w i)) = η w i :=
      prod_eq_single_of_mem (w, i) (by simp) fun p hp hp_ne ↦ absurd
        (eq_of_mk_lift_numberedRoots_eq h_root_eval w p.1 i p.2 (by simpa [φ] using hp)) hp_ne
    simpa [← hδ, φ, eval_map, hs_eq] using h_pos (φ w i)
  · rw [← mk_eq_mk, map_mul, hc]
    simpa using adjoinRoot_root_mul_star h_circle
  · -- in the adeles of `L` the difference is `ū⁻¹ u⁻¹ - x = 0`
    have h_idele : star (u⁻¹) * u⁻¹ = principalIdele x := by
      rw [star_inv, ← mul_inv, mul_comm, inv_eq_of_mul_eq_one_left h_norm]
    rw [← aeval_root_finAdele_eq_zero_iff y.val.charpoly_monic, map_sub, map_mul,
      aeval_root_finAdele_map_conj_comp hc, aeval_root_finAdele_map, hg, hδ, sub_eq_zero]
    exact congrArg Units.val h_idele

/-- For signs `η` of total product one and a polynomial `P` over `E` there is a polynomial `υ` over
the finite adeles of `E` such that, for every `y` with characteristic polynomial `P`, the matrix
`υ(y)` is a unit `U`, and for all `ν`, `ε`, `F` and `x` the pair `(y, x)` has type `εη`
(`New.Variety.HasSignType`: an elliptic similitude with multiplier `ν` of some form whose Gram
matrix in the frame lies in `F` and whose signs at infinity are given) iff `(y, U x)` has type
`ε`. -/
lemma exists_aeval_hasSignType_mul_iff (P : E[X]) {η : InfinitePlace E → n → ℤˣ}
    (hη : ∏ w : InfinitePlace E, ∏ i : n, η w i = 1) :
    ∃ υ : (𝔸f E)[X], ∀ y : GL n E, y.val.charpoly = P → ∃ U : GL n (𝔸f E),
      U.val = aeval (y.val.map (↑)) υ ∧
      ∀ (ν : ℚ) (ε : InfinitePlace E → n → ℤˣ) (F : Set (Matrix n n (𝔸f E))) (x : GL n (𝔸f E)),
        HasSignType (ε * η) ν y F x ↔ HasSignType ε ν y F (U * x) := by
  -- With `δ`, `c`, `g` as in `exists_coprime_sign_dvd_norm_sub` take `υ = g`: the map
  -- `β ↦ β δ(y)` takes the forms for `(y, U x)` and `ε` to those for `(y, x)` and `ε η`.
  by_cases! h_none : ∀ (z : GL n E) (ν₀ : ℚ) (β₀ : Matrix n n E),
      z.val.charpoly = P → ¬IsEllipticSimilitude ν₀ z β₀
  · -- no type occurs for `P`, so `1` will do
    exact ⟨1, fun y hy ↦ ⟨1, by simp, fun ν ε F x ↦ by simp [HasSignType, h_none y ν _ hy]⟩⟩
  obtain ⟨z, ν₀, β₀, rfl, hz⟩ := h_none
  obtain ⟨δ, c, g, h_coprime, h_sign, hc, hg⟩ := exists_coprime_sign_dvd_norm_sub hz hη
  refine ⟨g, fun y hy ↦ ?_⟩
  rw [← hy] at h_coprime h_sign hc hg
  have h_unit : IsUnit (aeval y.val δ) := isUnit_aeval_iff_isCoprime.mpr h_coprime
  obtain ⟨U, hU⟩ : IsUnit (aeval (y.val.map (algebraMap E (𝔸f E))) g) := by
    -- `ḡ(c(y)) g(y) = δ(y)` is a unit
    apply isUnit_of_mul_isUnit_right
    rw [aeval_conj_comp_mul_aeval_eq hg]
    exact h_unit.map (algebraMap E (𝔸f E)).mapMatrix
  -- compare the form `β` for `(y, U x)` with the form `β δ(y)` for `(y, x)`
  refine ⟨U, hU, fun ν ε F x ↦ (h_unit.unit.mulRight.exists_congr fun β ↦ ?_).symm⟩
  have h_ell : IsEllipticSimilitude ν y (β * aeval y.val δ) ↔ IsEllipticSimilitude ν y β :=
    isEllipticSimilitude_mul_aeval_iff h_unit
  rw [Units.mulRight_apply, h_unit.unit_spec, h_ell]
  refine and_congr_right fun h ↦ and_congr ?_
    (forall_congr' fun w ↦ posDef_mul_interpolate_iff h w (h_sign w) (ε w))
  -- the Gram matrix of `β` in the frame `U x` is that of `β δ(y)` in the frame `x`
  have h_frame : (U * x).valᴴ * β.map (algebraMap E (𝔸f E)) * (U * x).val =
      x.valᴴ * (β * aeval y.val δ).map (algebraMap E (𝔸f E)) * x.val := by
    rw [Units.val_mul, gram_mul, hU, gram_aeval_eq_map_mul_aeval h (hc ν h.root_mul_star) hg]
  rw [h_frame]

/-- Change of signs. Let η assign a sign to each mark μ, infinite place w and index i, with product
1 for each μ. A marked triple (q, y, μ) is a coset q ∈ GL_n(𝔸_f)/`K`, y ∈ GL_n(E) and a mark μ;
GL_n(E) acts by left translation on q and by conjugation on y. There is a permutation e of the
orbits such that for every y ∈ GL_n(E) and mark μ some U ∈ GL_n(𝔸_f) satisfies: (a) for all ν, ε, F
and x, the pair (y, x) has type εη_μ iff (y, Ux) has type ε (`New.Variety.HasSignType`: for some β,
y is an elliptic similitude of β with multiplier ν, F holds for xᴴβx, and signs ε hold at infinity);
(b) U commutes with the image of every z ∈ GL_n(E) that commutes with y; (c) e sends the orbit of
(q, y, μ) to the orbit of (Uq, y, μ). -/
lemma exists_hasSignType_mul_iff (η : Z → InfinitePlace E → n → ℤˣ)
    (hη : ∀ μ : Z, ∏ w : InfinitePlace E, ∏ i : n, η μ w i = 1) (K : Subgroup (GL n (𝔸f E))) :
    ∃ e : Perm (orbitRel.Quotient (GL n E) (MarkedTriple K Z)), ∀ (y : GL n E) (μ : Z),
      ∃ U : GL n (𝔸f E),
      (∀ (ν : ℚ) (ε : InfinitePlace E → n → ℤˣ) (F : Set (Matrix n n (𝔸f E))) (x : GL n (𝔸f E)),
        HasSignType (ε * η μ) ν y F x ↔ HasSignType ε ν y F (U * x)) ∧
      (∀ z : GL n E, Commute y z → Commute (toFinGL z) U) ∧
      ∀ q : GL n (𝔸f E) ⧸ K, e ⟦(q, y, μ)⟧ = ⟦(U • q, y, μ)⟧ := by
  -- For each polynomial `P` and each `μ` one polynomial `υ` gives `U = υ(y)` for all `y` with
  -- characteristic polynomial `P`.
  choose υ U hU h_typ using fun (P : E[X]) (μ : Z) ↦ exists_aeval_hasSignType_mul_iff P (hη μ)
  let V (μ : Z) (y : GL n E) : GL n (𝔸f E) := U y.val.charpoly μ y rfl
  -- so `U` is compatible with conjugation by rational matrices
  have h_conj (z y : GL n E) (μ : Z) : SemiconjBy (toFinGL z) (V μ y) (V μ (z * y * z⁻¹)) := by
    have h_semiconj : SemiconjBy (toFinGL z) (toFinGL y) (toFinGL (z * y * z⁻¹)) :=
      (SemiconjBy.conj_mk z y).map toFinGL
    -- `V μ y` and `V μ (z * y * z⁻¹)` are values of one polynomial
    have h_charpoly : (z * y * z⁻¹).val.charpoly = y.val.charpoly := by simp
    refine .units_of_val ?_
    simp only [V, hU, h_charpoly]
    exact aeval_semiconj h_semiconj.units_val (υ y.val.charpoly μ)
  -- hence `(q, y, μ) ↦ (U • q, y, μ)` is equivariant and passes to the orbits
  let σ : Perm (MarkedTriple K Z) := prodCongrLeft fun (y, μ) ↦ toPerm (V μ y)
  have h_equiv (z : GL n E) : ∀ p : MarkedTriple K Z, σ (z • p) = z • σ p := fun (q, y, μ) ↦ by
    change (V μ (z * y * z⁻¹) • toFinGL z • q, z * y * z⁻¹, μ) =
      (toFinGL z • V μ y • q, z * y * z⁻¹, μ)
    rw [← mul_smul, ← mul_smul, (h_conj z y μ).eq]
  have h_orbit (p q) : orbitRel (GL n E) _ p q ↔ orbitRel (GL n E) _ (σ p) (σ q) := by
    simp only [orbitRel_apply, MulAction.mem_orbit_iff, ← h_equiv, σ.apply_eq_iff_eq]
  refine ⟨Quotient.congr σ h_orbit,
    fun y μ ↦ ⟨V μ y, h_typ y.val.charpoly μ y rfl, fun z h_comm ↦ ?_, fun q ↦ rfl⟩⟩
  -- commutation is `h_conj` for a `z` with `z * y * z⁻¹ = y`
  simpa [← h_comm.eq, Commute] using h_conj z y μ

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.Theorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instLinearOrderIdealOFlat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.InvertsPrime end GRHReadable.New.Variety.InvertsPrime
namespace GRHReadable.New.Variety.TestCohomology end GRHReadable.New.Variety.TestCohomology
namespace GRHReadable.New.Variety.projLine end GRHReadable.New.Variety.projLine
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Proper base change over AIC valuation rings and its consequences for ℤ/ℓ-cohomology

Spaces are functors on rings. A space is proper over `A` (`New.Variety.IsProperOver`) if its
diagonal is cut out by ideals and a valuative criterion holds with one universal point.
`New.Variety.TestOver` A is the category of A-algebras that are test rings (absolutely integrally
closed reduced rings where any two elements are comparable for divisibility after splitting by an
idempotent; `testIncl` includes them in rings), `New.Variety.H` N F n is Extⁿ(N, F) among functors
to abelian groups, and the coefficients are ℤ/ℓ for a prime ℓ invertible in the base. The file
proves proper base change over an absolutely integrally closed local domain that is a valuation ring
and derives three consequences: injectivity of restriction to the residue fibre, invariance of
cohomology under extension of algebraically closed fields, and openness of zero sets of classes.
These results then give detection at points for coefficients that are ℤ/ℓ on the zero locus of a
family of ideals, in the form used to prove that Leray–Hirsch maps are bijective.

## Main definitions and results

* `New.Variety.IsProperOver.proper_base_change`: for `Y` proper over an absolutely integrally closed
  valuation ring `A` in which `ℓ` is invertible, the closed fibre of `Y` has the cohomology of `Y`.
* `New.Variety.IsProperOver.injective_map_residue`: over an absolutely integrally closed local
  domain that is a valuation ring, a class is determined by its restriction to the fibre over the
  residue field.
* `New.Variety.IsProperOver.isTestCohomEquiv_field_extension`: cohomology does not change under an
  extension `S → T` of algebraically closed fields over `R`.
* `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero`: over a test ring, the primes at which a
  class vanishes form an open set, and a class that vanishes at every prime is zero.
* `New.Variety.IsDetectedAtPoints`: the property of a coefficient F that classes over a test are
  detected at the residue fields of its primes (zero sets are open, and a class that vanishes at
  every prime is zero), and that extending a field test changes nothing; a structure with one field
  for each of these two properties.
* `New.Variety.IdealFamily.isDetectedAtPoints_of_proper`: for X proper over ℤ and I a family of
  ideals on X × Spec A, a coefficient that is ℤ/ℓ on the locus I = 0, this locus being dense, has
  that property. Idea: the locus W = {I = 0} is proper over A, and over a test c the cohomology with
  coefficients F is that of W_c with coefficients ℤ/ℓ.

Notions from other files:
* `New.Variety.IsAbsIntegrallyClosedLocal`: A is an absolutely integrally closed local domain: a
  local domain in which every monic polynomial of positive degree has a root.
* `New.Variety.IsCohomEquiv`: α : N' → N induces bijections Extⁿ(N, F) → Extⁿ(N', F) for all n.
* `New.Variety.locConstCoeff` Λ: the coefficient on test rings given by the locally constant
  functions Spec B → Λ.
* `New.Variety.IsTestCohomEquiv` Λ u: the map u of functors on rings, restricted to test rings,
  induces such bijections for the coefficient `locConstCoeff Λ`.
* `New.Variety.reprBy`: the functor h_A = Hom(A, −) represented by A.
* `New.Variety.IsCohomDense`: U ⊆ Y is dense for F if for every point h_A → Y the inclusion of the
  preimage of U in h_A is such an equivalence.
* `New.Variety.IdealFamily`: For a functor ι from C to commutative rings, ideals I_c of ι(c) such
  that I_b is generated by the image of I_a for every morphism a → b.
* `New.Variety.zeroPoints`: For s: X → h_R and a subset I of R, the subfunctor of points x ∈ X(B)
  whose structure map R → B sends I to 0; `New.Variety.unitPoints`: those whose structure map sends
  every element of I to a unit.

## Relation to the literature

Known result: Proper base change and invariance under extension of algebraically closed fields. Here
the coefficients are constant F_ℓ, the base is an absolutely integrally closed valuation ring, and
properness of a functor (`New.Variety.IsProperOver`) means a closed diagonal and a valuative
criterion. The proof reduces to spaces of places of a field and then uses Zorn's lemma on subrings
with a Mayer–Vietoris splitting, together with Kummer theory. Source: Artin, SGA 4 Exp. XII 5.1,
5.4, 5.5 (1973); Stacks Project Tag 095S; reduction to spaces of places as in Scholze, Étale
cohomology of diamonds (2017), Thm 19.2 and Lemma 19.4, after Huber, Math. Ann. 295 (1993).
-/

noncomputable section

/-!
## Proper base change over absolutely integrally closed valuation rings

Proper base change for ℤ/ℓ-cohomology on test rings. The proof works on spaces of places:
* `ResiduePlace.ValuativeLift s ξ`: for a point `ξ ∈ Y(P)`, with `P` absolutely flat with
  algebraically closed residue fields, a lift of `ξ` to the product of the valuation rings of all
  places of `P`.
* `ResiduePlace.placeSpace z`, `ResiduePlace.placeSpaceMap z`: its space of places, mapping to `Y`;
  `placeGraph x` is the ring of pairs `(t, c)` such that the place `x` gives `t ∈ P` the value `c`.
* `ResiduePlace.killingPlaces z q`: the places that give every element of the ideal `q` the value
  `0`; for `q` maximal, `ResiduePlace.placesFiniteOn z J B` are those among them that are finite
  on the subring `B` of the residue field at `q` and whose structure map kills the ideal `J`.
* `IsAcyclicOver σ Λ`: for `σ : T → h_B` on test rings, the locally constant functions on the
  spectrum of `B` give `H⁰(T, Λ)`, and `Hⁿ(T, Λ) = 0` for `n > 0`.
-/

namespace New.Variety

/-!
## Cohomology under extension of algebraically closed fields and open zero sets

Consequences of proper base change (`New.Variety.IsProperOver.proper_base_change`) for a functor `W`
proper over `R` (`New.Variety.IsProperOver`), with coefficients `ℤ/ℓ` for a prime `ℓ` invertible in
`R`: over an absolutely integrally closed valuation ring a class is determined by the closed fibre,
cohomology does not change under an extension of algebraically closed fields, and over a test ring
the primes at which a class vanishes form an open set.

Here `New.Variety.baseChangeOf s a` is the base change `W_S` along `a : R ⟶ S`,
`New.Variety.baseChangeTransition` is the map `W_T ⟶ W_S` given by a map `S ⟶ T` over `R`, and
`New.Variety.TestCohomology.map` is pull-back of classes.
-/

section FieldExtension

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.RingHom _root_.RingHom _root_.CommRingCat _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Variety.TestCohomology _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.IsLocalRing _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.PrimeSpectrum _root_.IsLocalRing.PrimeSpectrum _root_.GRHReadable.Set _root_.Set

variable {ℓ n : ℕ} {W : CommRingCat ⥤ Type 1} [ThePrime ℓ] {R S T : CommRingCat} {s : W ⟶ reprBy R}

/-- Invariance under extension of algebraically closed fields. Let `W` be a functor on rings that is
proper over `R` (`hs`: closed diagonal and a valuative criterion over valuation rings of
algebraically closed fields), and `ℓ` a prime invertible in `R` (`hℓ`). Let `S`, `T` be fields that
are absolutely integrally closed, that is, algebraically closed, with ring maps `a : R ⟶ S`,
`b : R ⟶ T` and `φ : S ⟶ T` over `R` (`h_comp`). Then the map `W_T → W_S` of base changes induced by
`φ` is an isomorphism on cohomology with coefficients `ℤ/ℓ` in every degree, where cohomology of
functors on rings is computed on test rings with locally constant coefficients. -/
lemma IsProperOver.isTestCohomEquiv_field_extension (hs : IsProperOver s) (hℓ : IsUnit (ℓ : R))
    {a : R ⟶ S} {b : R ⟶ T} {φ : S ⟶ T} (h_comp : a ≫ φ = b) (hS : IsField S) (hT : IsField T)
    (hS_aic : IsAbsIntegrallyClosed S) (hT_aic : IsAbsIntegrallyClosed T) :
    IsTestCohomEquiv ⟨ZMod ℓ⟩ (baseChangeTransition s φ h_comp) := by
  -- Classes on `W_T`, and their vanishing, come from the finitely generated `S`-subalgebras `A t`
  -- of `T`, and these have `S`-points `β t` by the Nullstellensatz.
  subst h_comp
  intro n
  algebraize [φ.hom]
  let hS_field : Field S := hS.toField
  let hT_field : Field T := hT.toField
  have hS_closed : IsAlgClosed S := hS_aic.isAlgClosed
  have hT_closed : IsAlgClosed T := hT_aic.isAlgClosed
  let A (t : Finset T) : Subalgebra S T := adjoin S t
  let α (t : Finset T) : S ⟶ of (A t) := ofHom (algebraMap S (A t))
  have (t : Finset T) : Algebra.FiniteType S (A t) := .adjoin_of_finite t.finite_toSet
  have β (t : Finset T) : A t →ₐ[S] S := (nullstellensatz_exists_le_ker bot_ne_top).choose
  -- The maps `W_T ⟶ W_(A t) ⟶ W_S`, and the section `W_S ⟶ W_(A t)` given by the point `β t`;
  -- `fib b` is `W_B`.
  let fib {B : CommRingCat} (b : R ⟶ B) : CommRingCat ⥤ Type 1 := Variety.baseChangeOf s b
  let inc (t : Finset T) : fib (a ≫ φ) ⟶ fib (a ≫ α t) :=
    baseChangeTransition s (ofHom (A t).val.toRingHom) rfl
  let prj (t : Finset T) : fib (a ≫ α t) ⟶ fib a := baseChangeTransition s (α t) rfl
  have h_section (t : Finset T) : (a ≫ α t) ≫ ofHom (β t).toRingHom = a :=
    congr(a ≫ ofHom $((β t).comp_algebraMap))
  let sec (t : Finset T) : fib a ⟶ fib (a ≫ α t) :=
    baseChangeTransition s (ofHom (β t).toRingHom) (h_section t)
  -- Continuity: the cohomology of `W_T` is the filtered colimit of that of the `W_(A t)`: a class
  -- on `W_(A t)` that dies on `W_T` dies at a later stage, and each class comes from some stage.
  obtain ⟨h_dies, h_comes⟩ :=
    (hs.isCohomContinuous (Λ := ⟨ZMod ℓ⟩)).isFilteredColimit_adjoin s T a n
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · -- A class that dies on `W_T` dies on some `W_(A t)`; pull back along the section.
    obtain ⟨t, f, ht⟩ := h_dies ∅ (map _ (prj ∅) n x) ((map_comp _ (prj ∅) x).symm.trans hx)
    rw [← TestCohomology.map_id_apply x]
    refine map_eq_zero_of_factors (w := sec t) ?_ ((map_comp ..).trans ht)
    ext
    exact baseChangeOf.ext rfl fun c ↦ congrArg _ ((β t).commutes c)
  · -- A class on `W_T` comes from some `x` on `W_(A t)`. Take a valuation ring `V ⊇ A t` of `T`
    -- whose maximal ideal contains the kernel of `β t`.
    obtain ⟨t, x, rfl⟩ : ∃ t x, map ⟨ZMod ℓ⟩ (inc t) n x = y := h_comes y
    obtain ⟨V, hV, h_ker⟩ : ∃ V : ValuationSubring T, (A t).toSubring ≤ V.toSubring ∧
        (A t).toSubring.subtype '' RingHom.ker (β t) ⊆ V.nonunits :=
      image_subset_nonunits_valuationSubring _ (RingHom.ker_ne_top (β t))
    let i : of (A t) ⟶ of V := ofHom (Subring.inclusion hV)
    let toA : fib (a ≫ α t ≫ i) ⟶ fib (a ≫ α t) := baseChangeTransition s i rfl
    let toS : fib (a ≫ α t ≫ i) ⟶ fib a := baseChangeTransition s (α t ≫ i) rfl
    -- As `c - β t c` lies in that kernel, `A t → V` and `A t → S → V` agree in the residue field of
    -- `V`. So `x` and its pull-back along the section have the same image on the fibre over that
    -- field, hence on `W_V` by `injective_map_residue`.
    have h_agree : map ⟨ZMod ℓ⟩ toS n (map _ (sec t) n x) = map _ toA n x := by
      apply hs.injective_map_residue hℓ
      simp only [← map_comp]
      congr 2
      ext
      refine baseChangeOf.ext rfl fun c ↦
        congrArg _ (Ideal.Quotient.eq.mpr (V.coe_mem_nonunits_iff.mp ?_))
      exact h_ker ⟨_, (RingHom.sub_mem_ker_iff _).mpr ((β t).commutes _), rfl⟩
    -- Pull this equality back to the generic fibre `W_T` of `W_V`.
    let gen : fib (a ≫ φ) ⟶ fib (a ≫ α t ≫ i) := baseChangeTransition s (ofHom V.subtype) rfl
    refine ⟨map _ (sec t) n x, ?_⟩
    calc _ = map _ gen n (map _ toS n (map _ (sec t) n x)) := map_comp gen toS _
      _ = map _ gen n (map _ toA n x) := congrArg _ h_agree
      _ = map _ (inc t) n x := (map_comp gen toA x).symm

/-- Let `W` be proper over `R` (`hs`), `ℓ` a prime invertible in `R` (`hℓ`), `T` a test ring
(absolutely integrally closed and reduced, with any two elements comparable for divisibility after
a splitting by an idempotent) with a ring map `a : R ⟶ T`, and `x` a class in
`Hⁿ(W_T, ℤ/ℓ)`. Let `z` be the set of primes `P` of `T` such that `x` restricts to zero on the
base change to the residue field `κ(P)`. Then `z` is open in `Spec T`, and if `z` is all of
`Spec T`, then `x = 0`. -/
lemma IsProperOver.isOpen_zero_set_and_eq_zero (hs : IsProperOver s) (hℓ : IsUnit (ℓ : R))
    (T : TestRing) {a : R ⟶ of T.obj}
    {x : H (freeAb.obj (testIncl ⋙ baseChangeOf s a)) (locConstCoeff ⟨ZMod ℓ⟩) n} :
    let z := {P : PrimeSpectrum T.obj | TestCohomology.map ⟨ZMod ℓ⟩
      (baseChangeTransition s (ofHom (algebraMap T.obj P.asIdeal.ResidueField)) (a := a) rfl) n
        x = 0}
    IsOpen z ∧ (z = univ → x = 0) := by
  -- The `b` such that `x` vanishes where `b` is invertible form an ideal `J` of `T`, and `z` is the
  -- complement of the zero locus of `J`.
  intro z
  let J : Ideal T.obj := unitVanishingIdeal T a x
  have hz : z = (zeroLocus J)ᶜ := by
    ext P
    rw [mem_compl_iff, mem_zeroLocus, not_subset]
    constructor
    · intro hP
      obtain ⟨b, hbP, hb⟩ :=
        exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero hs hℓ P hP
      exact ⟨b, hb, hbP⟩
    · -- If `b ∉ P` then `b` is a unit in the residue field, so at every point of the fibre.
      rintro ⟨b, hb, hbP⟩
      have hb_unit : IsUnit (algebraMap T.obj P.asIdeal.ResidueField b) :=
        Ne.isUnit (algebraMap_residueField_eq_zero.not.mpr hbP)
      refine map_eq_zero_of_factors (lift_ι _ ?_) hb
      rintro _ _ ⟨y, rfl⟩ _ rfl
      -- the point `y` comes with a ring map out of the residue field, which keeps `b` a unit
      exact hb_unit.map y.val.snd.down.hom
  refine ⟨by simpa only [hz] using (isClosed_zeroLocus _).isOpen_compl, fun h_univ ↦ ?_⟩
  -- If `x` vanishes at every prime, the zero locus of `J` is empty, so `1 ∈ J`; and `1` is a
  -- unit at every point.
  have h_empty : zeroLocus (J : Set T.obj) = ∅ := compl_univ_iff.mp (hz.symm.trans h_univ)
  have h_one : map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {1}).ι n x = 0 :=
    (eq_top_iff_one J).mp (zeroLocus_empty_iff_eq_top.mp h_empty)
  rw [← TestCohomology.map_id_apply x]
  exact map_eq_zero_of_factors (lift_ι (𝟙 _) fun _ _ ↦ by simp [unitPoints]) h_one

end FieldExtension

/-! ## Powers of the projective line; proper base change for coefficients on a zero locus -/

section ProperBaseChange

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CommRingCat _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Variety.projLine _root_.GRHReadable.Ideal _root_.Ideal _root_.AddEquiv _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory.Functor _root_.GRHReadable.New.Variety.InvertsPrime

variable {ℓ : ℕ} {A : Type} [CommRing A] {X : CommRingCat ⥤ Type 1} {D : Type _} [Category D]
  (g : D ⥤ TestOver A) (I : IdealFamily (elementsProj (X ⊗ reprBy (CommRingCat.of A))))
  (c : TestOver A)

/-- Proper base change for a coefficient that is `ℤ/ℓ` on the zero locus of a family of ideals.
`InvertsPrime A ℓ`: `A` is an absolutely integrally closed local domain in which the prime `ℓ` is
invertible. Let `X` be proper over `ℤ` (`hX`), and `I` a family of ideals on the points of
`X × Spec A`, pulled back by `I.pullToTests` to pairs `(B, x)` of a test `B` over `A` (an
`A`-algebra whose ring is a test ring) and `x ∈ X(B)`. Let `F` be a functor from these pairs to
abelian groups, and `β` a map to `F` from the locally constant functions `Spec B → ℤ/ℓ` that is
bijective where `I = 0` (`hβ`). If the locus `I = 0` is dense for `F` (`h_dense`: over every
representable point its inclusion is an equivalence for `F`), then `F` is detected at points: for
every test `c` over `A`, a class in `Extⁿ(ℤ[Hom(c, testOfPoint –)], F)` that restricts to zero over
every residue field of `c` is zero. -/
lemma IdealFamily.isDetectedAtPoints_of_proper [InvertsPrime A ℓ]
    {p : X ⟶ reprBy (CommRingCat.of ℤ)} (hX : IsProperOver p)
    {F : (ringOf (𝟭 (TestOver A)) ⋙ X).Elements ⥤ AddCommGrpCat}
    (β : locConstAlong (testOfPoint A X) ⟶ F)
    (hβ : ∀ a : (ringOf (𝟭 (TestOver A)) ⋙ X).Elements, I.pullToTests.ideal a = ⊥ → Bijective (β a))
    (h_dense : IsCohomDense F I.pullToTests.botLocus) :
    IsDetectedAtPoints (testOfPoint A X) F := by
  -- The locus `W = {I = 0}` in `X_A` is proper over `A`. For a test `c` over `A`, the cohomology of
  -- `h_c` with coefficients `F` is that of `W_c` with coefficients `ℤ/ℓ`, naturally in `c`; both
  -- claims then come from `IsProperOver.isOpen_zero_set_and_eq_zero` and
  -- `IsProperOver.isTestCohomEquiv_field_extension`.
  let W : Subfunctor (baseChangeOf p (zIsInitial.to (of A))) := botLocusBaseChange I p
  let s : W.toFunctor ⟶ reprBy (of A) := W.ι ≫ fibreProd.snd p (reprMap (zIsInitial.to (of A)))
  have hs : IsProperOver s := isProperOver_botLocusBaseChange I hX
  -- `κ` compares `ℤ/ℓ` on all tests with `F` through `β`; `Wc c = W_c`, and `U c` is the part of
  -- `h_c` where `I = 0`.
  let κ : Comparison (locConstCoeff ⟨ZMod ℓ⟩) F := ⟨testOfPoint A X ⋙ TestOver.toTest A, β⟩
  let Wc (c : TestOver A) : CommRingCat ⥤ Type 1 := baseChangeOf s (ofHom (algebraMap A c.obj))
  let U (c : TestOver A) : Subfunctor (testOfPoint A X ⋙ reprBy c) :=
    I.pullToTests.botLocus.preimage (toUnit (testOfPoint A X ⋙ reprBy c))
  -- A map `c ⟶ d` with a point of `X(d)` where `I = 0` is a point of `W_c`.
  let u (c : TestOver A) : (U c).toFunctor ⟶ κ.functor ⋙ testIncl ⋙ Wc c :=
    { app d := ↾fun x ↦
        ⟨(⟨⟨(d.2, ⟨ofHom (algebraMap A d.1.1)⟩), congr(⟨$(zIsInitial.hom_ext ..)⟩)⟩, x.2⟩,
          ⟨ofHom x.1.1.1.1.1⟩), congr(⟨ofHom $(x.1.1.1.1.comp_algebraMap.symm)⟩)⟩
      naturality _ _ f := .symm congr(↾fun _ ↦ ⟨(⟨$(baseChangeOf.ext f.2 f.1.1.1.2), _⟩, _), _⟩) }
  -- `u c` is bijective on cohomology, because `β` is bijective where `I = 0`.
  have hu (c : TestOver A) : κ.IsBijective (freeAbMap (u c)) := by
    -- A point of `W_c(T)` is `x ∈ X(T)`, an `A`-algebra structure `α` on `T` with `I = 0` at
    -- `(x, α)`, and an `A`-algebra map `γ : c → T`; this point is its own universal point.
    refine Comparison.HasUniversalPoints.isBijective fun T ⟨⟨⟨⟨⟨x, ⟨α⟩⟩, _⟩, hI⟩, ⟨γ⟩⟩, hγ⟩ ↦ ?_
    let hT_algebra : Algebra A T.obj := α.hom.toAlgebra
    let B : (ringOf (𝟭 (TestOver A)) ⋙ X).Elements :=
      Functor.elementsMk _ ⟨.of A T.obj, T.property⟩ x
    let γA : c ⟶ B.1 := ⟨CommAlgCat.ofHom ⟨γ.hom, fun a ↦ congr($(hγ.symm).1.1 a)⟩⟩
    refine ⟨B, ⟨⟨γA⟩, hI⟩, 𝟙 T, ((baseChangeOf ..).map_id_apply ..).symm, fun D z f hf ↦ ?_,
      .comp (hβ B hI) bijective_id⟩
    -- The components of `hf` say that `f` is `A`-linear, sends `x` to the point of `D`, and
    -- carries `γ` to `z`.
    let fA : B.1 ⟶ D.1 := ⟨CommAlgCat.ofHom ⟨f.1.hom, fun a ↦ congr($hf.1.1.1.1.2.1.1 a).symm⟩⟩
    refine ⟨⟨fA, congr($hf.1.1.1.1.1).symm⟩, ⟨?_, rfl⟩, ?_⟩
    · exact congr(⟨⟨⟨CommAlgCat.ofHom ⟨$(hf.symm).1.2.1.1, _⟩⟩⟩, _⟩)
    · -- Uniqueness: a map `y` with `κ.functor.map y = f` is `fA`.
      rintro y ⟨-, rfl⟩
      rfl
  -- `I = 0` is dense for `F`, so `h_c` and `U c` have the same cohomology, which by `hu` is that of
  -- `W_c`.
  let e {c : TestOver A} {n : ℕ} :
      H (freeAb.obj (testOfPoint A X ⋙ reprBy c)) F n ≃+
        H (freeAb.obj (testIncl ⋙ Wc c)) (locConstCoeff ⟨ZMod ℓ⟩) n :=
    (ofBijective _ ((h_dense.preimage _).isCohomEquiv n)).trans (ofBijective _ (hu c n)).symm
  -- `e` is natural in `c`.
  have he {c k : TestOver A} (φ : c ⟶ k) (n : ℕ)
      (x : H (freeAb.obj (testOfPoint A X ⋙ reprBy c)) F n) :
      TestCohomology.map _
          (baseChangeTransition s ((ringOf (𝟭 _)).map φ) (hom_ext φ.1.1.comp_algebraMap)) n (e x) =
        e (H.map F (freeAb.map ((testOfPoint A X).whiskerLeft (reprMap φ))) n x) := by
    refine (hu k n).injective (.trans (κ.map_pull_eq_pull_map (a := freeAbMap (u c))
      (a' := freeAb.map (Subfunctor.fromPreimage _ (Functor.whiskerLeft _ (reprMap φ))))
      (by exact freeAb.hom_ext fun _ _ ↦ rfl) n _).symm ?_)
    -- `κ.pull (u d)` undoes the second half of `e`, so both sides pull `x` back along one map
    have h_pull_e {d : TestOver A} (y : H (freeAb.obj (testOfPoint A X ⋙ reprBy d)) F n) :
        κ.pull (freeAbMap (u d)) n (e y) = H.map F (freeAb.map (U d).ι) n y :=
      (ofBijective _ (hu d n)).apply_symm_apply _
    refine (congrArg _ (h_pull_e x)).trans (Eq.trans ?_ (h_pull_e _).symm)
    rw [H.map_map, H.map_map]
    rfl
  refine ⟨fun c n x ↦ ?_, fun V k φ hV hk n ↦ ?_⟩
  · -- `using!`: the residue map of `residueTest c P` and the algebra map to the residue field at
    -- `P` agree only after unfolding definitions.
    simpa only [← e.map_eq_zero_iff, ← he] using!
      hs.isOpen_zero_set_and_eq_zero isUnit_prime ⟨of _, c.property⟩
  · exact (Comparison.bijective_iff_of_comm_sq (he φ n) e.bijective e.bijective).mpr
      (hs.isTestCohomEquiv_field_extension isUnit_prime _ hV hk V.property.toIsAbsIntegrallyClosed
        k.property.toIsAbsIntegrallyClosed n)

end ProperBaseChange

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.TiltedLineFormula
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Leray–Hirsch bases and the projective line formula for the tilted theory

The first part works over the tests `New.Variety.TestOver A` with coefficients killed by `ℓ`. Here
`A` is an absolutely integrally closed local domain in which the prime `ℓ` is invertible (the
instance `New.Variety.InvertsPrime A ℓ`). The projective line formula
(`New.Variety.TorsionCoeff.HasLineFormula`) says that the classes 1 and η identify Ext(S,
F) ⊕ Ext(S, F) with Ext(S, F) taken over the category of points of ℙ¹; here η is
`New.Variety.TorsionCoeff.cupClass`, the product with `New.Variety.etaClass` at the tautological
point of ℙ¹.

## Main definitions and results

* `New.Variety.isLerayHirschBasis_of_forall_isField`: bijectivity passes from the fields under a
  test to the test, given `New.Variety.IsDetectedAtPoints` (zero sets of classes are open;
  invariance under field extension).
* `New.Variety.exists_isLerayHirschBasis_of_isCohomDense`: a basis exists on the special fibre
  `New.Variety.IdealFamily.ofMaximalIdeal`.
* `New.Variety.isDetectedAtPoints_projLine`: the locally constant `ℤ/ℓ`-valued functions on pairs
  (test over `A`, point of ℙ¹) satisfy `New.Variety.IsDetectedAtPoints`.
* `New.Variety.exists_isTodaCancellation`: from a square `δ' ≫ i = i ≫ δ` with `i` a monomorphism,
  the product η of the classes of two short exact sequences is cancelled
  (`New.Variety.IsTodaCancellation`): after an exact functor that makes the cokernel of `i` acyclic,
  the product with a class ω is onto, and the pull-back of η m along `j` determines the pull-back of
  m along `ε`.
* `New.Variety.isLerayHirschBasis_lineBasis_of_injective`: two conditions on the product with η that
  give the formula at S.
* `New.Variety.hasLineFormula_tiltTheory`: the formula, from the cover of the perfect ℙ¹ by two
  discs.

Notions from other files:
* `New.Variety.TestOver`: The category of tests over A: the full subcategory of commutative
  A-algebras whose underlying rings are test rings.
* `New.Variety.lerayHirsch`: For classes θ_i in Ext^{d_i}(ΦG, F), the Leray–Hirsch map w ↦ Σ
  θ_i∘Φ(w_i) from finitely supported families in total Ext(S, G) to total Ext(ΦS, F);
  `New.Variety.IsLerayHirschBasis` says that it is bijective.
* `New.Variety.H`: The group Ext^n(N,F) in the category of functors from C to abelian groups.
* `New.Variety.projLine`: The projective line as a functor on rings: B goes to the set of points
  (1 + uv : v) with u, v in B, that is, pairs (u, v) modulo `New.Variety.projLineSetoid`.
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to ℤ[Y], whose value at A is the
  free abelian group on Y(A).

## Relation to the literature

Known result: Künneth formula over a field for mod-ℓ étale cohomology, in Leray–Hirsch form. It is
proved here only over the special fibre of an absolutely integrally closed local domain. It states
that a basis of the cohomology over the residue field that contains a given non-zero class stays a
basis over every test ring of the special fibre. Source: SGA 4 XVII 5.4.3; Milne, Étale Cohomology
VI.8.

See also `Lib.Cohomology.ProjectiveLine.ConstantLineFormula`.
-/

/-! ## Leray–Hirsch bases over the special fibre and at points of tests -/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.IsLocalRing _root_.GRHReadable.New.Variety.TotalH _root_.CategoryTheory.ObjectProperty _root_.Finsupp _root_.CommAlgCat _root_.GRHReadable.Ideal _root_.Ideal _root_.CategoryTheory.NatIso
open _root_.Function hiding comp
open _root_.GRHReadable.Function

variable {D : Type 1} [Category D] {ℓ : ℕ} {A : Type} [CommRing A] {g : D ⥤ TestOver A}

/-! ## Tests over A: covering points and the projective line -/

/-- If `A` is an absolutely integrally closed local ring in which the prime `ℓ` is invertible
(`InvertsPrime A ℓ`), the locally constant `ℤ/ℓ`-valued functions on pairs (test over `A`, point
of the projective line) satisfy `New.Variety.IsDetectedAtPoints`: zero sets of classes are open,
a class that vanishes at every prime is zero, and maps of fields induce bijections. -/
lemma isDetectedAtPoints_projLine [InvertsPrime A ℓ] :
    IsDetectedAtPoints (testOfPoint A projLine) (locConstAlong (testOfPoint A projLine)) := by
  -- The line is the product of lines indexed by `Unit`, which is proper over ℤ through `p`.
  obtain ⟨p, h_prod⟩ : ∃ p : projLinePow Unit ⟶ reprBy (CommRingCat.of ℤ), IsProperOver p :=
    ⟨_, isProperOver_projLinePow Unit⟩
  let iso : projLinePow Unit ≅ projLine := ofComponents fun R ↦ (Equiv.funUnique Unit _).toIso
  -- Properness passes along the isomorphism, seen as a pull-back square over the identity.
  have h_square : IsPullback iso.inv iso.inv (𝟙 (projLinePow Unit)) (𝟙 (projLinePow Unit)) :=
    .of_vert_isIso ⟨rfl⟩
  have h_line : IsProperOver (iso.inv ≫ p) :=
    h_prod.of_isPullback (hW := h_prod) (h_pb := h_square) (hY := h_prod) (ψ := 𝟙 _) rfl
  -- Proper base change for the zero family of ideals, whose zero locus is everything, and the
  -- identity map of coefficients.
  let I : IdealFamily
      (elementsProj (MonoidalCategory.tensorObj projLine (reprBy (CommRingCat.of A)))) :=
    ⟨⊥, by simp⟩
  have h_dense : IsCohomDense (locConstAlong (testOfPoint A projLine)) I.pullToTests.botLocus :=
    .of_top_le fun _ _ _ ↦ rfl
  exact I.isDetectedAtPoints_of_proper h_line (𝟙 _) (fun _ _ ↦ bijective_id) h_dense

end New.Variety

/-!
## Squares, a criterion for the line formula, and the tilted theory

`New.Variety.TotalH` is total Ext with Yoneda product `New.Variety.TotalH.comp` in diagrammatic
order; `New.Variety.TorsionCoeff.mulClass` is the product with a class valued in the Tate module,
and `New.Variety.sliceEquiv` passes from S ⊗ ℤ[X] to S over the category of points of X.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Duality.LineIntegration
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integration over ℙ¹, compared cohomology theories, and moving kernel classes in (ℙ¹)^d

The file gives the geometric step of the duality for a zero locus in (ℙ¹)^d: a kernel class is moved
between points one coordinate at a time. In the first section, g is a functor from C to tests over
A, ℓ is invertible in A, and I is a family of ideals on the points of a functor X on tests. η
denotes the class `New.Variety.etaClass`; `M.HasLineFormula` (the projective line formula) says
that, for every S, each class from S over the points of ℙ¹ is a·1 + b·η for unique a, b restricted
from the base. The file then sets up the formal comparison of two cohomology theories on tests over
`A`, using integration over `ℙ¹`.

## Main definitions and results

* `New.Variety.IdealFamily.exists_move_kernel`: a class at the point t(q) is moved to t(q') by
  multiplying with the classes η(q_j) + η(q'_j).
* `New.Variety.TorsionCoeff.HasLineFormula.integrate`: integration `a + η b ↦ b` over `ℙ¹`, given
  `New.Variety.TorsionCoeff.HasLineFormula`.
* `New.Variety.ComparedTheory`, `New.Variety.ComparedTheory.IsFiniteLerayHirsch`: a theory with maps
  from the locally constant `ZMod ℓ` coefficients, and the property that these maps compute its
  cohomology from finite groups.
* `New.Variety.NaturalOp`: operations on cohomology, natural in the theory, with parameters in `ℙ¹`.
* `New.Variety.ComparedTheory.isClosedClass_isFiniteLerayHirsch`,
  `New.Variety.ComparedTheory.isFiniteLerayHirsch_of_shortExact`,
  `New.Variety.ComparedTheory.isFiniteLerayHirsch_iff_of_isCohomEquiv`,
  `New.Variety.ComparedTheory.isFiniteLerayHirsch_of_retract`: the property passes along short exact
  sequences, equivalences and retracts by operations.
* `New.Variety.ComparedTheory.isFiniteLerayHirsch_of_integrate_params`,
  `New.Variety.ComparedTheory.isFiniteLerayHirsch_topPoints_of_surjective`: it passes to pairs in
  `(ℙ¹)^m`, by self-duality.

Notions from other files:
* `New.Variety.TestOver`: The category of tests over A: the full subcategory of commutative
  A-algebras whose underlying rings are test rings.
* `New.Variety.TorsionCoeff`: a functor F on C to abelian groups, killed by ℓ, with Zariski descent
  for the rings g(c). A `New.Variety.Theory` is one that also behaves well on closed loci.
* `New.Variety.IdealFamily`: For a functor ι from C to commutative rings, ideals I_c of ι(c) such
  that I_b is generated by the image of I_a for every morphism a → b.
* `New.Variety.IdealFamily.topLocus`: the subfunctor of the one-point functor that is non-empty
  exactly where I_c is the unit ideal.

## Relation to the literature

Known; see `Lib.PadicComparison.Duality.GoodPairs` for sources.
-/

noncomputable section

namespace New.Variety

/-!
## Moving a kernel class between points of (ℙ¹)^d

`New.Variety.TotalH` N F is the total Ext group and `New.Variety.TotalH.comp` the Yoneda product.
`New.Variety.relFreeAb` U is ℤ[V]/ℤ[U] for U ⊆ V. `New.Variety.TorsionCoeff.etaAt` b is the product
with the class η = `New.Variety.etaClass` pulled back along b, as a class in Ext²(F, F).
-/

/-!
## Integration over the line and compared cohomology theories

`New.Variety.lerayHirsch θ` is the map `w ↦ ∑ Φ (w i) · θ i` for an exact functor `Φ`, here a
restriction, where x · y = `New.Variety.TotalH.comp x y` is the Yoneda product (x followed by y).
-/

section ComparedTheories

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Fin _root_.GRHReadable.New.Variety.TotalH _root_.CategoryTheory.Functor.Elements _root_.Finsupp
open _root_.Function hiding comp comp_id id_comp
open _root_.GRHReadable.Function

set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category C] {ℓ : ℕ} {A : Type} [CommRing A] [InvertsPrime A ℓ]
  {g : C ⥤ TestOver A} {N N' : AbFunctor (TestOver A)} {d : ℕ} {ι : Type*} [Fintype ι]

/-! ### Compared theories and natural operations -/

namespace ComparedTheory

variable (D : ComparedTheory g) {m : ℕ}
  (I : IdealFamily (ringOf (testOfPoint A (projLinePow (Fin m)))))

/-! ### The comparison property and its permanence -/

/-! ### Pairs in a power of the projective line -/

-- Without the seal, unification unfolds `Abelian.Ext` into the derived category and is slow.
seal Abelian.Ext in
/-- Let I be a compatible family of ideals on points of (P¹)^m, U the locus where I is the unit
ideal, and Q = ℤ[(P¹)^m]/ℤ[U]. Let `θ i` be classes of degree `d i`, over the points of (P¹)^m, from
N to the locally constant ℤ/ℓ-valued functions modulo those dying where I = 0 (`I.zerosCoeff`).
Suppose their Leray–Hirsch map, sending families `(w i)` of total Ext classes from Q to N to
`∑ i, θ i ∘ w i` (with `w i` restricted to points), is surjective. Then `D.IsFiniteLerayHirsch`
passes from N to Q; this property includes bijectivity of the analogous map built from the classes
`D.comparison i`. -/
lemma isFiniteLerayHirsch_topPoints_of_surjective {J : Type*} {d : J → ℕ}
    {θ : ∀ i : J,
      H (restrictAlong (elementsProj (ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin m))) N)
        (I.zerosCoeff
          (locConstAlong (elementsProj (ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin m)))))
        (d i)}
    (h_surj : Surjective (lerayHirsch θ (relFreeAb I.topPoints)))
    (hN : D.IsFiniteLerayHirsch N) :
    D.IsFiniteLerayHirsch (relFreeAb I.topPoints) := by
  -- `IdealFamily.exists_move_kernel` moves the kernel `I.constToZeros` from a point `points` of
  -- `X = (ℙ¹)^m` to a second point `q'`.
  -- The moved kernel is `∑ β i · θ i` by `h_surj`; this gives the identity that
  -- `isFiniteLerayHirsch_of_integrate_params` asks for, with the operations
  -- `T i : w ↦ θ i · I.extendToZeros w`.
  let X := ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin m)
  -- Pulled back along `I.constToZeros`, the extension of `w` is the restriction of `w` to `points`.
  have h_ext (t : LineStage A m)
      (w : TotalH (t.toTestOver ⋙ abCoker (ℓ • 𝟙 (relFreeAb I.topPoints))) t.theory.functor) :
      pullbackAlong ((sectionLift (X := X) t.toTestOver t.points).whiskerLeft (abCoker.π _))
          (pullbackAlong ((sectionLift (X := X) t.toTestOver t.points).whiskerLeft I.constToZeros)
            (I.extendToZeros t.theory t.points w)) =
        pullbackAlong (I.atSection t.points)
          (pullbackAlong (t.toTestOver.whiskerLeft (abCoker.π _)) w) := by
    erw [(congrArg _ (I.zerosEquiv_extendToZeros t.theory t.points w)).trans
        (pullbackAlong_pullbackAlong ..),
      pullbackAlong_pullbackAlong]
    rfl
  let T (i : J) : NaturalOp m (abCoker (ℓ • 𝟙 (relFreeAb I.topPoints))) N :=
    { app t :=
        (comp (map (restrictAlong (sectionLift (X := X) t.toTestOver t.points)) (θ i).toTotalH
          :)).comp
          (I.extendToZeros t.theory t.points)
      naturality t φ K _ b x :=
        ((mapThenComp_comp (map_restrictAlong_restrictAlong
          (sectionLift (X := X) t.toTestOver t.points) φ
          (θ i).toTotalH)).trans (congrArg _ (I.extendToZeros_naturality t.theory t.points φ K b x))
            :) }
  -- `E` is the category of tests with two points of `X`; there every maximal ideal is the kernel
  -- of the map to a quotient test.
  let E := ((elementsProj X ⋙ 𝟭 (TestOver A)) ⋙ X).Elements
  have h_max (c : E) (𝔪 : Ideal _) (h𝔪 : 𝔪.IsMaximal) : ∃ (c' : E) (f : c ⟶ c'),
      RingHom.ker ((ringOf (elementsProj _ ⋙ elementsProj X ⋙ 𝟭 _)).map f).hom = 𝔪 := by
    obtain ⟨_, π, hπ⟩ := TestOver.exists_quotient _ 𝔪
    rw [← h𝔪.isPrime.radical]
    exact ⟨⟨⟨_, X.map π c.1.2⟩, X.map π c.2⟩, ⟨⟨π, rfl⟩, rfl⟩, hπ.1⟩
  -- For the two tautological points `points`, `q'` of `E` there is a class `δ'` such that every
  -- class into a theory that carries the kernel to `w` at `points` carries `δ'` to
  -- `w · ∏ j, (η(points j) + η(q' j))` at `q'`.
  have h_chain :=
    I.exists_move_kernel
      (((Theory.locallyConstant.onElements (X := X)).onZeros I).onElements (X := _ ⋙ X)) h_max
      (fun r ↦ ⟨_, fun f ↦ funext fun j ↦ (r j).2 f⟩) (fun _ hr ↦ funext hr)
      (projLinePow.component ⟨_, fun f ↦ f.1.2⟩) (projLinePow.component ⟨_, fun f ↦ f.2⟩)
      (pullbackAlong ((elementsProj _).whiskerLeft (abCoker.π _))
        (.homClass ((elementsProj _).whiskerLeft I.constToZeros)))
  -- Pull-back to `E` at the second point is bijective, so the moved kernel comes from some
  -- `lerayHirsch θ _ β`.
  obtain ⟨β, hβ⟩ :=
    ((isBijective_relFreeAb_tautologicalSection
      (I.topPoints.whisker (elementsProj X))).bijective_totalH.2.comp
        h_surj).exists.1 h_chain
  refine D.isFiniteLerayHirsch_of_integrate_params I (β.1.restrict β) hN id (fun i ↦ T i) fun t q'
    w ↦ ?_
  -- The sum over the support of `β` is the pairing of `lerayHirsch θ _ β` with the extension of
  -- `w`.
  have h_sum :
      ∑ i : β.support, mapThenComp (restrictAlong t.toTestOver) ((T i).app t w) (β i) =
        comp (TotalH.map (restrictAlong (sectionLift t.toTestOver t.points)) (lerayHirsch θ _ β) :)
          (I.extendToZeros t.theory t.points w) := by
    simp_rw [show lerayHirsch θ _ β = _ from (β.1.sum_coe_sort _).symm, map_sum,
      AddMonoidHom.finsetSum_apply]
    congr! 1
    exact (mapThenComp_comp
      (map_restrictAlong_restrictAlong (elementsProj X) (sectionLift _ t.points) (β _))).symm
  -- Specialise `hβ` to the pair `(t.points, q')`; its hypothesis is `h_ext`.
  let s : t.Base ⥤ E :=
    sectionLift (X := (elementsProj X ⋙ 𝟭 (TestOver A)) ⋙ X)
      (sectionLift (X := X) t.toTestOver t.points) q'
  have h_move :=
    hβ _ s t.theory (I.extendToZeros t.theory t.points w)
      (pullbackAlong (t.toTestOver.whiskerLeft (abCoker.π _)) w)
      ((mapThenComp_comp map_homClass).trans
        ((congrArg _ congr(comp $map_homClass _)).trans (h_ext t w)))
  refine (congrArg _ h_sum).trans (.trans (comp_assoc_of_eq (.symm ?_) _) h_move)
  -- The moved kernel at `(t.points, q')` is `lerayHirsch θ _ β` restricted along `t.points`, then
  -- pulled back by `I.atSection q'`.
  refine map_pullbackAlong.trans (congrArg _ ((congrArg _ comp_id).trans ?_))
  exact map_restrictAlong_restrictAlong (elementsProj _) s (lerayHirsch θ _ β)

end ComparedTheory

end ComparedTheories

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.ConstantLineFormula
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The projective line formula for locally constant ℤ/ℓ coefficients

The projective line formula H(ℙ¹ × S) = H(S) ⊕ η H(S) (`New.Variety.TorsionCoeff.HasLineFormula`) is
proved for the theory `New.Variety.Theory.locallyConstant` of locally constant ℤ/ℓ-valued functions
on tests over an absolutely integrally closed valuation ring A, with ℓ invertible, that embeds into
ℂ_ℓ. Here H is total Ext of functors to abelian groups, η is the degree two class
`New.Variety.TorsionCoeff.cupClass`, and `New.Variety.lerayHirsch θ S` is the Leray–Hirsch map w ↦ Σ
θ_i · w_i of a family θ of classes; θ is a Leray–Hirsch basis at S
(`New.Variety.IsLerayHirschBasis`) when this map is bijective.

* `New.Variety.isLerayHirschBasis_lineBasis_of_basis`: the formula over a flat S follows from any
  family θ that contains η and is a Leray–Hirsch basis over S and over S ⊗ ℤ[ℙ¹].
* `New.Variety.hasLineFormula_of_lerayHirsch_ne_zero`: over a valuation ring A the formula holds as
  soon as η acts non-trivially on the point for one coefficient whose tests lie over the generic
  point of A.
* `New.Variety.hasLineFormula_locallyConstant`: the formula for a valuation ring A with an injective
  ring map to ℂ_ℓ.

The formula is reduced to algebraically closed fields k over A
(`New.Variety.hasUniversalPoints_structurePt`), where a Künneth basis contains η unless η · 1 = 0.
That vanishing would spread to the generic point of A; the tilted theory of
`New.Variety.hasLineFormula_tiltTheory` shows that it does not occur for A in ℂ_ℓ.

Notions from other files:
* `New.Variety.TestOver`: The category of tests over A: the commutative A-algebras that are reduced,
  absolutely integrally closed, and in which any a, b admit an idempotent e with a ∣ eb and
  b ∣ (1 − e)a.
* `New.Variety.TorsionCoeff`: A coefficient along g: a functor to abelian groups, killed by ℓ, with
  Zariski descent; a `New.Variety.Theory` is one that also behaves well on closed loci.
* `New.Variety.projLine`: The projective line as a functor on rings; `New.Variety.onePointFunctor`
  is the constant one-point functor and `New.Variety.reprBy A` the functor Hom(A, −).

## Relation to the literature

Known result: the projective line formula for ℤ/ℓ coefficients, where the degree two class is the
Chern class of O(1) given by the Kummer sequence. Here the formula H(ℙ¹ × S) = H(S) ⊕ η H(S) is
stated in Leray–Hirsch form for locally constant ℤ/ℓ coefficients on test rings; the tilted
coefficients serve only to show that η acts non-trivially. Source: SGA 4½ [Cycle]; SGA 5
(Jouanolou); Milne, Étale Cohomology; Scholze, p-adic Hodge theory for rigid-analytic varieties.
-/

noncomputable section

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.ObjectProperty _root_.CommAlgCat _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Period _root_.GRHReadable.Ideal _root_.Ideal _root_.Finsupp

set_option backward.isDefEq.respectTransparency false

variable {C : Type _} [Category C] {ℓ : ℕ} {A : Type} [CommRing A] {g : C ⥤ TestOver A}

/-! ### A valuation ring as a test over itself -/

/-! ### The projective line formula over a valuation ring -/

/-- If `New.Variety.etaOneClass` vanishes at a test k over A that is a field, then it vanishes at
the residue field of A at its generic point. -/
lemma etaOneClass_residueTest_bot_eq_zero {ℓ : ℕ} {A : Type} [CommRing A] [InvertsPrime A ℓ]
    [PreValuationRing A] {k : TestOver A} (k_field : IsField k.obj)
    (h_eta_k : etaOneClass (ℓ := ℓ) k = 0) :
    etaOneClass (ℓ := ℓ) (residueTest (TestOver.ofSelf A) ⊥).right = 0 := by
  let k_field_inst : Field k.obj := k_field.toField
  -- The map from `A` to `k` factors over the residue field at the prime `Q` under the zero ideal.
  let Q : PrimeSpectrum A := .comap (algebraMap A k.obj) ⊥
  let toK : (residueTest (TestOver.ofSelf A) Q).right ⟶ k :=
    ⟨ofHom (ResidueField.liftₐ _ structureMap.hom le_rfl
      fun a ha ↦ IsUnit.mk0 (algebraMap A k.obj a) ha)⟩
  -- Vanishing passes from `k` to `Q`, as pull-back between fields is injective.
  have h_eta_under : etaOneClass (ℓ := ℓ) (residueTest (TestOver.ofSelf A) Q).right = 0 :=
    (isDetectedAtPoints_projLine.isCohomEquiv_of_isField _ k toK
      (Field.toIsField (ResidueField _)) k_field 2).injective
      ((map_etaOneClass toK).trans (h_eta_k.trans (map_zero _).symm))
  -- Vanishing then passes to the generic point, as the vanishing locus is open.
  have h_open : IsOpen {P : PrimeSpectrum A |
      etaOneClass (ℓ := ℓ) (residueTest (TestOver.ofSelf A) P).right = 0} := by
    simpa only [map_etaOneClass] using isDetectedAtPoints_projLine.isOpen_setOf_map_eq_zero
      (TestOver.ofSelf A) 2 (etaOneClass (TestOver.ofSelf A))
  have h_specializes : (⊥ : PrimeSpectrum A) ⤳ Q := (PrimeSpectrum.le_iff_specializes ..).mp bot_le
  exact h_specializes.mem_open h_open h_eta_under

-- Keeps unification from unfolding these two functors and the group structure of the Ext groups.
seal locConstCoeff projLine addCommGroupH in
/-- Let A be a valuation ring that is an absolutely integrally closed local domain (not a separate
hypothesis: it is derived from the stated instances `PreValuationRing A` and `InvertsPrime A ℓ`)
with ℓ invertible, g a functor to tests over A, and M a coefficient along g. Suppose that (a) every
non-zero element of A is a unit in every test g(d), and (b) some y in total Ext(ℤ[pt], M) has
y · η ≠ 0 over the points of ℙ¹, where η is the degree-2 class of
`New.Variety.TorsionCoeff.lineBasis`. The product y · η is written as the Leray–Hirsch map of the
family (1, η) = `lineBasis` at the family with y at the index `false` and 0 at the other index. Then
the projective line formula holds for locally constant ℤ/ℓ-valued functions on tests over A: 1 and η
form a basis of H(ℙ¹ × S) over H(S) for every S. -/
lemma hasLineFormula_of_lerayHirsch_ne_zero {C : Type _} [Category C]
    {ℓ : ℕ} (A : Type) [CommRing A] {g : C ⥤ TestOver A} [InvertsPrime A ℓ] [PreValuationRing A]
    (hg : ∀ d : C, ∀ a ≠ (0 : A), IsUnit (algebraMap A (g d).obj a)) (M : TorsionCoeff g)
    (h_ne :
      ¬∀ y : TotalH (freeAb.obj (onePointFunctor C)) M.functor,
        lerayHirsch M.lineBasis (freeAb (onePointFunctor C)) (Finsupp.single false y) = 0) :
    (Theory.locallyConstant (A := A)).HasLineFormula := by
  classical
  -- Reduce to a test `k` over `A` that is a field, and then to the theory `Θ` on tests over `k`.
  -- There a Künneth basis contains η unless η · 1 = 0 over `k`; that vanishing would spread to the
  -- generic point of `A` and kill y · η for every class y of `M`, against `h_ne`.
  suffices h_field : ∀ k : TestOver A, IsField k.obj →
      IsLerayHirschBasis (Theory.locallyConstant (A := A)).lineBasis (freeAb (reprBy k)) from
    isLerayHirschBasis_of_reprBy fun c ↦
      isLerayHirschBasis_of_forall_isField isDetectedAtPoints_projLine fun k _ ↦ h_field k
  rintro ⟨k, k_test⟩ k_field
  let k_field_inst : Field k := k_field.toField
  have k_alg_closed : IsAlgClosed k := k_test.isAlgClosed
  have k_inverts : InvertsPrime k ℓ :=
    ⟨by simpa using (InvertsPrime.isUnit_prime (A := A) (ℓ := ℓ)).map (algebraMap A k)⟩
  let Θ : Theory (TestOver.restrictScalars A k ⋙ 𝟭 (TestOver A)) := {Theory.locallyConstant with}
  suffices h_point : IsLerayHirschBasis Θ.lineBasis (freeAb (onePointFunctor (TestOver k))) from
    (TorsionCoeff.HasLineFormula.bijective_iff_of_hasUniversalPoints (M' := Θ.toTorsionCoeff) _
      (hasUniversalPoints_structurePt A k)).mpr h_point
  have h_max_bot (c : TestOver k) : (IdealFamily.ofMaximalIdeal (A := k)).ideal c = ⊥ :=
    (congrArg (Ideal.map _) IsLocalRing.maximalIdeal_eq_bot).trans Ideal.map_bot
  -- Over `k` there is a Künneth basis `b`, valid at all tests as the maximal ideal of `k` is zero;
  -- it contains η if η · 1 ≠ 0.
  obtain ⟨b, h_eta_mem, hb⟩ :
      ∃ b : Set (Σ n : ℕ, H
          (restrictAlong (testOfPoint k projLine) (locConstAlong (𝟭 (TestOver k))))
          Theory.locallyConstant.onElements.functor n),
        (pullbackAlong oneLocConst Θ.cupClass.toTotalH ≠ 0 → ⟨2, Θ.cupClass⟩ ∈ b) ∧
        ∀ c : TestOver k, ⟨⟩ ∈ IdealFamily.ofMaximalIdeal.botLocus c →
          IsLerayHirschBasis (fun i : b ↦ i.val.snd) (freeAb (reprBy c)) :=
    exists_isLerayHirschBasis_of_isCohomDense
      Theory.locallyConstant.toTorsionCoeff.onElements isDetectedAtPoints_projLine
      (.of_top_le fun _d _x _hx ↦ h_max_bot _) ⟨2, Θ.cupClass⟩
  have h_basis_repr (c : TestOver k) :
      IsLerayHirschBasis (fun i : b ↦ i.val.snd) (freeAb (reprBy c)) := hb c (h_max_bot c)
  -- It is a basis on the point, which `k` represents (as a test over itself).
  have h_basis_point :
      IsLerayHirschBasis (fun i : b ↦ i.val.snd) (freeAb (onePointFunctor (TestOver k))) :=
    isClosedClass_isLerayHirschBasis.freeAb_of_bijective _ pointMap_ofSelf_bijective
      (h_basis_repr _)
  -- It is a basis on `projLinePow Unit` by dévissage from its affine cover.
  have h_basis_pow :
      IsLerayHirschBasis (fun i : b ↦ i.val.snd)
        (freeAb (ringOf (𝟭 (TestOver k)) ⋙ projLinePow Unit)) :=
    -- `(… :)`: unifying with the expected type first runs out of heartbeats.
    isLerayHirschBasis_iff_allBijective_truncMap.mpr
      (isAffinelyCovered_projLinePow.devissage_bijective lerayHirsch.devissage fun c ↦
        isLerayHirschBasis_iff_allBijective_truncMap.mp (h_basis_repr c) :)
  -- This is moved along `projLinePow Unit` ≅ ℙ¹ and then along ℤ[ℙ¹] ≅ ℤ[pt] ⊗ ℤ[ℙ¹].
  let X : TestOver k ⥤ Type 1 := projLineAlong (TestOver.restrictScalars A k ⋙ 𝟭 (TestOver A))
  let ev : ringOf (𝟭 (TestOver k)) ⋙ projLinePow Unit ⟶ X := { app _ := ↾fun f ↦ f () }
  have h_ev : AllBijective fun c : TestOver k ↦ ev.app c := fun _ ↦ (Equiv.funUnique ..).bijective
  have h_basis_X : IsLerayHirschBasis (fun i : b ↦ i.val.snd) (freeAb X) :=
    isClosedClass_isLerayHirschBasis.freeAb_of_bijective ev h_ev h_basis_pow
  have h_basis_line :
      IsLerayHirschBasis (fun i : b ↦ i.val.snd)
        ((abTensor.obj (freeAb (onePointFunctor (TestOver k)))).obj (freeAb X)) :=
    (isClosedClass_isLerayHirschBasis.iff_of_isIso
      (freeAb.map (λ_ X).inv ≫ freeAb.prod (onePointFunctor (TestOver k)) X)).mp h_basis_X
  -- If η · 1 = 0 over `k`, then `etaOneClass` vanishes at `k`, hence at the generic point of `A`.
  -- All `g d` lie over that point, so η kills every class of `M`, against `h_ne`.
  have h_eta_ne : pullbackAlong oneLocConst Θ.cupClass.toTotalH ≠ 0 := by
    intro h_eta_zero
    have h_eta_k : etaOneClass (ℓ := ℓ) ⟨k, k_test⟩ = 0 :=
      etaOneClass_eq_zero_of_hasUniversalPoints (hasUniversalPoints_structurePt A k)
        Θ.prime_smul_eq_zero Θ.zariski_descent h_eta_zero
    exact h_ne (lerayHirsch_lineBasis_single_false_eq_zero_of_etaOneClass_eq_zero A hg M
      (etaOneClass_residueTest_bot_eq_zero k_field h_eta_k))
  -- So η is a member of `b`.
  exact isLerayHirschBasis_lineBasis_of_basis Θ (fun i : b ↦ i.val.snd)
    ⟨⟨2, Θ.cupClass⟩, h_eta_mem h_eta_ne⟩ rfl h_basis_point h_basis_line

/-- Let `A` be a valuation ring (`PreValuationRing A`) that is local and absolutely integrally
closed, with ℓ invertible in it (`InvertsPrime A ℓ`), and that has an injective ring map to ℂ_ℓ. A
test over `A` is a commutative `A`-algebra whose underlying ring is a test ring. Then the theory
`Theory.locallyConstant`, which sends a test B over `A` to the locally constant functions Spec
B → ℤ/ℓ, satisfies the projective line formula: `1` and `η` form a basis of H(ℙ¹ × S) over H(S) for
every S. -/
lemma hasLineFormula_locallyConstant {ℓ : ℕ} (A : Type) [CommRing A] [InvertsPrime A ℓ]
    [PreValuationRing A] [Algebra A ℂ_[ℓ]] [FaithfulSMul A ℂ_[ℓ]] :
    (Theory.locallyConstant (A := A)).HasLineFormula := by
  -- Apply `hasLineFormula_of_lerayHirsch_ne_zero` to the tilted theory Θ with coefficients
  -- S ↦ S^♭ ⊗ N ⊗ 𝔪 (S^♭ the tilt of the test S), where N = O^♭/π and π = `pFlat`. If η killed
  -- all classes on the point, the line formula for Θ would make the cohomology of the point
  -- trivial; but it is N ⊗ 𝔪 = 𝔪/π𝔪, where π is not zero.
  let N : Type := OFlat ⧸ span {pFlat}
  have h_killed (x : N) : pFlat • x = 0 := by simp [N, Algebra.smul_def]
  have h_acyclic : IsAcyclicOnPerfect (moduleCoeff (almostCoeff N)) :=
    isAcyclicOnPerfect_almostCoeff h_killed
  let Θ : Theory (genericTestOver A) := tiltTheory A _ h_acyclic
  -- Non-zero elements of A are units in ℂ_ℓ, hence in the rings R[1/ℓ] of the ℓ-adic tests.
  have h_unit (a : A) (ha : a ≠ 0) : IsUnit (algebraMap A ℂ_[ℓ] a) := by simpa using ha
  refine hasLineFormula_of_lerayHirsch_ne_zero A
    (fun d a ha ↦ (h_unit a ha).map d.genericStructureMap)
    Θ.toTorsionCoeff fun h_eta ↦ ?_
  -- So all classes on the point are equal: their products with η agree, and the line formula for
  -- Θ makes the product with η injective.
  have h_line : IsLerayHirschBasis Θ.lineBasis (freeAb (onePointFunctor PadicTest)) :=
    hasLineFormula_tiltTheory ..
  have h_pt (v w : TotalH (freeAb (onePointFunctor PadicTest)) Θ.functor) : v = w :=
    single_injective false (h_line.injective ((h_eta v).trans (h_eta w).symm))
  -- The point is the functor Hom(O^♭, S^♭), as O^♭ is the initial O^♭-algebra.
  let O : CommAlg OFlat := of OFlat OFlat
  have h_point : IsCohomEquiv Θ.functor (freeAb.map (toUnit (PadicTest.tilt ⋙ reprBy O))) :=
    .of_bijective fun _ ↦ ⟨fun f f' _ ↦ ULift.down_injective (isInitialSelf.hom_ext f.down f'.down),
      fun _ ↦ ⟨ULift.up structureMap, rfl⟩⟩
  -- By acyclicity the cohomology of this functor is the value O^♭ ⊗ N ⊗ 𝔪 of the coefficient at
  -- O^♭; all its elements are equal.
  have h_classes : ∀ v w : TotalH (freeAb (PadicTest.tilt ⋙ reprBy O)) Θ.functor, v = w :=
    h_point.bijective_pullbackAlong.surjective.forall₂.mpr fun v w ↦ congrArg _ (h_pt v w)
  have h_sec (v w : moduleCoeff (almostCoeff N) O) : v = w :=
    (sectionEquiv _ O).injective ((h_acyclic O).bijective_totalH.injective (h_classes _ _))
  let π : MaxIdealFlat := ⟨pFlat, not_isUnit_pFlat⟩
  have h_zero : (1 : N) ⊗ₜ[OFlat] π = 0 :=
    (TensorProduct.lid OFlat _).symm.injective (ULift.up_injective (h_sec _ _))
  -- So π = π a with a in 𝔪; as π ≠ 0 this gives a = 1, which is not in 𝔪.
  have h_mem : π ∈ span {pFlat} • (⊤ : Submodule OFlat _) :=
    (LinearMap.ker_tensorProductMk _).le h_zero
  obtain ⟨a, ha_mem, ha_eq⟩ : ∃ a ∈ IsLocalRing.maximalIdeal OFlat, pFlat * a = pFlat := by
    simpa [π, Submodule.mem_smul_top_iff, mem_span_singleton_mul] using h_mem
  obtain rfl : a = 1 := mul_left_cancel₀ pFlat_ne_zero (ha_eq.trans (mul_one pFlat).symm)
  exact (IsLocalRing.mem_maximalIdeal 1).mp ha_mem isUnit_one

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Duality.GoodPairs
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.projLine end GRHReadable.New.Variety.projLine
namespace GRHReadable.New.Variety.relFreeAb end GRHReadable.New.Variety.relFreeAb
namespace GRHReadable.New.Variety.testSpec end GRHReadable.New.Variety.testSpec
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Good pairs: excision, Thom retraction and Alexander duality for principal opens

Spaces are set-valued functors on the tests over `A` (`New.Variety.TestOver`, the full subcategory
of `A`-algebras satisfying `IsTest`). A pair `(Y, U)` is the functor
`New.Variety.relFreeAb U = ℤ[Y] / ℤ[U]`. The pair is good,
`New.Variety.ComparedTheory.IsFiniteLerayHirsch D`, if its cohomology with locally constant
`ℤ/ℓ`-coefficients is finite and compares bijectively with the theory `D`. Here
`New.Variety.offClosedFibre Y` is the part of `Y` on tests where the maximal ideal of `A` generates
the unit ideal.

* `New.Variety.ComparedTheory.isFiniteLerayHirsch_iff_of_locally_bijective`: excision along a map
  that is Zariski-locally bijective on pairs.
* `New.Variety.ComparedTheory.isFiniteLerayHirsch_of_prod_projLine`: goodness descends from the
  product with `(ℙ¹, ℙ¹ ∖ (0 : 1))`.
* `New.Variety.ComparedTheory.isFiniteLerayHirsch_principal_open`: principal opens of affine space
  inside `(ℙ¹)^d`, by Alexander duality.
* `New.Variety.ComparedTheory.isFiniteLerayHirsch_standard_etale`: standard étale charts, by two
  excisions.

Notions from other files:
* `New.Variety.projLine.unimodularRow`: homogeneous coordinates (1 + uv, v) of a point of P¹(B) with
  chosen representative (u, v); `New.Variety.projLine.affinePt x` is the point (x : 1).
* `New.Variety.ComparedTheory`: a theory along g with morphisms to its coefficient from the locally
  constant ℤ/ℓ-valued functions, such that it and `New.Variety.Theory.locallyConstant` satisfy the
  projective line formula.
* `New.Variety.IsZariskiLocallyTop ι U`: every point of `Y` lies in `U` after inverting some element
  outside any given maximal ideal, that is, `U` is all of `Y` Zariski-locally.

## Relation to the literature

Known result: Comparison of cohomology theories by duality, via a diagonal kernel on products of P¹.
This step is common to several comparison theorems. It concerns torsion coefficient theories in
which the projective line is computed. In these theories, a class supported on the diagonal of
(P¹)^d carries finiteness and comparison from the point to standard étale charts over affine space.
Sources for the theorems: SGA 4 XVI, SGA 4½ Finitude/Dualité; Faltings, Scholze primitive
comparison. The proof is in the spirit of Dold–Puppe dualisability.
-/

noncomputable section

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.CommAlgCat _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.projLine _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.GRHReadable.New.Variety.relFreeAb
open _root_.Polynomial hiding comp
open _root_.GRHReadable.Polynomial

set_option backward.isDefEq.respectTransparency false

variable {Γ : Type 1} [Category Γ] {ℓ d : ℕ} {A B R T : Type} [CommRing A]
  {g : Γ ⥤ TestOver A} [CommRing B] [CommRing R] {E Y : TestOver A ⥤ Type 1}
  {U V : Subfunctor Y} [CommRing T] [Algebra A T] (e : MvPolynomial (Fin d) A ≃ₐ[A] T)

/-! ### Points of the line, principal open sets and the ideal of their complement -/

/-- For `a : T` and a point `q` of `(ℙ¹)^d` over the test `c`, consider the ideal of `c` generated
by the multihomogeneous form of `e.symm a`, evaluated at the rows `unimodularRow (q i)` and
multiplied by the product of their second entries (the `⊥` adds no other generators). This ideal is
the unit ideal exactly when `q` is the image under `affineToLines e` of a point of
`testUnitLocus a`, i.e. when `q` lies in the affine space and `a` is a unit there. -/
lemma multihomogeneousIdeal_eq_top_iff {a : T} {c : TestOver A}
    {q : (ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin d)).obj c} :
    multihomogeneousIdeal (e.symm a) ⊥ (algebraMap A c.obj) (fun i : Fin d ↦ unimodularRow (q i)) =
      ⊤ ↔
      q ∈ Subfunctor.range ((testUnitLocus a).ι ≫ affineToLines e) c := by
  -- At a point `ψ` of the affine space the rows are `(ψ (e (X i)), 1)` up to units, so the ideal is
  -- generated by the value `ψ a` of the polynomial.
  have h_aff (ψ : testSpec A T c) :
      multihomogeneousIdeal (e.symm a) ⊥ (algebraMap A c.obj)
          (fun i ↦ unimodularRow ((affineToLines e).app c ψ i)) = ⊤ ↔
        ψ ∈ (testUnitLocus a).obj c := by
    -- By `map_multihomogeneousIdeal` the ideal is the image under `χ` of the one for the rows
    -- `(X i, 1)`.
    let χ : MvPolynomial (Fin d) A →+* c.obj := ((testSpec.asAlgHom ψ).comp e.toAlgHom).toRingHom
    have h_row (i : Fin d) : ∃ ε : ((ringOf (𝟭 (TestOver A))).obj c)ˣ,
        (MvPolynomial.X i, 1).map χ χ = ε.val • unimodularRow ((affineToLines e).app c ψ i) := by
      refine (exists_unit_smul_unimodularRow (B := (ringOf (𝟭 (TestOver A))).obj c)
        ((χ (.X i) - 1 : c.obj), 1)).imp fun ε hε ↦ ?_
      rw [show (affineToLines e).app c ψ i = affinePt (χ (.X i)) from rfl, affinePt]
      simpa using hε
    choose ε hε using h_row
    have h_alg : χ.comp (algebraMap A (MvPolynomial (Fin d) A)) = algebraMap A c.obj :=
      ((testSpec.asAlgHom ψ).comp e.toAlgHom).comp_algebraMap
    rw [← h_alg, ← map_multihomogeneousIdeal (J := ⊥) (e.symm a) χ hε]
    -- Over `A[X]` the generator is `e.symm a` itself, and `χ (e.symm a) = ψ a`.
    simp [χ, multihomogeneousIdeal, ← MvPolynomial.eval₂_eq', map_span, testUnitLocus]
  constructor
  · intro h_top
    -- The ideal is spanned by one element, which is then a unit. The second entries of the rows
    -- divide it, so they are units, and every `q i` is an affine point `affinePt (x i)`.
    have h_snd (i : Fin d) : IsUnit (unimodularRow (q i)).2 := by
      rw [multihomogeneousIdeal, Ideal.map_bot, sup_bot_eq, Ideal.span_singleton_eq_top] at h_top
      exact isUnit_of_dvd_unit (dvd_mul_of_dvd_right
        (dvd_prod_of_mem (fun j ↦ (unimodularRow (q j)).2) (mem_univ i)) _) h_top
    have h_affine (i : Fin d) :
        ∃ x : (ringOf (𝟭 (TestOver A))).obj c, affinePt x = projLine.map (𝟙 _) (q i) :=
      (h_snd i).dvd.imp (affinePt_eq_map (𝟙 _) (q := q i))
    choose x hx using h_affine
    have h_pt : (affineToLines e).app c ⟨ofHom (.comp (MvPolynomial.aeval x) e.symm)⟩ = q := by
      simp [affineToLines, testSpec.asAlgHom, hx]
    subst h_pt
    exact ⟨⟨_, (h_aff _).mp h_top⟩, rfl⟩
  · rintro ⟨⟨ψ, hψ⟩, rfl⟩
    exact (h_aff ψ).mpr hψ

variable [InvertsPrime A ℓ] (D : ComparedTheory g)

namespace ComparedTheory

/-! ### Excision and the Thom retraction -/

variable [Algebra A R] (P : StandardEtalePair R)

open _root_.AdjoinRoot _root_.Ideal.Quotient _root_.GRHReadable.New.Variety.testSpec _root_.Finsupp

/-! ### Standard étale charts -/

/-- For a standard étale pair `P = (f, g)` over `R`, locally every point `(y, q)` of `Y × ℙ¹`,
`Y = Spec (R[X] / f)[1 / g]`, is the image `(y, (x - y : 1))` of a pair of `rootPairs P`, or lies in
`offClosedFibre Y × ℙ¹` or in `Y × (ℙ¹ ∖ (0 : 1))`. -/
lemma isZariskiLocallyTop_range_rootPairsToProdLine_sup :
    IsZariskiLocallyTop (ringOf (𝟭 (TestOver A)))
      (.range (rootPairsToProdLine P) ⊔
        ((offClosedFibre (testUnitLocus (A := A) (AdjoinRoot.mk P.f P.g)).toFunctor).preimage
            (fst ..) ⊔
          (affineChart.whisker (ringOf (𝟭 (TestOver A)))).preimage (snd ..))) := by
  rintro c ⟨w, q : projLine (.of c.obj)⟩ m hm
  obtain h_fst | h_fst := em' ((unimodularRow q).1 ∈ m)
  · exact ⟨_, h_fst, fun _ _ h ↦ .inr (.inr (isUnit_fst_unimodularRow_map _ _ h))⟩
  -- Otherwise `q = (t : 1)` with `t ∈ m` where an idempotent `ε ∉ m` is a unit; take `x = y + t`.
  have h_snd : (unimodularRow q).2 ∉ m := fun _ ↦ by simp_all [unimodularRow, ← eq_zero_iff_mem]
  obtain ⟨ε, hε, h_idem, z, hz⟩ :=
    exists_dvd_idempotent_of_notMem c.property.isComparableRing hm h_snd
  let ψ : R[X] →ₐ[A] c.obj :=
    aevalTower ((asAlgHom w.1).comp (ofAlgHom ..))
      (asAlgHom w.1 (root _) + z * (unimodularRow q).1)
  have hψ_X : ψ X = asAlgHom w.1 (root P.f) + z * (unimodularRow q).1 := by simp [ψ]
  refine exists_notMem_of_rootPairs _ ψ (.inl w.2) hε (m.mul_mem_left z h_fst)
    (fun _d f _hw _hψ h_unit h_mem ↦ ?_) hψ_X (by simp [ψ])
  -- Where `ε` is a unit, `f q₁ = f q₂ * (x - y)`, so `(x - y : 1)` is the image of `q`.
  have h_one : f.hom.hom ε = 1 := h_unit.mul_eq_left.mp (h_idem.map _)
  have h_row : f.hom.hom (unimodularRow q).1 = f.hom.hom (unimodularRow q).2 *
      (f.hom.hom (ψ X) - f.hom.hom (asAlgHom w.val (root P.f))) := by
    rw [hψ_X, map_add, add_sub_cancel_left, map_mul, ← mul_assoc, ← map_mul f.hom.hom, ← hz,
      h_one, one_mul]
  exact .inl ⟨⟨_, h_mem⟩, Prod.ext rfl (affinePt_eq_map _ _ _ h_row)⟩

/-! ### Principal open sets of affine space and standard étale charts -/

-- Keeps definitional checks from unfolding the Ext groups.
seal CategoryTheory.Abelian.Ext in
/-- Alexander duality for a principal open set of `Spec T ⊆ (ℙ¹)^d`, embedded by the presentation
`e` of `T` as a polynomial ring. `D.IsFiniteLerayHirsch N` requires, among other things, that
`w ↦ ∑ i, (w i restricted along g) · D.comparison i` be a bijection from families in total
Ext(`N`, locally constant `ℤ/ℓ`) onto total Ext(`g ⋙ N`, coefficient of `D`). If this holds for
ℤ[pt]/ℤ[pt away from the special fibre] (`L`), it holds for ℤ[(ℙ¹)^d]/ℤ[`Spec T[1/a]` ∪ complement
of the special fibre]. -/
lemma isFiniteLerayHirsch_principal_open
    (L : D.IsFiniteLerayHirsch (relFreeAb (IdealFamily.ofMaximalIdeal (A := A)).topLocus)) (a : T) :
    D.IsFiniteLerayHirsch (relFreeAb (Subfunctor.range ((testUnitLocus a).ι ≫ affineToLines e) ⊔
      offClosedFibre (ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin d)))) := by
  classical
  -- Up to Zariski descent the open set `U` of the statement is `W.topPoints`, the complement in
  -- `(ℙ¹)^d` of the zeros of the generator of `multihomogeneousIdeal` that lie in the special
  -- fibre. By duality (`isFiniteLerayHirsch_topPoints_of_surjective`) it suffices to find classes
  -- `θ` from `G` to `F` whose Leray–Hirsch map is onto at `relFreeAb W.topPoints` (proper base
  -- change provides them), and to show `D.IsFiniteLerayHirsch G` (it follows from `L`).
  let I (J : Ideal A) := multihomFamily (e.symm a) J
  let Q := IdealFamily.ofMaximalIdeal (A := A)
  let X := ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin d)
  let p := testOfPoint A (projLinePow (Fin d))
  let W := (I (maximalIdeal A)).pullToTests
  -- `F`: locally constant functions restricted to that zero set; `G`: the same for the special
  -- fibre of `Spec A`.
  let F := W.zerosCoeff (Theory.locallyConstant.onElements (X := X)).functor
  let G := Q.zerosCoeff (locConstAlong (𝟭 (TestOver A)))
  have dense_zeros : IsCohomDense F W.botLocus :=
    Theory.locallyConstant.onElements.isCohomDense_botLocus W
  have dense_fibre : IsCohomDense F (Q.botLocus.whisker p) :=
    dense_zeros.mono fun _ _ ↦ eq_bot_mono le_sup_right
  -- Proper base change gives classes whose Leray–Hirsch map is bijective at tests killing `𝔪_A`.
  obtain ⟨ι, -, h_basis⟩ := exists_isLerayHirschBasis_of_isCohomDense
    (Theory.locallyConstant.onElements.onZeros W)
    ((I _).isDetectedAtPoints_of_proper (isProperOver_projLinePow _) _
      (IdealFamily.bijective_toZerosCoeff _ _) dense_zeros) dense_fibre ⟨0, 0⟩
  -- They come from classes `θ` with source `G`, since `Q.toZerosCoeff` is bijective on the special
  -- fibre.
  have h_quot : IsCohomEquiv F ((restrictAlong p).map (Q.toZerosCoeff (locConstAlong (𝟭 _)))) :=
    dense_fibre.isCohomEquiv_of_bijective_on fun _ ↦ Q.bijective_toZerosCoeff _ _
  choose θ hθ using fun i : ι ↦ (h_quot _).2 i.1.2
  -- Source and target of `lerayHirsch θ` only see the special fibre.
  have transfer {E Y : TestOver A ⥤ Type 1} (u : E ⟶ Y)
      (hu : ∀ c, Q.ideal c = ⊥ → Function.Bijective (u.app c)) :
      IsLerayHirschBasis θ (freeAb E) → IsLerayHirschBasis θ (freeAb Y) := by
    have hZ (c : TestOver A) (hc : Q.ideal c = ⊥) : Function.Bijective ((freeAb.map u).app c) :=
      (FreeAbelianGroup.equivOfEquiv (.ofBijective _ (hu c hc))).bijective
    have h_source : IsCohomEquiv G (freeAb.map u) :=
      (Theory.locallyConstant.isCohomDense_botLocus Q).isCohomEquiv_of_bijective_on hZ
    have h_target : IsCohomEquiv F ((restrictAlong p).map (freeAb.map u)) :=
      dense_fibre.isCohomEquiv_of_bijective_on fun _ ↦ hZ _
    exact (Comparison.bijective_iff_of_comm_sq (lerayHirsch_mapRange_comp θ map_homClass)
      (mapRange_bijective _ _ h_source.bijective_pullbackAlong) h_target.bijective_pullbackAlong).2
  have lh_fibre (c : TestOver A) (hc : Q.ideal c = ⊥) :
      IsLerayHirschBasis θ (freeAb (reprBy c)) := by
    -- The bijective map of `h_basis` factors as `lerayHirsch θ` after a surjection `r`.
    let r : TotalH (freeAb (reprBy c)) (locConstAlong (𝟭 _)) →+ TotalH (freeAb (reprBy c)) G :=
      comp.flip (.homClass (Q.toZerosCoeff _))
    have hr : Function.Surjective r := by
      refine (sectionEquiv ..).surjective.forall.2 (Quot.ind fun s ↦ ⟨sectionEquiv _ _ s, ?_⟩)
      exact (of_comp_homClass ..).trans (congrArg _ (push_homReprEquiv_symm ..))
    have factor : lerayHirsch θ _ ∘ mapRange r r.map_zero = lerayHirsch (fun i : ι ↦ i.1.2) _ := by
      refine _root_.funext (lerayHirsch_naturality _ r (r' := .id _) fun i x ↦ ?_)
      erw [map_comp_assoc, map_homClass, pullbackAlong_of, hθ, AddMonoidHom.id_apply]
    have h_comp : (lerayHirsch θ _ ∘ mapRange r r.map_zero).Bijective := by
      rw [factor]
      exact h_basis c hc
    exact ⟨h_comp.1.of_comp_right (mapRange_surjective _ _ hr), h_comp.2.of_comp⟩
  have lh_rep (c : TestOver A) : IsLerayHirschBasis θ (freeAb (reprBy c)) := by
    -- Pass to the reduced quotient `q : c ⟶ c'` by `𝔪_A`, which has the same points in the fibre.
    obtain ⟨c', q, -, -, h_univ, hq⟩ := TestOver.exists_quotient c (Q.ideal c)
    have hc' : Q.ideal c' = ⊥ := (Q.map_eq q).symm.trans hq
    refine transfer (reprFunctor.map q.op) (fun _ h ↦ ULift.map_bijective.2 ?_) (lh_fibre c' hc')
    exact (Function.bijective_iff_existsUnique _).2 fun f ↦ h_univ _ f ((Q.map_eq f).trans h)
  -- By dévissage `lerayHirsch θ` is then bijective on every functor covered by affine schemes.
  have lh_qc {Y} (hY : IsAffinelyCovered (ObjectProperty.ι _ : TestOver A ⥤ _) Y) :
      IsLerayHirschBasis θ (freeAb (ObjectProperty.ι _ ⋙ Y)) :=
    isLerayHirschBasis_iff_allBijective_truncMap.2
      (IsAffinelyCovered.devissage_bijective lerayHirsch.devissage
      (fun c ↦ isLerayHirschBasis_iff_allBijective_truncMap.1 (lh_rep c)) hY)
  let U : Subfunctor X := .range ((testUnitLocus a).ι ≫ affineToLines e) ⊔ offClosedFibre X
  have h_le : U ≤ W.topPoints := by
    rintro c q (hq | hq)
    · exact eq_top_mono (sup_le_sup_left (map_mono bot_le) _)
        ((multihomogeneousIdeal_eq_top_iff ..).2 hq)
    · exact eq_top_mono le_sup_right hq
  -- Zariski-locally the reverse inclusion holds: near `m` either `𝔪_A` generates the unit ideal,
  -- or the generator of `multihomogeneousIdeal` becomes a unit.
  have h_descent : D.IsFiniteLerayHirsch (relFreeAb U) ↔
      D.IsFiniteLerayHirsch (relFreeAb W.topPoints) := by
    refine D.isFiniteLerayHirsch_iff_of_isCohomEquiv (relFreeAb.map (𝟙 _) h_le) fun g h_zar ↦
      relFreeAb.isCohomEquiv_of_le (U := W.topPoints.whisker g) (U' := U.whisker g)
        (fun _ ↦ h_le _) (h_zar fun c q m hm ↦ ?_)
    by_cases h_fibre : (Q.whisker g).ideal c ≤ m
    · have h_form : ¬(I ⊥).pullToTests.ideal ⟨g.obj c, q.1⟩ ≤ m :=
        fun h ↦ hm.ne_top (eq_top_mono (sup_le (le_sup_left.trans h) h_fibre) q.2)
      obtain ⟨b, hb, h_unit⟩ := (I ⊥).pullToTests.exists_notMem_eq_top h_form
      exact ⟨b, hb, fun c' f hf ↦
        .inl ((multihomogeneousIdeal_eq_top_iff ..).1
          (h_unit ⟨g.obj c', _⟩ ⟨g.map f, rfl⟩ hf))⟩
    · obtain ⟨b, hb, h_top⟩ := (Q.whisker g).exists_notMem_eq_top h_fibre
      exact ⟨b, hb, fun c' f hf ↦ .inr (h_top c' f hf)⟩
  -- `lerayHirsch θ` is bijective at `Spec T[1/a]`, hence at `W.topPoints`: they agree on the
  -- special fibre.
  have lh_open : IsLerayHirschBasis θ (freeAb W.topPoints.toFunctor) := by
    refine transfer (homOfLe (le_sup_left.trans h_le))
      (fun c hc ↦ ⟨injective_of_mono _, fun q ↦
        ⟨⟨_, (multihomogeneousIdeal_eq_top_iff ..).1 ?_⟩, rfl⟩⟩) ?_
    · exact eq_top_mono (sup_le le_sup_left (hc.trans_le bot_le)) q.2
    · obtain ⟨iso⟩ := testUnitLocus.nonempty_iso_away (A := A) a
      exact (isClosedClass_isLerayHirschBasis.iff_of_isIso (freeAb.map (iso.hom ≫ toRange _))).1
        (lh_qc (isAffinelyCovered_reprBy _))
  have lh_lines : IsLerayHirschBasis θ (freeAb X) := (lh_qc isAffinelyCovered_projLinePow :)
  have lh_rel : IsLerayHirschBasis θ (relFreeAb W.topPoints) :=
    (isClosedClass_isLerayHirschBasis.2 _ (relFreeAb.shortExact _).2 lh_open).1 lh_lines
  -- `G` is equivalent to `(ℤ[pt] / ℤ[Q.topLocus]) / ℓ`, which is good by `L`.
  have hG : D.IsFiniteLerayHirsch G :=
    (D.isFiniteLerayHirsch_iff_of_isCohomEquiv Q.constToZeros fun g ↦
      Q.isCohomEquiv_constToZeros g .locallyConstant rfl).1
      ((D.isClosedClass_isFiniteLerayHirsch.2 _
        (shortExact_nsmul_abCoker (N := relFreeAb _)).2 L).1 L)
  exact h_descent.2 (D.isFiniteLerayHirsch_topPoints_of_surjective W lh_rel.2 hG)

-- Keeps definitional checks from unfolding the Ext groups.
seal CategoryTheory.Abelian.Ext in
/-- Assume `L`: the pair of the point and its part away from the special fibre is good for `D`.
Let `e` present `R[X]` as the polynomial ring in `d` variables over `A`, and let `P = (f, g)` be
a standard étale pair over `R`. In `Spec R[X][1 / g]`, let `U` be the union of the part where `f`
is a unit and the part `offClosedFibre` away from the special fibre. Then the pair of
`Spec R[X][1 / g]` and `U` is good for `D`. -/
lemma isFiniteLerayHirsch_offClosedFibre_sup_testUnitLocus_preimage
    (L : D.IsFiniteLerayHirsch (relFreeAb (IdealFamily.ofMaximalIdeal (A := A)).topLocus))
    (P : StandardEtalePair R) (e : MvPolynomial (Fin d) A ≃ₐ[A] R[X]) :
    D.IsFiniteLerayHirsch (relFreeAb ((offClosedFibre (testSpec A R[X]) ⊔ testUnitLocus
      P.f).preimage (testUnitLocus (A := A) P.g).ι)) := by
  -- Embed everything in the product of lines. With `W x` the union of `testUnitLocus x` and
  -- `offClosedFibre`, the pairs given by `W (g * f)` and `W g` are good by
  -- `isFiniteLerayHirsch_principal_open`, hence so is the first term of the short exact sequence
  -- `relFreeAb.shortExact_triple`, which is the pair of the statement.
  let j (x : R[X]) : (testUnitLocus (A := A) x).toFunctor ⟶
      ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin d) := (testUnitLocus x).ι ≫ affineToLines e
  let W (x : R[X]) : Subfunctor (ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin d)) :=
    Subfunctor.range (j x) ⊔ offClosedFibre (ringOf (𝟭 _) ⋙ projLinePow (Fin d))
  have h_sup : Subfunctor.range (j P.g) ⊔ W (P.g * P.f) = W P.g := by
    ext
    simp [W, j, range_comp, testUnitLocus]
    grind
  have h_pre : (W (P.g * P.f)).preimage (j P.g) =
      (offClosedFibre (testSpec A R[X]) ⊔ testUnitLocus P.f).preimage
        (testUnitLocus (A := A) P.g).ι := by
    ext
    simp [W, j, range_comp, (injective_of_mono _).eq_iff, testUnitLocus]
    grind
  rw [← h_pre]
  exact D.isFiniteLerayHirsch_of_shortExact (relFreeAb.shortExact_triple (j P.g) (W (P.g * P.f))).2
    (D.isFiniteLerayHirsch_principal_open e L (P.g * P.f))
    (by simpa only [h_sup, W] using D.isFiniteLerayHirsch_principal_open e L P.g)

/-- Standard étale charts are good. A pair `U ⊆ Y` is good for the compared theory `D` if
`D.IsFiniteLerayHirsch` holds for `ℤ[Y]/ℤ[U]`: in particular
`w ↦ ∑ i, (w i restricted along g) · D.comparison i` is bijective on total Ext. Let `e` present
`R[X]` as the polynomial ring in `d` variables over `A`, and let `P = (f, g)` be a standard étale
pair over `R`. Assume `L`: the pair of the point and its part `offClosedFibre` away from the special
fibre is good for `D`. Then the pair of `Y = Spec (R[X] / f)[1 / g]` and `offClosedFibre Y` is
good. -/
lemma isFiniteLerayHirsch_standard_etale
    (L : D.IsFiniteLerayHirsch (relFreeAb (IdealFamily.ofMaximalIdeal (A := A)).topLocus))
    (P : StandardEtalePair R) (e : MvPolynomial (Fin d) A ≃ₐ[A] R[X]) :
    D.IsFiniteLerayHirsch (relFreeAb (offClosedFibre
      (testUnitLocus (AdjoinRoot.mk P.f P.g)).toFunctor)) := by
  -- The pairs `(y, x)` of `rootPairs P` map by `u` to the points `x` of `Spec R[X][1/g]` and by `v`
  -- to the points `(y, x - y)` of `Y × ℙ¹`. Both maps satisfy excision
  -- (`isFiniteLerayHirsch_iff_of_locally_bijective`), for subfunctors `U`, `V` with the same
  -- preimage; `U` is handled by `isFiniteLerayHirsch_offClosedFibre_sup_testUnitLocus_preimage`,
  -- and `isFiniteLerayHirsch_of_prod_projLine` descends from `V` to `Y`.
  let Y : TestOver A ⥤ Type 1 := (testUnitLocus (A := A) (AdjoinRoot.mk P.f P.g)).toFunctor
  let G : Subfunctor (testSpec A R[X]) := testUnitLocus P.g
  let U : Subfunctor G.toFunctor := (offClosedFibre _ ⊔ testUnitLocus P.f).preimage G.ι
  let V : Subfunctor (Y ⊗ projLineAlong (𝟭 _)) :=
    (offClosedFibre Y).preimage (fst ..) ⊔ (affineChart.whisker (ringOf (𝟭 _))).preimage (snd ..)
  let u : (rootPairs P).toFunctor ⟶ G.toFunctor := (rootPairs P).ι ≫ snd ..
  let v : (rootPairs P).toFunctor ⟶ Y ⊗ projLineAlong (𝟭 _) := rootPairsToProdLine P
  have u_surj : IsZariskiLocallyTop (ringOf (𝟭 _)) (.range u ⊔ U) := by
    intro c ψ m hm
    obtain hf | hf := em' (asAlgHom ψ.1 P.f ∈ m)
    · exact ⟨_, hf, fun _ _ h_unit ↦ .inr (.inr h_unit)⟩
    -- Otherwise `x` is a root of `f` modulo `m`, and it lifts to a root `y` in the test ring.
    have h_root_mod : (P.f.map ((asAlgHom ψ.1).comp CAlgHom).toRingHom).eval₂
        (Ideal.Quotient.mk m) ⟦asAlgHom ψ.1 X⟧ = 0 := by
      -- `erw`: the class `⟦x⟧` is `Ideal.Quotient.mk m x` only up to unfolding.
      erw [eval₂_map, ← hom_eval₂, ← hom_eval₂, eval₂_C_X, eq_zero_iff_mem.mpr hf]
    obtain ⟨y, hy, h_lift⟩ := c.property.exists_root_map_eq (f := Ideal.Quotient.mk m)
      (x := ⟦asAlgHom ψ.1 X⟧) (P.monic_f.map ((asAlgHom ψ.1).comp CAlgHom).toRingHom) h_root_mod
    let w := liftAlgHom P.f ((asAlgHom ψ.1).comp CAlgHom) y ((eval₂_eq_eval_map _).trans hy)
    exact exists_notMem_of_rootPairs w (asAlgHom ψ.1) (.inr ψ.2) m.one_notMem
      (Ideal.Quotient.eq.mp h_lift.symm)
      (fun _d _f _hw _hψ _h_unit h_mem ↦ .inl ⟨⟨_, h_mem⟩, rfl⟩) (by simp [w]) (by simp [w])
  -- On `rootPairs P`, `f x` is a unit exactly when `x - y` is.
  have h_preimage : V.preimage v = U.preimage u := by
    ext c ψ
    exact or_congr_right (isUnit_unimodularRow_affinePt_iff.trans ψ.property.1.isUnit_iff.symm)
  have excision_u : D.IsFiniteLerayHirsch (relFreeAb (U.preimage u)) ↔
      D.IsFiniteLerayHirsch (relFreeAb U) := by
    -- `u` is locally injective: two roots `y`, `y'` paired with the same `x` agree near `m`, unless
    -- `f x ∉ m`, when both pairs are locally in `U`.
    refine D.isFiniteLerayHirsch_iff_of_locally_bijective u u_surj fun c
      ⟨⟨⟨(w, ψ), hw, hw_C⟩, (χ, _), hχ, hχ_C⟩, rfl⟩ m hm ↦ ?_
    obtain hf | hf := em' (asAlgHom ψ.1 P.f ∈ m)
    · exact ⟨_, hf, fun _ _ h ↦
        .trans (relFreeAb.mk_eq_zero (.inr h)) (.symm (relFreeAb.mk_eq_zero (.inr h)))⟩
    have h_diff : asAlgHom w.1 (root _) - asAlgHom (c := c) χ.1 (root _) ∈ m := by
      -- `f x` divides both `x - y` and `x - y'`, and `f x ∈ m`.
      simpa using m.mem_of_dvd (hχ.dvd.sub hw.dvd) hf
    refine exists_notMem_of_rootPairs (asAlgHom χ.1)
      ((asAlgHom w.1).comp ((mkₐ P.f).restrictScalars A)) (.inl χ.2) m.one_notMem h_diff
      (fun _d f _hw _hψ _h_unit ⟨h_assoc, h_const⟩ ↦ ?_)
      (by simp) (fun r ↦ by simpa using (hχ_C r).trans (hw_C r).symm)
    -- `(y', y)` is locally in `rootPairs P`, so `f y = 0` divides `y - y'`: after `f` the roots
    -- `y`, `y'` agree, hence so do the two pairs and their classes.
    have h_roots_eq : f.hom.hom.comp (asAlgHom w.val) = f.hom.hom.comp (asAlgHom χ.val) := by
      refine algHom_ext' (AlgHom.ext fun r ↦ (h_const r).symm) ?_
      have h_f_zero : f.hom.hom (asAlgHom w.val (AdjoinRoot.mk P.f P.f)) = 0 := by simp
      exact sub_eq_zero.mp (h_assoc.eq_zero_iff.mp h_f_zero)
    exact congr(relFreeAb.mk _ ⟨(⟨⟨ofHom $h_roots_eq⟩, _⟩, _), _⟩)
  have excision_v : D.IsFiniteLerayHirsch (relFreeAb (V.preimage v)) ↔
      D.IsFiniteLerayHirsch (relFreeAb V) :=
    D.isFiniteLerayHirsch_iff_of_locally_bijective v
      (isZariskiLocallyTop_range_rootPairsToProdLine_sup P)
      (isZariskiLocallyTop_sameClassLocus_of_injective v V (rootPairsToProdLine_app_injective P))
  refine D.isFiniteLerayHirsch_of_prod_projLine (excision_v.mp ?_)
  rw [h_preimage, excision_u]
  exact D.isFiniteLerayHirsch_offClosedFibre_sup_testUnitLocus_preimage L P e

end ComparedTheory

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.SmoothBaseChange
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Charted varieties, and smooth base change from a valuation ring to its fraction field

From local charts to whole varieties, for cohomology computed on test rings.

* `New.Variety.algToBaseChange`, `New.Variety.isBijective_algToBaseChange`: the cohomology of the
  base change `Y_A` on all test rings agrees with that of `Y` on tests over `A`
  (`New.Variety.TestOver`).
* `New.Variety.ComparedTheory.mem_of_isClosedClass_of_isCharting`: a class of functors governed by
  `New.Variety.ComparedTheory.IsFiniteLerayHirsch` that contains the point contains every functor
  charted by pieces étale over tori (`New.Variety.IsCharting`).
* `New.Variety.isTestCohomEquiv_baseChangeTransition`: let `A` be a valuation ring of an algebraic
  closure `Ω` of `ℚ`, of residue characteristic `p ≠ ℓ`, and let `Y` be charted; then the mod `ℓ`
  cohomology of `Y_A` and of `Y_Ω` agree.

`D.IsFiniteLerayHirsch N` says that the cohomology of `N` with locally constant `ZMod ℓ`
coefficients is finite and computes that of the theory `D`. The functor
`relFreeAb (offClosedFibre X)` is `ℤ[X] / ℤ[U]`, where `U` consists of the points over the tests in
which the maximal ideal of `A` generates the unit ideal.

Notions from other files:
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.IsClosedClass`: A closed class P of functors D → Ab: (a) P contains every zero
  functor N (written `𝟙 N = 0`); (b) for a short exact sequence 0 → X₁ → X₂ → X₃ → 0 with X₁ in P,
  the middle term X₂ is in P exactly when the quotient X₃ is.
* `New.Variety.geomPoints`: The functor of points of the base change `X ×_R Ω` of a scheme `X` over
  `R`.

## Relation to the literature

Known result: Smooth base change, with restriction to the generic fibre bijective on cohomology.
Here it is proved for schemes that are covered by finitely many pieces étale over tori and are not
assumed proper. The base is the valuation ring of a place above p of an algebraic closure of Q, the
coefficients are the constant F_ℓ with ℓ invertible, and the result is deduced from proper base
change and duality on products of projective lines. Source: Artin, SGA 4 Exp. XV 2.1, XVI 1.2
(1973); Stacks Project Tag 0EYQ; for the route through the class of the diagonal, Zavyalov, Poincaré
duality in abstract 6-functor formalisms (arXiv 2301.03821) and Li-Reinecke-Zavyalov (arXiv
2410.08200).
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.nonZeroDivisors _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.PrimeSpectrum _root_.AlgebraicGeometry.PrimeSpectrum _root_.CommRingCat _root_.GRHReadable.Set _root_.Set _root_.Localization _root_.CategoryTheory.Localization _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Algebra.IsSmoothAt _root_.GRHReadable.New.Variety.Comparison

-- Several proofs below (the universal point of `isBijective_algToBaseChange`, the units in
-- `isBijective_restrict_restrictScalars_iff`) fail without this option.
set_option backward.isDefEq.respectTransparency false

variable {C : Type _} [Category C] {ℓ : ℕ} {R : CommRingCat} {A : Type} [CommRing A]
  [Algebra R A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A} (D : ComparedTheory g)

/-- Let `A` be a valuation ring (`PreValuationRing`) and a `k`-algebra in which `ℓ` is a unit, `D` a
compared theory along `g`, and `P` a closed class of functors on tests over `A` that contains
`ℤ[Hom(A, -)]` and holds at `ℤ[Y]`, for each functor `Y` on tests over `A`, exactly when
`D.IsFiniteLerayHirsch` holds for `ℤ[Y] / ℤ[offClosedFibre Y]`. If the functor `X` on `k`-algebras
is charted by some `V` (`New.Variety.IsCharting`: `V` is Zariski locally all of `X`, and `ℤ[V]` lies
in every closed class containing `ℤ[Spec R]` for each chart `R` of `X` étale over a torus), then `P`
holds at `ℤ[X]`, restricted to tests over `A`. -/
lemma ComparedTheory.mem_of_isClosedClass_of_isCharting [PreValuationRing A]
    {P : TestOver A ⥤ Ab → Prop} (hP : IsClosedClass P)
    (h_iff : ∀ {X : TestOver A ⥤ Type 1},
      P (freeAb X) ↔ D.IsFiniteLerayHirsch (relFreeAb (offClosedFibre X)))
    {k : Type} [CommRing k] [Algebra k A] {X : CommAlg k ⥤ Type 1}
    (hV : ∃ V : Subfunctor X, IsCharting (k := k) V)
    (h_pt : P (freeAb (reprBy (TestOver.ofSelf A)))) :
    P (freeAb ((ι _ ⋙ restrictAlg k A) ⋙ X)) := by
  -- Reduce from `X` to `V`, from `V` to affine charts, from a chart to a finite cover by standard
  -- étale pieces; for these `ComparedTheory.isFiniteLerayHirsch_standard_etale` applies. `P` is
  -- local: by excision (`ComparedTheory.isFiniteLerayHirsch_iff_of_locally_bijective`) it passes
  -- from `U` to `Y` if `U` is locally all of `Y`.
  have of_cover {Y : TestOver A ⥤ Type 1} (U : Subfunctor Y)
      (hU : IsZariskiLocallyTop (ringOf (𝟭 _)) U)
      (h_mem : P (freeAb U.toFunctor)) : P (freeAb Y) := by
    -- A point of `U` lies in the range of `U.ι`.
    have h_cover : IsZariskiLocallyTop (ringOf (𝟭 _)) (.range U.ι ⊔ offClosedFibre Y) := by
      intro t y m hm
      refine (hU t y m hm).imp fun _ ↦ .imp_right fun h_in_U B f hf ↦ ?_
      simp [show Y.map f y ∈ U.obj B from h_in_U B f hf]
    have h_inj : IsZariskiLocallyTop (ringOf (𝟭 _)) (sameClassLocus U.ι (offClosedFibre Y)) :=
      isZariskiLocallyTop_sameClassLocus_of_injective _ _ fun _ ↦ Subtype.val_injective
    exact h_iff.2 ((D.isFiniteLerayHirsch_iff_of_locally_bijective U.ι h_cover h_inj).1
      (h_iff.1 h_mem))
  -- `V` is locally all of `X`, and `ℤ[V]` lies in every closed class that contains its charts.
  obtain ⟨V, hV_local, hV_charts⟩ := hV
  refine of_cover (V.whisker _) (hV_local.whisker _)
    (hV_charts _ (hP.comap (restrictAlong _)) fun chart _ ↦ ?_)
  -- On tests over `A` the chart is represented by its base change `B`, a smooth `A`-algebra.
  let B := CommAlgCat.of A (A ⊗[k] chart.coordRing)
  suffices hB : P (freeAb (testSpec A B)) from
    (hP.comap (restrictAlong (ι _))).freeAb_of_bijective
      (Y := restrictAlg k A ⋙ reprBy chart.coordRing) _
      (pointMap_algBaseChange_unit_bijective _) hB
  -- For each prime `x` there is `a x ∉ x` with `B[1/(a x)]` standard étale over the polynomial ring
  -- `S = MvPolynomial (Fin (d x)) A`; finitely many of the unit loci of the `a x` cover `Spec B`.
  -- `ha x : a x ∉ x`; `algebra_x`, `tower_x` make `Away (a x)` an algebra over the polynomial ring
  -- `MvPolynomial (Fin (d x)) A`, standard étale by `h_etale x`.
  choose a ha d algebra_x tower_x h_etale using fun x : PrimeSpectrum B ↦
    exists_isStandardEtale_mvPolynomial (R := A) (p := x.asIdeal)
  obtain ⟨s, hs⟩ :
      ∃ s : Finset (PrimeSpectrum B), ⋃ x ∈ s, (basicOpen (a x) : Set (PrimeSpectrum B)) = ⊤ :=
    CompactSpace.elim_nhds_subcover _ fun x ↦ isOpen_basicOpen.mem_nhds (ha x)
  -- Every `B[1/(a x * f)]` is again standard étale over `S`, so it is `(S[X]/E.f)[1/E.g]` for a
  -- standard étale pair `E`, and `S[X]` is again a polynomial ring over `A`.
  have h_piece (x : PrimeSpectrum B) (f : B) : P (freeAb (testUnitLocus (a x * f)).toFunctor) := by
    have h_etale_x : IsStandardEtale (MvPolynomial (Fin (d x)) A) (Away (a x)) := h_etale x
    obtain ⟨⟨E⟩⟩ :
        IsStandardEtale (MvPolynomial (Fin (d x)) A) (Away (algebraMap B (Away (a x)) f)) :=
      .of_isLocalizationAway (algebraMap B (Away (a x)) f)
    have h_std : P (freeAb (testUnitLocus (AdjoinRoot.mk E.f E.g)).toFunctor) :=
      h_iff.2 (D.isFiniteLerayHirsch_standard_etale
        (h_iff.1 (hP.freeAb_of_bijective _ pointMap_ofSelf_bijective h_pt)) _
        (MvPolynomial.finSuccEquiv A (d x)))
    -- Both unit loci are represented by localisations, and these are isomorphic over `A`.
    let iso := CommAlgCat.isoMk ((E.equivRing.trans E.equivAwayAdjoinRoot).restrictScalars A)
    let e : (testUnitLocus (AdjoinRoot.mk E.f E.g)).toFunctor ⟶
        (testUnitLocus (a x * f)).toFunctor :=
      (testUnitLocus.nonempty_iso_away _).some.inv ≫ (ι _).whiskerLeft (reprMap iso.hom) ≫
        (testUnitLocus.nonempty_iso_away _ _).some.hom
    exact (hP.iff_of_isIso (freeAb.map e)).1 h_std
  refine of_cover (⨆ x : s, testUnitLocus (a x)) (fun t φ m hm ↦ ?_) ?_
  · -- The prime of `B` below `m` misses `a x` for some `x ∈ s`.
    obtain ⟨x, hx, h_unit⟩ := iUnion₂_eq_univ_iff.1 hs (comap φ.down.hom'.toRingHom ⟨m, hm.isPrime⟩)
    refine ⟨_, h_unit, fun B' f hf ↦ ?_⟩
    -- After `f` the point lies in the unit locus of `a x`, one of the pieces of the union.
    aesop
  · -- Mayer–Vietoris (`IsClosedClass.freeAb_iSup`): the unit loci of the `a x * f` form a family
    -- that is closed under intersection, so `P` passes to finite unions.
    refine hP.freeAb_iSup (range fun y : PrimeSpectrum B × B ↦ testUnitLocus (a y.1 * y.2)) ?_ ?_
      fun x ↦ ⟨(x, 1), by simp⟩
    · exact Set.forall_mem_range.2 fun y ↦ h_piece y.1 y.2
    · rintro _ ⟨⟨x, f⟩, rfl⟩ _ ⟨⟨y, f'⟩, rfl⟩
      -- The unit locus of a product is the intersection of the unit loci.
      have h_inf : (testUnitLocus (a x * (f * a y * f')) : Subfunctor (testSpec A B)) =
          testUnitLocus (a x * f) ⊓ testUnitLocus (a y * f') := by
        simp [Subfunctor.ext_iff, funext_iff, Set.ext_iff, testUnitLocus, and_assoc]
      exact ⟨(x, f * a y * f'), h_inf⟩

/-- Let `A` be a valuation ring of `Ω` (a `ClosurePlace`) with the prime `p` in its maximal ideal,
and `ℓ` a unit in `A`. For a functor `X` on tests over `A`, restriction of the mod `ℓ` cohomology
from tests over `A` to tests over `Ω` (`New.Variety.TestOver.restrictScalars`) is bijective on
`ℤ[X]` exactly when `ℤ[X] / ℤ[offClosedFibre X]` has no cohomology. -/
lemma isBijective_restrict_restrictScalars_iff {A : ClosurePlace} {p : ℕ} [Fact p.Prime]
    (hp : A.valuation p < 1) [InvertsPrime A ℓ] {X : TestOver A ⥤ Type 1} :
    (Comparison.restrict (TestOver.restrictScalars A Ω)
      (locConstAlong (𝟭 (TestOver A)))).IsBijective
        (𝟙 (TestOver.restrictScalars A Ω ⋙ freeAb X)) ↔
      ∀ n : ℕ,
        Subsingleton (H (relFreeAb (offClosedFibre X)) (locConstAlong (𝟭 (TestOver A))) n) := by
  let κ := Comparison.restrict (TestOver.restrictScalars A Ω) (locConstAlong (𝟭 (TestOver A)))
  -- In an `Ω`-algebra `p` is a unit, so every point of `X` over it lies in `offClosedFibre X`.
  let u : TestOver.restrictScalars A Ω ⋙ X ⟶ κ.functor ⋙ (offClosedFibre X).toFunctor :=
    { app c := ↾fun x ↦
        ⟨x, eq_top_of_isUnit_mem _ (mem_map_of_mem _ ((A.valuation_lt_one_iff p).2 hp))
          ((NeZero.ne (p : Ω)).isUnit.map (algebraMap Ω c.1))⟩ }
  -- Conversely, if a test `c` carries a point of `offClosedFibre X`, nonzero elements of `A` are
  -- units in `c` (rank one), so `A → c` extends to `Ω` in exactly one way;
  -- `hasUniversalPoints_structurePt` gives the test `B` over `Ω` that is universal under `c`.
  have h_univ : κ.HasUniversalPoints u := fun c y ↦ by
    have h_unit (a : A⁰) : IsUnit (algebraMap A c.1 a) := by
      -- (`using!`: the ring of `c` appears once as `c` and once as `(TestOver.toTest A).obj c`)
      simpa [map_span] using! eq_top_mono
        ((map_mono (maximalIdeal_le_radical_span hp a)).trans (map_radical_le _)) y.2
    obtain ⟨B, x, s, -, h_uniq, h_bij⟩ :=
      hasUniversalPoints_structurePt A Ω c
        ⟨⟨CommAlg.homOfRingHom _ (IsLocalization.lift_eq h_unit)⟩⟩
    refine ⟨B, _, s, rfl, fun d z f h_zf ↦ ?_, h_bij⟩
    -- Two `A`-algebra maps out of the fraction field `Ω` agree, so the lift followed by `f` is the
    -- structure map of `d`; `g` is the factorisation that this gives.
    obtain ⟨g, ⟨-, hg_comp⟩, hg_uniq⟩ :=
      h_uniq d ⟨⟩ f congr(⟨⟨CommAlgCat.ofHom $(IsLocalization.algHom_ext A⁰ (by ext))⟩⟩)
    -- `h_zf` says that `z` is the image of `y` under `f`.
    obtain rfl : z = X.map f y.val := congrArg Subtype.val h_zf
    refine ⟨g, ⟨?_, hg_comp⟩, fun g' ⟨_, hg'_comp⟩ ↦ hg_uniq g' ⟨rfl, hg'_comp⟩⟩
    -- `X.map g (X.map s y) = X.map (s ≫ g) y = X.map f y = z`. What is left holds by definition:
    -- `(TestOver.restrictScalars A Ω ⋙ X).map g` is `X.map` of
    -- `(Comparison.restrict _ _).functor.map g`.
    rw [← hg_comp, X.map_comp_apply]
    rfl
  -- So `κ` is bijective on `X` iff `offClosedFibre X ⊆ X` is an equivalence iff the quotient is
  -- acyclic.
  calc κ.IsBijective (𝟙 (κ.functor ⋙ freeAb X))
    _ ↔ IsCohomEquiv (locConstAlong (𝟭 _)) (freeAb.map (offClosedFibre X).ι) := by
      refine (h_univ.isBijective.trans_iff (c := .id _) ?_).trans isCohomEquiv_iff_isBijective.symm
      -- `u` followed by the inclusion of `offClosedFibre X` is the identity
      exact freeAb.hom_ext fun _ _ ↦ rfl
    _ ↔ ∀ n, Subsingleton (H (relFreeAb (offClosedFibre X)) (locConstAlong (𝟭 _)) n) :=
      relFreeAb.isCohomEquiv_iff_subsingleton_rel _

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cyclotomic.Kolyvagin.DerivativeCocycles
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Representation end GRHReadable.Representation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kolyvagin's derivative cocycles from Gauss sums, for one set of primes

The main result, `New.OddPart.exists_isKolyvaginSystem`, constructs Kolyvagin's cocycles `κ S` with
values in `O/lⁿ` from the Jacobi-type quotients `J` of `New.OddPart.exists_isJacobiFamily`. One
takes `lⁿ`-th roots `y` of `J`, forms the roots of unity `γ y / (g γ g⁻¹) y`, applies the derivative
operators at the primes of `S` and sums against `aᵉ ψ(a)`. The local properties are read modulo a
place, where roots of unity of order prime to it stay distinct.

* `New.OddPart.IsKolyvaginSystem`: the properties of the cocycles `κ S`.
* `New.OddPart.exists_isKolyvaginSystem`: a Kolyvagin system exists.
* `New.OddPart.derivativeSum`: the derivative operators followed by the character sum.

Conventions: `Ω = ℚ̄` is an algebraic closure of `ℚ`, and its places are valuation subrings
(`ClosurePlace`); `DiscreteUnits Ω` is `Ω^×` written additively, so `n • u` is `uⁿ`, and
`galUnitsRep g` is the action of `g` on it; `New.QZ.ofZMod M a` is `a/M` in `ℚ/ℤ`;
`QuotSpan (l ^ n : O)` is `O/lⁿ`; `floorDiff c x` is `⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋`, where `⟨x⟩` is the
representative of `x` in `[0, 1)`.

Notions from other files:
* `New.OddPart.principalUnits B`: the units of `Ω` congruent to `1` modulo the maximal ideal of `B`,
  as an additive subgroup of `DiscreteUnits Ω`.
* `New.IsFrob B q σ`: `σ` stabilises `B`, and `σ x ≡ x ^ q` modulo the maximal ideal of `B` for
  every `x` in `B`; for `q = 1` this says that `σ` lies in the inertia group of `B`.
* `New.rootPowHom Ω m`: the map `ℤ/m → Ω^×`, `t ↦ ζᵗ`, for a fixed primitive `m`-th root of unity
  `ζ`; it is injective, and its image is the set of `m`-th roots of unity.
* `New.cyclotomicPowDirichlet l e ψ`: the character `cycᵉ ψ` of `Gal(ℚ̄/ℚ)` with values in `Oˣ`,
  where `cyc` is the `l`-adic cyclotomic character.

## Relation to the literature

Known result: Kolyvagin's derivative classes of the Euler system of Gauss sums. Here the classes
carry a Tate twist and a Dirichlet character and are cocycles over the rationals that vanish at one
fixed element. Their ramification, the relation between Frobenius and inertia, and the link between
the bottom class and the Stickelberger element are also covered. Source: K. Rubin, Kolyvagin's
system of Gauss sums, Arithmetic Algebraic Geometry (Texel 1989), Progr. Math. 89, 1991, 309-324;
with a Tate twist: G. Banaszak, W. Gajda, Euler systems for higher K-theory of number fields, J.
Number Theory 58 (1996).
-/

namespace New.OddPart

open _root_.GRHReadable.New.QZ _root_.GRHReadable.Finset _root_.Finset _root_.MulAut _root_.GRHReadable.Function _root_.Function _root_.ZMod _root_.NeZero _root_.GRHReadable.New.DiscreteUnits _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Representation _root_.Representation _root_.Multiplicative _root_.GRHReadable.New.Selmer

section

variable {O : Type} [CommRing O] {B : ClosurePlace} {g : Gal(Ω/ℚ)} {u : DiscreteUnits Ω}
  {m a M N l n e : ℕ} [NeZero m] [NeZero N] [Fact l.Prime] [Algebra ℤ_[l] O]
  {ψ : DirichletCharacter O N} [Algebra (ZMod (l ^ n)) (QuotSpan (l ^ n : O))]
  {L : ∀ q : Nat.Primes, (ZMod q)ˣ →* Multiplicative (ZMod (l ^ n))}
  {S : Finset Nat.Primes} {d f : Nat.Primes → ZMod (l ^ n)} {G G' : QZ → ZMod (l ^ n)}
  {γ : Gal(Ω/ℚ)} {q : Nat.Primes} {τ φ : Gal(Ω/ℚ)} {Y : ZMod q → DiscreteUnits Ω}
  {y : DiscreteUnits Ω} {v : (ZMod q)ˣ} {lg : (ZMod q)ˣ → ℤ}

lemma mem_principalUnits_iff {x : DiscreteUnits Ω} :
    x ∈ principalUnits B ↔ B.valuation ((x.toMul : Ω) - 1) < 1 :=
  Iff.rfl

end

end New.OddPart
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.CuspidalTypes
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cuspidal types, multiplicity-free sums and the Hodge–Tate cocharacter

The file proves four results on unitary groups and Galois representations. Here `O_w` is the ring of
integers at a place `w` of `E` with uniformiser `ϖ`, and `χ` is the cyclotomic character.

## Main definitions and results

* `New.Variety.exists_isCuspidalType`: a character of `1 + ϖ M_N(O_w)`, trivial on
  `1 + ϖ² M_N(O_w)`, that is nontrivial on every unipotent radical. It is
  `k ↦ exp (2πi u (tr (b (k - 1))))` for an integral matrix `b` with irreducible characteristic
  polynomial modulo `w` and an additive character `u : E_w / ϖ² → ℚ/ℤ` with `u ϖ ≠ 0`.
* `New.Variety.exists_levelGU_invTransposeGL_le`: an open subgroup that contains the integral points
  trivial at a finite set `S` of places contains a principal level `𝔑` (up to inverse transpose).
  The primes of `𝔑` are those of a given `N` and of a set `B` meeting each pair `w, w̄` of `S`.
* `New.GaloisRep.exists_rep_span_diagonal`: Galois representations `ρ τ`, one for each embedding `τ`
  of `E` in `ℂ`, combine into one representation `r`. This `r` is multiplicity free (the span of its
  image contains the diagonal matrices) and has the prescribed integers among its Hodge–Tate jumps
  at every `τ`. It is built from the semisimplification of the sum of the `ρ τ`, keeping each
  irreducible constituent once.
* `New.Period.aeval_cocharacter_eq_zero`: let `x i ∈ ℂ_p` and integers `κ i` be given. A polynomial
  over `ℂ_p` that vanishes at `(χ(g) ^ (-κ i) g(x i))_i` for all `g ∈ G_p` near `1` also vanishes at
  `(T ^ (κ i) x i)_i`, with `T` the variable of the Laurent polynomials over `ℂ_p`.

Notions from other files:
* `New.localCongruence n w m`: the subgroup of `GL_n(E_w)` of integral matrices congruent to `1`
  modulo `ϖ ^ (m + 1)`; so `m = 0` gives `1 + ϖ M_n(O_w)` and `m = 1` gives `1 + ϖ² M_n(O_w)`.
* `New.stdLevel E n`: the integral points of the finite adelic unitary group, the stabiliser of
  `Ô ^ n`.
* `New.Variety.IsCuspidalType`: for every idempotent matrix ε ≠ 0, 1, the character is nontrivial on
  the elements of its group that lie in 1 + εM_n(1 − ε).
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1;
  `New.Gf.trivialOn n S` is the subgroup of elements with component 1 at every place of `S`.
* `New.Period.hodgeTateMaps`: The γ-semilinear maps f : T → ℂ_ℓ with f(gx) = χ(g)^(−u)·g f(x) for g
  near 1; their dimension is the multiplicity `New.Period.jump` of the jump u at γ.

## Relation to the literature

Known result: The Hodge-Tate cocharacter lies in the algebraic monodromy group. It is stated on
coordinates in C_p as the fact that a polynomial that vanishes at the cyclotomically twisted Galois
translates of a point, near the identity, vanishes along the one-parameter torus. No algebraic
groups or Tannakian categories are used. Source: Serre, Groupes algébriques associés aux modules de
Hodge-Tate, Astérisque 65 (1979), §1; Sen, Ann. of Math. 97 (1973).

See also `Lib.GaloisRep.WeightCongruence`, `Lib.Adelic.Unitary.CongruenceLevels` and
`Lib.GaloisRep.Main.OddRank`.
-/

/-! ## Existence of a cuspidal type and of a principal level -/

namespace New.Variety

open _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing _root_.Valued _root_.GRHReadable.New.Gf _root_.FiniteField _root_.IsDedekindDomain.HeightOneSpectrum _root_.QuotientAddGroup _root_.GRHReadable.New.QZ _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Ideal _root_.Ideal _root_.Fintype _root_.IsPrime _root_.Ideal.IsPrime _root_.NumberField

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] (w : FinPlace E)

/-- Let `H` be an open subgroup of the finite adelic unitary group `Gf E n` that contains every
element of `stdLevel E n` (the stabiliser of the standard lattice) that is trivial at each place of
`S`, and suppose each `w ∈ S` has `w` or its conjugate in `B`. Then for every `N : 𝓞 E` there is a
multiple `𝔑` of `N` that (a) lies in exactly the primes that contain `N` or belong to `B`, and (b)
satisfies `u ∈ H` whenever the inverse transpose of `u` lies in `levelGU n 𝔑`, the group of
similitudes in `GL_n(Ô E)` congruent to `1` modulo `𝔑`. -/
lemma exists_levelGU_invTransposeGL_le [IsCMField E] {H : Subgroup (Gf E n)} (hH : H.IsOpen)
    {S B : Finset (FinPlace E)} (hS : stdLevel E n ⊓ trivialOn n S ≤ H)
    (hB : ∀ w ∈ S, w ∈ B ∨ star w ∈ B) (N : 𝓞 E) :
    ∃ 𝔑 : 𝓞 E,
      N ∣ 𝔑 ∧
      (∀ w : FinPlace E, 𝔑 ∈ w.asIdeal ↔ N ∈ w.asIdeal ∨ w ∈ B) ∧
      ∀ u : Gf E n, invTransposeGL u.val ∈ levelGU n 𝔑 → u ∈ H := by
  -- By compactness there are exponents `k w` such that an integral point lying in
  -- `localCongruence n w (k w)` at every `w ∈ B` belongs to `H`: the compact image of
  -- `stdLevel ∖ H` in the components at `B` misses `1`, hence misses a box of neighbourhoods of
  -- `1`.
  obtain ⟨k, hk⟩ :
      ∃ k : B → ℕ, ∀ g ∈ stdLevel E n,
        (∀ w : B, g.atPlace w.val ∈ localCongruence n w.val (k w)) → g ∈ H := by
    let comp (g : Gf E n) (w : B) : GL n (LocField w.val) := g.atPlace w
    have h_closed : IsClosed (comp '' (stdLevel E n \ H)) :=
      ((isCompact_stdLevel.diff hH).image
        (continuous_pi fun w : B ↦ continuous_atPlace w.val)).isClosed
    -- An integral point that is `1` at every place of `B` is `1` at every place of `S`, since `w`
    -- or `star w` lies in `B`; so it lies in `stdLevel E n ⊓ trivialOn n S ≤ H`.
    have h_one : 1 ∉ comp '' (stdLevel E n \ H) := by
      rintro ⟨g, ⟨hg_int, hg_not⟩, hg_one⟩
      have hg_B (w : FinPlace E) (hw : w ∈ B) : g.atPlace w = 1 := congrFun hg_one ⟨w, hw⟩
      refine hg_not (hS ⟨hg_int, ?_⟩)
      suffices hg_S : ∀ w ∈ S, g.atPlace w = 1 by simpa [trivialOn] using hg_S
      intro w hw
      rcases hB w hw with hw_B | hw_star
      · exact hg_B w hw_B
      · grind [atPlace_star_eq_one_iff]
    obtain ⟨t, ht, h_box⟩ : ∃ t : (w : B) → Set (GL n (LocField w.val)),
        (∀ w : B, IsOpen (t w) ∧ (1 : (w : B) → GL n (LocField w.val)) w ∈ t w) ∧
        Set.univ.pi t ⊆ (comp '' (stdLevel E n \ H))ᶜ :=
      isOpen_pi_iff'.mp h_closed.isOpen_compl 1 h_one
    have h_exists_k (w : B) :
        ∃ m : ℕ, (localCongruence n w.val m : Set (GL n (LocField w.val))) ⊆ t w :=
      (eventually_localCongruence_subset ((ht w).1.mem_nhds (ht w).2)).exists
    choose k hk using h_exists_k
    refine ⟨k, fun g hg h_near ↦ ?_⟩
    by_contra hg_not
    exact h_box (fun w _ ↦ hk w (h_near w)) ⟨g, ⟨hg, hg_not⟩, rfl⟩
  -- A positive power of `∏ w ^ (k w + 1)` is principal, generated by `y`; take `𝔑 = N * y`.
  obtain ⟨m, hm, y, hy⟩ :
      ∃ m ≠ 0, ∃ y : 𝓞 E, (∏ w : B, w.val.asIdeal ^ (k w + 1)) ^ m = span {y} :=
    exists_ideal_pow_eq_span_singleton _
  have hy_mem (w : FinPlace E) : y ∈ w.asIdeal ↔ w ∈ B := by
    simp [← span_singleton_le_iff_mem, ← hy, prod_le, pow_le_iff, hm,
      IsMaximal.out.le_iff_eq ne_top', asIdeal_injective.eq_iff]
  have hy_val (w : B) : v (algebraMap E (LocField w.val) y) ≤ .exp (-(k w).succ) := by
    rw [v_algebraMap_eq_intValuation, intValuation_le_pow_iff_dvd, ← hy]
    exact (Finset.dvd_prod_of_mem (fun w' : B ↦ w'.val.asIdeal ^ (k w' + 1))
      (Finset.mem_univ w)).pow hm
  refine ⟨N * y, dvd_mul_right N y, fun w ↦ ?_, ?_⟩
  · -- The primes of `N * y` are those of `N` and those of `y`.
    simp [mul_mem_iff_mem_or_mem, hy_mem]
  · -- `invTransposeGL u` is the transpose of `u⁻¹`, so we show `u⁻¹ ∈ H`.
    intro u hu
    obtain ⟨-, hu_int, hu_cong⟩ : invTransposeGL u.val ∈ GU E n ∧ u.val ∈ intGL n (Ô E) ∧
        ∀ (i j : n) (w : FinPlace E),
          v ((invTransposeGL u.val).val i j w - (if i = j then (1 : 𝔸f E) else 0) w) ≤
            v (algebraMap (𝓞 E) (𝔸f E) N w) * v (algebraMap (𝓞 E) (𝔸f E) y w) := by
      simpa [levelGU, congruenceGL, Subgroup.ofDiv, Matrix.one_apply, exists_eq_mul_iff_v_le]
        using hu
    have h_int : u⁻¹ ∈ stdLevel E n := inv_mem (show u ∈ stdLevel E n from hu_int)
    refine inv_mem_iff.mp (hk _ h_int fun w ↦ ⟨mem_stdLevel_iff.mp h_int w, fun i j ↦ ?_⟩)
    calc v (((u⁻¹.atPlace w).val - 1) i j)
      _ ≤ v (algebraMap E (LocField w.val) N) * v (algebraMap E (LocField w.val) y) := by
        -- the entry of `u⁻¹` at `w` is that of `(u at w)⁻¹` only after unfolding `atPlace`
        simpa [← evalAt_apply, eq_comm, -coe_units_inv] using! hu_cong j i w
      _ ≤ .exp (-(k w).succ) := mul_le_of_le_one_of_le (coe_algebraMap_mem ..) (hy_val w)

end New.Variety

/-!
## Multiplicity-free sums of irreducible constituents with all jumps

`New.GaloisRep.IsSphericalAbove r R J w P` says three things at every place over `w`. The
representation `r` is unramified (crystalline above `ℓ`). `R` relates the multiplicity of each
integer in `J τ` to its multiplicity as a jump at `τ`. `P` kills geometric Frobenius. With
`R = OccursIn` the middle condition reads: every element of `J τ` occurs as a jump.
-/

/-! ## The Hodge–Tate cocharacter and the Zariski closure of the image -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.GaussValuation
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Gauss valuation of a polynomial over the ring of integers of ℚ̄_ℓ

The function `New.ellVal` agrees with the valuation `v` only on integral elements of `ℚ̄_ℓ`, so
almost everything is stated over their ring `ℤ̄_ℓ`. The first sections collect the rules of `v`
there and show that monic polynomials split, that every nonnegative rational number is the valuation
of some element, and that the residue field is algebraically closed. For a rational number `ρ ≥ 0`,
called the radius, and `g = ∑ y_i Y ^ i` put `v_ρ(g) = min_i (v(y_i) + ρ i)`.

* `New.Selmer.gaussVal`, `New.Selmer.gaussVal_le_eval`: `v(g(y)) ≥ v_ρ(g)` if `v(y) ≥ ρ`.
* `New.Selmer.exists_forall_ellVal_eval_eq_gaussVal`: for finitely many polynomials equality holds
  at one such point.
* `New.Selmer.gaussVal_mul`, `New.Selmer.gaussVal_eq_add_sum_roots`: `v_ρ` is additive on products,
  and it is given by `v₀(g)` and the valuations of the integral roots.
* `New.Selmer.exists_one_add_pow_eq`: a solution of `(1 + x') ^ j = 1 + x` of large valuation.
* `New.Selmer.le_ellVal_geom_sum`, `New.Selmer.ellVal_pow_sub_one_le`: bounds for the valuations of
  geometric sums of elements near `1` and of `ζ ^ j - 1` for roots of unity `ζ` of `ℓ`-power order.

Notions from other files:
* `New.ellVal`: the valuation `v` on `ℚ̄_ℓ` with `v ℓ = 1`, cut off below at `0`; `New.intQpBar ℓ`
  is the ring `ℤ̄_ℓ` of integral elements, and `x.1` is `x` as an element of `ℚ̄_ℓ`.
* `New.ThePrime ℓ`: `ℓ` is prime.

## Relation to the literature

Known result: Gauss norms and Gauss's lemma for polynomials over the integral elements of ℚ̄_ℓ.
Source: Bosch, Güntzer, Remmert, Non-Archimedean Analysis.
-/

noncomputable section

namespace New.Selmer

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing

open scoped _root_.GRHReadable.NNReal _root_.NNReal _root_.ENNReal _root_.NNRat

variable {ℓ : ℕ} [ThePrime ℓ] {ι : Type*} {ρ ρ' : ℚ≥0}

/-! ### The valuation on integral elements -/

lemma ellVal_eq_top_iff {x : PadicAlgCl ℓ} : ellVal x = ⊤ ↔ x = 0 := by
  simp [ellVal]

/-! ### Roots of monic polynomials -/

/-! ### The Gauss valuation -/

/-! ### The Gauss valuation and the roots -/

/-! ### Powers of elements near `1`, geometric sums and roots of unity -/

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.HeckeTower.Model
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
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

variable {E : Type}
  [Field E]
  [NumberField E]
  [IsCMField E]
  {n : Type}
  [Fintype n]
  [DecidableEq n]
  {𝔑 : 𝓞 E}
  {d₀ : ℕ}
  [HasQuadSubfield d₀ E]
  {k W : Type}
  [CommRing k]
  [AddCommGroup W]
  [Module k W]
  {π : Representation k (GL n (𝔸f E)) W}
  {w : SplitFinPlace E}
  (g : GL n (LocField w.1))
  {x : W}

/-! ### The level, place by place -/

/-- For `𝔑 ≠ 0`, the preimage of the principal level K(𝔑) under `conjAtSplit w` is open in
`GL_n(E_w)`. -/
lemma isOpen_comap_conjAtSplit (h𝔑 : 𝔑 ≠ 0) :
    IsOpen ((levelGU n 𝔑).comap (conjAtSplit w)).carrier := by
  have h_cont : Continuous (conjAtSplit (n := n) w) := .of_coeHom_comp
    (Units.continuous_coe_inv.comp (continuous_ofSplitPlace w.2).subtype_val).matrix_transpose
  exact .and (by simp) ((isOpen_congruenceGL_span h𝔑).preimage h_cont)

/-! ### The Hecke elements -/

end

open _root_.LinearMap _root_.Submodule

/-! ### The operators on the base of a model -/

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


