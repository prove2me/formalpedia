-- Prove2me | Definitions.hex_fb.hex_1a.Def_GRHReadableT077
-- name    : GRHReadableT077
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:24:17.244771+00:00
-- url     : https://prove2.me/theorems/fb1a5dfa-e3f7-5e5e-ace2-27a9f8c70592
-- title:
--   Definitions bundle GRHReadableT077 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 98 declarations of that development: 28 definitions, 3 inductive types or structures, 2 instances and 65 theorems. The definitions and types are `GRHReadable.New.AlgHeckeChar.avatar`, `GRHReadable.New.CoeffRing.normLength`, `GRHReadable.New.CoeffRing.uniformizer`, `GRHReadable.New.Exchange.hyperbolicSum`, `GRHReadable.New.Exchange.splittingOfGram`, `GRHReadable.New.IsHCParam`, `GRHReadable.New.Period.PadicRep`, `GRHReadable.New.Space.Form`, `GRHReadable.New.Space.Splitting.centreCoeff`, `GRHReadable.New.Space.Splitting.comp`, `GRHReadable.New.Space.Splitting.siegelParabolic`, `GRHReadable.New.Space.Splitting.symm`, `GRHReadable.New.Space.formRep`, `GRHReadable.New.Space.formSubmodule`, `GRHReadable.New.Space.rapidFunctions`, `GRHReadable.New.ThetaObject.TorusModel`, `GRHReadable.New.ThetaObject.TorusModel.π`, `GRHReadable.New.Variety.AnalyticFamily`, `GRHReadable.New.Variety.AnalyticFamily.ballPoint`, `GRHReadable.New.Variety.SplitFinPlace`, `GRHReadable.New.Variety.ballPeriod`, `GRHReadable.New.Variety.conjAtSplit`, `GRHReadable.New.Variety.dualComponent`, `GRHReadable.New.Variety.entryConj`, `GRHReadable.New.Variety.levelGU`, `GRHReadable.New.blockDiagonalAlgHom`, `GRHReadable.New.decreasingPosition`, `GRHReadable.New.gramForm`, `GRHReadable.New.hcParameter`, `GRHReadable.New.highestVector`, `GRHReadable.New.vecToMatrix`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.Basic`, `Lib.Adelic.Witt.IwasawaDecomposition`, `Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction`, `Lib.GLn.SchurModule.GramMatrix`, `Lib.GLn.SchurModule.SchurOrthogonality`, `Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations`, `Lib.General.NumberTheory.PadicLimitsValuation`, `Lib.PadicHodge.Characters`, `Lib.PadicHodge.Limit.CrystallineLimit`, `Lib.Shimura.HeckeTower.HeckeData`, `Lib.Shimura.HeckeTower.Model`, `Lib.Shimura.Uniformisation.BallModel`, `Lib.Shimura.Uniformisation.TorusModel`, `Lib.Weil.DualPair.Defs`, `Lib.Weil.MixedModel.IsotropicSplitting`, `Lib.Weil.MixedModel.RealTheta`, `New.Spanning.Unfolding.BesselLevelStructure`.
--
--   **Imports.** It imports the bundles `GRHReadableT060`, `GRHReadableT061`, `GRHReadableT062` and `GRHReadableT063` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT091`, `GRHReadableT092`, `GRHReadableT093`, `GRHReadableT094`, `GRHReadableT095`, `GRHReadableT097`, `GRHReadableT098`, `GRHReadableT099`, `GRHReadableT100`, `GRHReadableT101`, `GRHReadableT102`, `GRHReadableT103`, `GRHReadableT104`, `GRHReadableT105` and `GRHReadableT106`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_e6.hex_da.Def_GRHReadableT060
import Definitions.hex_b1.hex_73.Def_GRHReadableT061
import Definitions.hex_44.hex_21.Def_GRHReadableT062
import Definitions.hex_21.hex_fe.Def_GRHReadableT063

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.Basic
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Automorphic forms on adelic unitary groups, the Petersson product and rapid decay

This file studies functions on the adelic unitary group G = G_∞ × G_f of a hermitian space V over E
with signs s. Here Γ = `V.Γ` is its group of rational points, and `V.quotMeasure` is the measure for
integrals over Γ\G. The forms of type e (see `New.Space.IsForm` below) make up an inner product
space under the Petersson product and carry an action of G_f. The height `New.Space.height` is the
inverse of the first minimum `New.Space.firstMinimum`, cut off at `1`. Moderate growth and rapid
decay are measured against the height, and the rapidly decaying automorphic functions form a
subrepresentation. When Γ is cocompact, in particular when all signs of V are equal, every
automorphic function has rapid decay.

## Main definitions and results

* `New.Space.IsAutomorphic`: continuous, left Γ-invariant functions with a level.
* `New.Space.IsForm`: bounded automorphic functions that are fixed by convolution with a kernel e if
  e is integrable (for e not integrable this condition is empty). A form is bounded and measurable
  (`IsBoundedMeasurable`, which follows from bounded and continuous), hence lies in L²(Γ\G).
* `New.Space.Form`: the space of these forms, an inner product space under the Petersson product
  `New.Space.petersson`, with the action `New.Space.formRep` of G_f.
* `New.Space.rapidFunctions`: the automorphic functions of rapid decay form a subrepresentation.
* `New.Space.isRapid_of_isCocompact`: continuous Γ-invariant functions are rapid when Γ is
  cocompact.
* `New.Space.IsAutomorphic.mem_rapidFunctions`: automorphic functions are rapid when all signs are
  equal.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Space.Γ`: for a space (J, x), the subgroup x^{-1} U(J)(E) x of G, the image of the rational
  unitary group.
* `New.GInf`: the archimedean unitary group G_∞ for signs s: one copy of the complex unitary group
  U(diag s) for each infinite place of E.
* `New.Space.IsModerate`, `New.Space.IsRapid`: |F| ≤ C·ht^B for some C and B; |F|·ht^B is bounded
  for every B.

## Relation to the literature

Known result: automorphic forms on unitary groups and their rapid decay. Cusp forms are treated in
`Lib.Adelic.AutomorphicForms.Cuspidality`.
-/

noncomputable section

/-!
## Automorphic functions, automorphic forms and the Petersson product

* `New.typeKernel`, `New.realConv`: the product kernel on G_∞ of given parameters, and right
  convolution over G_∞.
* `New.ThetaKernel`: the data of a kernel on the product of two groups that is invariant under the
  rational points; it is used for theta lifts of forms.
-/

section Defs

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Submodule

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s) (e : GInf E s → ℂ) (F F' : G E s → ℂ)

namespace Space

variable {V e F F'}

variable (V e)

/-- A linear combination aF + bF' of two forms F, F' of type e (bounded automorphic functions on G
fixed by convolution with e if e is integrable) is a form of type e. -/
lemma IsForm.smul_add_smul (hF : V.IsForm e F) (hF' : V.IsForm e F') (a b : ℂ) :
    V.IsForm e (a • F + b • F') := by
  obtain ⟨C, hC⟩ := hF.bounded
  obtain ⟨C', hC'⟩ := hF'.bounded
  refine ⟨hF.toIsAutomorphic.map₂ hF'.toIsAutomorphic fun z w ↦ a * z + b * w,
    ⟨‖a‖ * C + ‖b‖ * C', fun g ↦ ?_⟩, fun he ↦ funext fun g ↦ ?_⟩
  · exact norm_add_le_of_le (norm_mul_le_of_le le_rfl (hC g)) (norm_mul_le_of_le le_rfl (hC' g))
  · -- `e` is integrable and forms are bounded, so the integral `realConv e` is linear on them.
    have h_int {H : G E s → ℂ} (hH : V.IsForm e H) (c : ℂ) :
        Integrable fun x : GInf E s ↦ c • (e x * H (g * (x, 1))) :=
      (hH.isBoundedMeasurable.integrable_mul_comp he fun x ↦ g * (x, 1)).fun_smul c
    calc
      realConv e (a • F + b • F') g
          = ∫ x : GInf E s, a • (e x * F (g * (x, 1))) + b • (e x * F' (g * (x, 1))) := by
        simp [realConv, mul_add, mul_left_comm]
      _ = a • realConv e F g + b • realConv e F' g := by
        simp only [realConv, integral_add (h_int hF a) (h_int hF' b), integral_smul]
      _ = (a • F + b • F') g := by simp [hF.realConv_eq he, hF'.realConv_eq he]

/-- The forms of type e for V, as a submodule of the complex functions on G. -/
def formSubmodule : Submodule ℂ (G E s → ℂ) :=
  ofLinearComb {F : G E s → ℂ | V.IsForm e F} ⟨0, isForm_zero V e⟩ fun F hF F' hF' a b ↦
    show V.IsForm e (a • F + b • F') from hF.smul_add_smul V e hF' a b

/-- The complex vector space of forms of type e for V, namely the type of elements of
`New.Space.formSubmodule`. -/
def Form : Type :=
  V.formSubmodule e
  deriving AddCommGroup, Module ℂ

-- A form is read as a function on the adelic points.
instance instCoeFunFormForallGComplex : CoeFun (V.Form e) fun _ : V.Form e ↦ G E s → ℂ := ⟨(·.val)⟩

/-- The representation of G_f on forms of type e by right translation. -/
def formRep : Representation ℂ (Gf E n) (V.Form e) :=
  (finRightRep E s).subrepresentation (V.formSubmodule e)
    fun a _ hF ↦ IsForm.comp_mul_right hF a

end Space

end New

end Defs

/-!
## Heights and rapidly decaying functions

* `New.Space.exists_height_le_mul`: the height changes by a bounded factor under rational points on
  the left and a compact set on the right.
-/

section Growth

open _root_.Matrix.Norms.L2Operator

namespace New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {F M : G E s → ℂ} {B : ℕ} {K : Set (G E s)}

/-! ### The height -/

/-- For compact K ⊆ G there is C ≥ 1 such that ht(k) ≤ C·ht(g) whenever g⁻¹γk ∈ K. Here γ runs over
the rational unitary group U(J)(E) of V, mapped into G by `New.Space.ratEmbed`, and ht is the
height of V, the inverse of the first minimum cut off at 1. -/
theorem exists_height_le_mul (hK : IsCompact K) :
    ∃ C ≥ (1 : ℝ), ∀ (γ : U V.J) (g k : G E s),
      g⁻¹ * V.ratEmbed γ * k ∈ K → V.height k ≤ C * V.height g := by
  -- One denominator `c` and one bound `R` of the operator norms at infinity serve all of `K`.
  -- A vector `y` of the lattice at `k` gives the vector `c γ y` of the lattice at `g`, at most
  -- `c * R` times as long; so the first minimum at `g` is at most `max 1 (c * R)` times
  -- that at `k`.
  obtain ⟨c, hc, h_lat⟩ := V.exists_smul_mulVec_mem_latticeBall (hK.image continuous_snd)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x ∈ K, ∀ w : NumberField.InfinitePlace E,
      ‖(x.1 w).val.val‖ ≤ R := by
    obtain ⟨R, hR⟩ :=
      hK.exists_bound_of_continuousOn (f := fun x w ↦ (x.1 w).val.val) (by fun_prop)
    exact ⟨R, fun x hx w ↦ (norm_le_pi_norm _ w).trans (hR x hx)⟩
  refine ⟨max 1 (c * R), le_max_left _ _, fun γ g k h_mem ↦ ?_⟩
  have short_le (y : n → E) (hy : y ∈ (V.move k).baseLattice) (y_ne : y ≠ 0) :
      (V.move g).firstMinimum ≤ max 1 (c * R) * ‖(V.move k).archCoords y‖ := by
    obtain ⟨mem_lat, norm_le⟩ : (c : E) • γ.val.val.mulVec y ∈
        (V.move g).latticeBall (c * R * ‖(V.move k).archCoords y‖) :=
      h_lat (Set.mem_image_of_mem Prod.snd h_mem) (hR _ h_mem) y hy
    have mulVec_ne : γ.val.val.mulVec y ≠ 0 := show γ • y ≠ 0 from (smul_ne_zero_iff_ne γ).2 y_ne
    have image_ne : (c : E) • γ.val.val.mulVec y ≠ 0 :=
      smul_ne_zero (Nat.cast_ne_zero.2 hc) mulVec_ne
    grw [firstMinimum_le mem_lat image_ne, norm_le, ← le_max_right]
  -- By `le_firstMinimum_iff` this is `short_le` together with the bound `1` on the first minimum at
  -- `g`.
  have h_min : (max 1 (c * R) * V.height g)⁻¹ ≤ (V.move k).firstMinimum := by
    simpa [le_firstMinimum_iff, height, field] using short_le
  exact inv_le_of_inv_le₀ (by simp) h_min

/-- For a compact set K ⊆ G, a real C and a natural number B, the function g ↦ C·ht(g)^B is bounded
above on the set of g that a point of Γ moves into K. Here ht is the height of V, the inverse of
the first minimum cut off at 1. -/
theorem exists_mul_height_pow_le (hK : IsCompact K) (C : ℝ) :
    ∃ D : ℝ, ∀ᵉ (g : G E s) (γ ∈ V.Γ), γ * g ∈ K → C * V.height g ^ B ≤ D := by
  obtain ⟨C', hC'_one, hC'⟩ := V.exists_height_le_mul hK
  refine ⟨|C| * (C' * V.height 1) ^ B, fun g _ ⟨γ, hγ⟩ hg ↦ ?_⟩
  -- As `γ * g ∈ K`, the height of `g` is comparable to the height of `1`.
  have h_ht : V.height g ≤ C' * V.height 1 := hC' γ 1 g (by simpa [hγ] using hg)
  have h_nonneg : 0 ≤ V.height g := (height_pos g).le
  grw [le_abs_self C, h_ht]

/-! ### Rapidly decaying functions -/

theorem IsRapid.bounded (hF : V.IsRapid F) : ∃ C : ℝ, ∀ g : G E s, ‖F g‖ ≤ C := by
  simpa using hF 0

/-- The product of a function M of moderate growth (|M| ≤ C·ht^b for some C and b) and a function F
of rapid decay (|F|·ht^B bounded for every B) has rapid decay. Here ht is the height of V. -/
lemma IsRapid.mul (hF : V.IsRapid F) (hM : V.IsModerate M) : V.IsRapid (M * F) := by
  intro B
  obtain ⟨C, b, hC⟩ := hM
  obtain ⟨D, hD⟩ := hF (b + B)
  refine ⟨|C| * D, fun g ↦ ?_⟩
  have h_nonneg : 0 ≤ V.height g := (height_pos g).le
  calc
    ‖M g * F g‖ * V.height g ^ B ≤ |C| * V.height g ^ b * ‖F g‖ * V.height g ^ B := by
      grw [norm_mul, hC g, le_abs_self C]
    _ = |C| * (‖F g‖ * V.height g ^ (b + B)) := by ring
    _ ≤ |C| * D := by grw [hD g]

/-- If F has rapid decay (|F|·ht^B is bounded for every B), then so has its right translate
g ↦ F(gx) by any point x of G. -/
theorem IsRapid.comp_mul_right (hF : V.IsRapid F) {x : G E s} :
    V.IsRapid fun g : G E s ↦ F (g * x) := by
  intro B
  obtain ⟨D, hD⟩ := hF B
  obtain ⟨C, hC_one, hC⟩ := V.exists_height_le_mul (isCompact_singleton (x := x⁻¹))
  refine ⟨C ^ B * D, fun g ↦ ?_⟩
  -- `(g * x)⁻¹ * g = x⁻¹`, so the heights of `g` and `g * x` are comparable.
  have h_ht : V.height g ≤ C * V.height (g * x) := hC 1 (g * x) g (by simp)
  have h_nonneg : 0 ≤ V.height g := (height_pos g).le
  calc
    ‖F (g * x)‖ * V.height g ^ B ≤ ‖F (g * x)‖ * (C * V.height (g * x)) ^ B := by gcongr
    _ = C ^ B * (‖F (g * x)‖ * V.height (g * x) ^ B) := by ring
    _ ≤ C ^ B * D := by grw [hD]

/-- A continuous function of rapid decay is integrable for the measure `New.Space.quotMeasure` of
Γ\G. -/
theorem IsRapid.integrable (hF : V.IsRapid F) (h_cont : Continuous F) :
    MeasureTheory.Integrable F V.quotMeasure :=
  (IsBoundedMeasurable.of_continuous hF.bounded h_cont).memLp_top.integrable le_top

/-- A linear combination aF + bF' of two functions of rapid decay (|F|·ht^B bounded for every B,
with ht the height of V) has rapid decay. -/
theorem IsRapid.smul_add_smul {F' : G E s → ℂ} (hF : V.IsRapid F) (hF' : V.IsRapid F')
    (a b : ℂ) : V.IsRapid (a • F + b • F') := by
  intro B
  obtain ⟨C, hC⟩ := hF B
  obtain ⟨C', hC'⟩ := hF' B
  refine ⟨‖a‖ * C + ‖b‖ * C', fun g ↦ ?_⟩
  have h_nonneg : 0 ≤ V.height g := (height_pos g).le
  calc
    ‖a • F g + b • F' g‖ * V.height g ^ B
        ≤ ‖a‖ * (‖F g‖ * V.height g ^ B) + ‖b‖ * (‖F' g‖ * V.height g ^ B) := by
      grw [norm_add_le, norm_smul, norm_smul, add_mul, mul_assoc, mul_assoc]
    _ ≤ ‖a‖ * C + ‖b‖ * C' := by grw [hC, hC']

/-- The automorphic functions of rapid decay for `V`, as a subrepresentation of the functions on G
under right translation by G_f. -/
noncomputable def rapidFunctions : Subrepresentation (finRightRep E s) where
  toSubmodule :=
    Submodule.ofLinearComb {F : G E s → ℂ | V.IsAutomorphic F ∧ V.IsRapid F}
      ⟨0, V.isAutomorphic_const 0, fun B ↦ ⟨0, by simp⟩⟩
      fun F ⟨hF_aut, hF_rapid⟩ F' ⟨hF'_aut, hF'_rapid⟩ a b ↦
        ⟨hF_aut.map₂ hF'_aut fun z w ↦ a * z + b * w, hF_rapid.smul_add_smul hF'_rapid a b⟩
  apply_mem_toSubmodule a _ := fun ⟨hF_aut, hF_rapid⟩ ↦
    ⟨hF_aut.comp_mul_right (1, a), hF_rapid.comp_mul_right⟩

end New.Space

end Growth

/-! ## Rapid decay on definite spaces -/

namespace New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {F : G E s → ℂ}

/-- If the group Γ of rational points is cocompact, a continuous left Γ-invariant function F has
rapid decay: |F|·ht^B is bounded for every B, with ht the height of V. -/
lemma isRapid_of_isCocompact (hF : Continuous F) (h_inv : V.Γ.FixesLeft F)
    (h_cocompact : V.Γ.IsCocompact) : V.IsRapid F := by
  intro B
  obtain ⟨K, hK, h_cover⟩ : ∃ K : Set (G E s), IsCompact K ∧ ∀ g, ∃ γ ∈ V.Γ, γ * g ∈ K :=
    h_cocompact
  -- `F` is bounded on `K`, and the height is bounded on the `Γ`-orbit of `K`, the whole group.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ g ∈ K, ‖F g‖ ≤ C :=
    hK.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ g, ∀ γ ∈ V.Γ, γ * g ∈ K → C * V.height g ^ B ≤ D :=
    exists_mul_height_pow_le hK C
  refine ⟨D, fun g ↦ ?_⟩
  obtain ⟨γ, hγ, hγg⟩ := h_cover g
  calc
    ‖F g‖ * V.height g ^ B = ‖F (γ * g)‖ * V.height g ^ B := by rw [h_inv γ hγ]
    _ ≤ C * V.height g ^ B := mul_le_mul_of_nonneg_right (hC _ hγg) (pow_pos (height_pos g) B).le
    _ ≤ D := hD g γ hγ hγg

/-- On a definite space (all signs `s i` are equal) every automorphic function F (continuous, left
Γ-invariant, with a level) has rapid decay (|F|·ht^B is bounded for every B), so it lies in
`rapidFunctions`. -/
lemma IsAutomorphic.mem_rapidFunctions (hF : V.IsAutomorphic F)
    (h_definite : ∀ i j : n, s i = s j) : F ∈ V.rapidFunctions :=
  ⟨hF, isRapid_of_isCocompact hF.continuous hF.rat_mul (V.isCocompact_of_definite h_definite)⟩

end New.Space

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.IsotropicSplitting
attribute [-instance] _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.coe_star_eq_conj _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.QuadField.star_sqrtNegD _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hyperbolic space and splittings of a hermitian space along isotropic subspaces

A hermitian space `V : New.Space E n s` has Gram matrix `V.J` over `E` and an adelic frame `V.x`
taking it to `New.stdForm E s`. `New.G E s` is the adelic unitary group of that form, and `V.Γ` is
its group of rational points. Here `E` is a CM field (`CMType E`), and `WeilData E` supplies the
purely imaginary `j` (`star j = -j`) used below. The file constructs hyperbolic space together with
its frame, and defines adelic matrices that are orthonormal at the infinite places and integral at
the finite ones. It then studies a splitting, or Witt decomposition,
`V = (range l ⊕ range k) ⊥ i V₀` with `l` and `k` isotropic and dual: it gives the frames and
coordinates of the splitting in adelic form, the Levi and unipotent elements of the stabiliser of
`range k`, the law of a mixed model, and points adapted to the splitting.

## Main definitions and results

* `New.hyperbolicSpace`: the hyperbolic space of rank `2 p` as a `New.Space`, that is, with an
  adelic frame that carries its Gram matrix to the standard form of signs `New.hyperbolicSigns p`
  (`p` times `+1`, `p` times `-1`).
* `New.Exchange.IsOrthoIntegral`: adelic matrices with orthonormal columns at the infinite places
  and integral finite part. The frame of `New.hyperbolicSpace` and its inverse are such
  (`New.Exchange.isOrthoIntegral_hyperbolicSpace`), and the property is stable under products, block
  sums and choice of columns.
* `New.Space.Splitting.levi`, `New.Space.Splitting.radicalElement`: Levi and unipotent elements;
  every `g` with `g k = k a` is a product of the two
  (`New.Space.Splitting.exists_eq_radicalElement_mul_levi`), and the unipotent elements make up the
  unipotent radical (`New.Space.Splitting.exists_eq_radicalElement_iff`).
* `New.Space.Splitting.IsAdapted`: elements of `G` adapted to a splitting and to `t` in `GL_p(𝔸)`;
  they exist (`New.Space.Splitting.exists_isAdapted_and_frame_eq`).
* `New.Space.Splitting.siegelParabolic_sup_symm_eq_top`: if `V₀` is zero, the stabilizers of the
  spans of `k` and of `l` generate the rational unitary group of `V`.
* `New.Space.Splitting.exists_isCompact_rat_mul_radicalElement_mem`: the rational points of the
  unipotent radical are cocompact.

Notions from other files:
* `New.stdForm E s`: the diagonal adelic matrix that is `diag s` at every infinite place and the
  identity at the finite places.
* `New.G.adeleMatrix`: the `n × n` adelic matrix of an element of the adelic unitary group
  `New.G E s`.
* `New.evalInf w`: evaluation of an adele at the infinite place `w`, a ring map to `ℂ`.
* `Ô E`: the integral finite adeles.

## Relation to the literature

Known; see `Lib.Adelic.Witt.IwasawaDecomposition` and `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

/-! ## Hyperbolic space; matrices orthonormal at infinity and integral -/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.stdLattice _root_.Prod _root_.GRHReadable.New.Weil

variable (E : Type _) [Field E] [CMType E] [WeilData E] {n : Type _} [DecidableEq n]
  (p : Type _) [Fintype p] [DecidableEq p] {m q : Type _} [DecidableEq q] [Fintype m]

variable {E p}

attribute [local simp] _root_.GRHReadable.New.Exchange.IsOrthoIntegral
/-- For the hyperbolic space `hyperbolicSpace E p` of rank `2 p` (Gram matrix with blocks
`(0, 1; 1, 0)`), consider its adelic frame `x`, which carries the Gram matrix to the signed standard
form with signs `+1` on the first `p` and `−1` on the last `p` coordinates. Both `x` and its inverse
`x⁻¹` are orthonormal at infinity and integral: at each infinite place `w` the complex matrix `M_w`
of components satisfies `M_wᴴ M_w = 1` (unitary for the standard definite form), and every entry has
finite part in `Ô E`. -/
lemma Exchange.isOrthoIntegral_hyperbolicSpace :
    IsOrthoIntegral (hyperbolicSpace E p).x.val ∧ IsOrthoIntegral (hyperbolicSpace E p).x⁻¹.val :=
  ⟨isOrthoIntegral_hyperbolicSpace_x, isOrthoIntegral_hyperbolicSpace_x_inv⟩

namespace Exchange.IsOrthoIntegral

variable {A : Matrix m n (𝔸 E)} (hA : IsOrthoIntegral A)

include hA

section

omit [WeilData E]

attribute [local simp] _root_.GRHReadable.New.Exchange.IsOrthoIntegral
/-- `of_eq_submatrix_mul_of_injective`, where `simp` proves that `e` is injective when `he` is not
given. -/
lemma of_eq_submatrix_mul {C : Matrix p q (𝔸 E)} (e : p → n) (hC : IsOrthoIntegral C)
    {B : Matrix m q (𝔸 E)} (h_eq : B = A.submatrix id e * C)
    (he : e.Injective := by simp [Function.Injective]) : IsOrthoIntegral B :=
  hA.of_eq_submatrix_mul_of_injective e he hC h_eq

end

end Exchange.IsOrthoIntegral

end New

/-! ## Splitting along isotropic subspaces: Levi and unipotent parts -/

section Splitting

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Exchange _root_.Fintype _root_.GRHReadable.New.G _root_.GRHReadable.Function _root_.Function

variable {E : Type*} [Field E] [CMType E] {n n₁ : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} (g : G E s) {V₁ : Space E n₁ s₁} (V : Space E n s)

variable [WeilData E] {n₀ p q : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} (V₀ : Space E n₀ s₀)

/-! ### Splittings -/

variable (p) in
/-- The orthogonal sum of hyperbolic space of rank 2p and V₀. -/
def Exchange.hyperbolicSum : Space E ((p ⊕ p) ⊕ n₀) (hyperbolicSigns p ⊕ᵥ s₀) :=
  (hyperbolicSpace E p).sum V₀

variable {V V₀}

/-- The splitting of `V` over `V₀` whose frames `l`, `k` and embedding `i` are the three column
blocks of a matrix `M` over `E`, given that `Mᴴ J M` is the Gram matrix of hyperbolic space plus
`V₀` (the hypothesis `h_gram`) and that the ranks agree (the hypothesis `h_card`). -/
def Exchange.splittingOfGram (M : Matrix n ((p ⊕ p) ⊕ n₀) E)
    (h_gram : Mᴴ * V.J * M = (hyperbolicSum p V₀).J) (h_card : card n = card n₀ + 2 * card p) :
    V.Splitting V₀ p where
  k := M.toCols₁.toCols₂
  l := M.toCols₁.toCols₁
  i := M.toCols₂
  -- Each relation is a block of the Gram matrix `h_gram`.
  gram_kk := Matrix.ext fun _ _ ↦ congrFun₂ h_gram _ _
  gram_ll := Matrix.ext fun _ _ ↦ congrFun₂ h_gram _ _
  gram_lk := Matrix.ext fun _ _ ↦ congrFun₂ h_gram _ _
  gram_ii := Matrix.ext fun _ _ ↦ congrFun₂ h_gram _ _
  gram_ik := Matrix.ext fun _ _ ↦ congrFun₂ h_gram _ _
  gram_il := Matrix.ext fun _ _ ↦ congrFun₂ h_gram _ _
  card_eq := h_card

end New

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Exchange _root_.Fintype _root_.GRHReadable.New.G _root_.GRHReadable.Function _root_.Function

variable {E : Type*} [Field E] [CMType E] {n n₁ : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} {g : G E s} {V₁ : Space E n₁ s₁} {V : Space E n s}
  [WeilData E] {n₀ p q : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) {a : Matrix p p (𝔸 E)}
  (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E))

namespace Space.Splitting

/-! ### Adelic frames and dual coordinates -/

section

omit [WeilData E]

/-- The splitting of V obtained from a given one by exchanging the two isotropic frames k and l
and keeping the embedding i. -/
def symm : V.Splitting V₀ p where
  k := D.l
  l := D.k
  i := D.i
  gram_kk := D.gram_ll
  gram_ll := D.gram_kk
  gram_lk := D.gram_kl
  gram_ii := D.gram_ii
  gram_ik := D.gram_il
  gram_il := D.gram_ik
  card_eq := D.card_eq

end

section

omit [WeilData E]

attribute [local simp] _root_.GRHReadable.New.Space.Splitting.conjTranspose_coord
/-- If an element `g` of `G E s` acts on the adelic frame `kAdelic` by an invertible `a`
(`g k = k a`), then `g` multiplies the `l`-coordinate by `a⁻ᴴ`: `lCoord g = a⁻ᴴ lCoord`. -/
lemma lCoord_mul_adeleMatrix {a : GL p (𝔸 E)} (hk : D.ActsOnFrame g a.val) :
    D.lCoord * g.adeleMatrix = a⁻¹.valᴴ * D.lCoord := by
  -- As `g k = k a`, the frame `k` is `g k a⁻¹`; take the adjoint and use that `g` preserves the
  -- standard form.
  have h_k : D.kAdelic = g.adeleMatrix * D.kAdelic * a⁻¹.val := by simp [hk]
  calc D.lCoord * g.adeleMatrix
    _ = (g.adeleMatrix * D.kAdelic * a⁻¹.val)ᴴ * stdForm E s * g.adeleMatrix := by
      rw [← h_k, lCoord]
    _ = a⁻¹.valᴴ * D.kAdelicᴴ * (g.adeleMatrixᴴ * stdForm E s * g.adeleMatrix) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = a⁻¹.valᴴ * D.lCoord := by
      rw [g.conjTranspose_adeleMatrix_mul_stdForm_mul_adeleMatrix, lCoord, Matrix.mul_assoc]

/-- If an element `g` of `G E s` acts on the adelic frame `kAdelic` by a matrix `a`
(`g k = k a`), then `a` is invertible. -/
lemma ActsOnFrame.isUnit (hk : D.ActsOnFrame g a) : IsUnit a := by
  -- `kCoord g⁻¹ k` is a left inverse of `a`: `kCoord g⁻¹ k a = kCoord g⁻¹ g k = kCoord k = 1`.
  have h_left_inv : D.kCoord * g.adeleMatrix⁻¹ * D.kAdelic * a = 1 := by
    rw [Matrix.mul_assoc, ← hk, Matrix.mul_assoc]
    simp [adeleMatrix, coord_mul_frame]
  exact .of_mul_eq_one_right _ h_left_inv

end

/-! ### The Levi subgroup, and composition of splittings -/

section

omit [WeilData E]

attribute [local simp] _root_.GRHReadable.New.Space.Splitting.conjTranspose_coord
attribute [local simp] _root_.GRHReadable.New.Space.Splitting.levi
/-- The Levi element of `(a, g)` sends the adelic frame `l` to `l (a⁻¹)ᴴ`. -/
lemma levi_mul_lAdelic (a : GL p (𝔸 E)) (g : G E s₀) :
    (D.levi (a, g)).adeleMatrix * D.lAdelic = D.lAdelic * a⁻¹.valᴴ := by
  simp [Matrix.mul_assoc, Matrix.add_mul]

/-- The Levi element of `(a, g)` sends the embedded copy `ι` of `V₀` to `ι g`. -/
lemma levi_mul_iAdelic (a : GL p (𝔸 E)) (g : G E s₀) :
    (D.levi (a, g)).adeleMatrix * D.iAdelic = D.iAdelic * g.adeleMatrix := by
  simp [Matrix.mul_assoc, Matrix.add_mul]

/-- The Levi element of `(a, g)` acts on the adelic frame `k` by `a`. -/
lemma actsOnFrame_levi (a : GL p (𝔸 E)) (g : G E s₀) : D.ActsOnFrame (D.levi (a, g)) a.val := by
  simp [Matrix.mul_assoc, Matrix.add_mul]

end

attribute [local simp] _root_.GRHReadable.New.Space.Splitting.conjTranspose_coord
attribute [local simp] _root_.GRHReadable.New.Space.Splitting.levi
/-- Composition of splittings. From a splitting `D` of `V` over `V₀` with frames of `p` columns and
a splitting `D'` of `V₀` over `V₁` with frames of `q` columns, the splitting of `V` over `V₁` with
frames `(k, i k')` and `(l, i l')` and embedding `i i'`. -/
def comp [Fintype q] [DecidableEq q] (D' : V₀.Splitting V₁ q) : V.Splitting V₁ (p ⊕ q) := by
  -- The frames are `k := (k, i k')`, `l := (l, i l')` and `i := i i'`. Each Gram matrix splits
  -- into blocks, which reduce to the relations of `D` and of `D'`; they become visible by
  -- bracketing the products to the left, then to the right.
  use D.k.fromCols (D.i * D'.k), D.l.fromCols (D.i * D'.l), D.i * D'.i <;>
    simp +arith [D.card_eq, D'.card_eq, ← Matrix.mul_assoc,
      conjTranspose_fromCols_eq_fromRows_conjTranspose] <;>
    simp [Matrix.mul_assoc]

/-- The three frames `l`, `k`, `i` of a splitting, side by side in one matrix `M`, have the Gram
matrix of the orthogonal sum of hyperbolic space of rank `2 p` and `V₀`. -/
lemma gram_eq_hyperbolicSum :
    let M : Matrix n ((p ⊕ p) ⊕ n₀) E := (D.l.fromCols D.k).fromCols D.i
    Mᴴ * V.J * M = (hyperbolicSum p V₀).J := by
  -- Block by block, this is one of the relations `gram_ll`, `gram_lk`, ... of the splitting.
  aesop (add simp [conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.mul_assoc])

/-! ### The unipotent radical and the Levi decomposition -/

attribute [local simp] _root_.GRHReadable.New.Space.Splitting.radicalElement
/-- The unipotent element `radicalElement c b` fixes the adelic frame `k`. -/
lemma actsOnFrame_radicalElement : D.ActsOnFrame (D.radicalElement c b) 1 := by
  simp [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul]

/-- The unipotent element `radicalElement c b` sends the embedded copy `ι` of `V₀` to `ι + k cᴴ ε₀`,
where `ε₀` is the standard form of `V₀`. -/
lemma radicalElement_mul_iAdelic :
    (D.radicalElement c b).adeleMatrix * D.iAdelic =
      D.iAdelic + D.kAdelic * (cᴴ * stdForm E s₀) := by
  simp [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul]

attribute [local simp↓] _root_.GRHReadable.New.Space.Splitting.radicalElement_mul
/-- Conjugation by the Levi element of `(a, g)` sends `radicalElement c b` to
`radicalElement (g c aᴴ) (a b aᴴ)`. -/
lemma levi_conj_radicalElement (a : GL p (𝔸 E)) (g : G E s₀) :
    D.levi (a, g) * D.radicalElement c b =
      D.radicalElement (g.adeleMatrix * c * a.valᴴ) (a.val * b * a.valᴴ) * D.levi (a, g) := by
  refine ext_adeleMatrix ?_
  -- Both sides expand to the same sum of products of frames and coordinates.
  simp [adeleMatrix, ofMatrix, ← U.form_mul_inv_eq, Matrix.mul_assoc, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, conjTranspose_nonsing_inv]
  abel

/-- Every `radicalElement c b` is a commutator of a Levi element `m = levi (a, 1)` with a unipotent
element `u = radicalElement c b'`: `m * u = u * radicalElement c b * m`. -/
lemma exists_levi_mul_radicalElement_eq :
    ∃ (a : GL p (𝔸 E)) (b' : Matrix p p (𝔸 E)),
      D.levi (a, 1) * D.radicalElement c b' =
        D.radicalElement c b' * D.radicalElement c b * D.levi (a, 1) := by
  -- Conjugation by the scalar `2` sends `(c, b')` to `(2 c, 4 b')`, and
  -- `radicalElement c b' * radicalElement c b` is `radicalElement (2 c) (b' + b)` (the correction
  -- term of `radicalElement_mul` has hermitian part zero, as `star j = -j`); so take `b' = b / 3`.
  let two : GL p (𝔸 E) := .mkOfMulEqOne (1 + 1) (toAdele (2⁻¹ : E) • 1) <| by
    simp [← add_smul, ← map_add, ← two_mul (2⁻¹ : E)]
  refine ⟨two, toAdele (3⁻¹ : E) • b, ?_⟩
  rw [levi_conj_radicalElement, radicalElement_mul]
  -- Both sides are a unipotent element times `levi (two, 1)`; compare the unipotent factors.
  congr 1
  refine ext_adeleMatrix ?_
  -- Expand both matrices and compare the scalar coefficients of each term.
  simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, two]
  match_scalars <;> norm_num [mul_two, ← map_add, ← map_mul] <;> ring_nf

omit [WeilData E] in
/-- Two adelic `n × n` matrices are equal when they agree on each of the three adelic frames `k`,
`i` and `l` of a splitting. -/
lemma eq_of_mul_kAdelic_of_mul_iAdelic_of_mul_lAdelic {M N : Matrix n n (𝔸 E)}
    (h_k : M * D.kAdelic = N * D.kAdelic) (h_i : M * D.iAdelic = N * D.iAdelic)
    (h_l : M * D.lAdelic = N * D.lAdelic) : M = N := by
  -- Multiply both by `1`, written as `k kCoord + i iCoord + l lCoord`.
  rw [← M.mul_one, ← N.mul_one, ← D.sum_frame_mul_coord_eq_one]
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, h_k, h_i, h_l]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Levi decomposition of the stabiliser of `range k`. Let `g` in `G` act on the adelic frame `k` by
an adelic `p × p` matrix `a`, that is `g k = k a`. Then `g = radicalElement c b * levi (t, g₀)` for
some parameters `c`, `b`, where `t` in `GL_p(𝔸)` has matrix `a` and `g₀` in `G(V₀)` has as matrix
the `V₀`-block `iCoord * g * iAdelic` of `g`. -/
lemma exists_eq_radicalElement_mul_levi (hk : D.ActsOnFrame g a) :
    ∃ (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E)) (t : GL p (𝔸 E)) (g₀ : G E s₀),
      g = D.radicalElement c b * D.levi (t, g₀) ∧
      t.val = a ∧
      g₀.adeleMatrix = D.iCoord * (g.adeleMatrix * D.iAdelic) := by
  -- Expand `g` in the frames `k`, `i`, `l`; the relations saying that `g` preserves the form then
  -- identify it with `radicalElement c b * levi (a, g₀)`.
  obtain ⟨a, rfl⟩ : ∃ u : GL p (𝔸 E), u.val = a := hk.isUnit
  obtain ⟨X, Y, hg⟩ : ∃ (X : Matrix p n (𝔸 E)) (Y : Matrix n₀ n (𝔸 E)),
      g.adeleMatrix = D.kAdelic * X + D.iAdelic * Y + D.lAdelic * (a.valᴴ⁻¹ * D.lCoord) := by
    refine ⟨D.kCoord * g.adeleMatrix, D.iCoord * g.adeleMatrix, ?_⟩
    -- Resolve the identity; the `l`-component of `g` is known from `lCoord_mul_adeleMatrix`.
    conv_lhs => rw [← g.adeleMatrix.one_mul, ← D.sum_frame_mul_coord_eq_one]
    simp [D.lCoord_mul_adeleMatrix hk, Matrix.add_mul, Matrix.mul_assoc, conjTranspose_nonsing_inv]
  -- `g` preserves the form; we use this on the columns `i` and `l`.
  have h_pres : g.adeleMatrixᴴ * stdForm E s * g.adeleMatrix = stdForm E s :=
    g.conjTranspose_adeleMatrix_mul_stdForm_mul_adeleMatrix
  have h_form_i : Yᴴ * (stdForm E s₀ * (Y * D.iAdelic)) =
      stdForm E s * D.iAdelic - stdForm E s * (D.kAdelic * (a.val⁻¹ * (X * D.iAdelic))) := by
    simpa [hg, ← eq_sub_iff_add_eq', Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add,
      conjTranspose_nonsing_inv] using congrArg (· * D.iAdelic) h_pres
  have h_form_l : Xᴴ * a.valᴴ⁻¹ = stdForm E s * D.lAdelic -
      (stdForm E s * (D.kAdelic * (a.val⁻¹ * (X * D.lAdelic))) +
        Yᴴ * (stdForm E s₀ * (Y * D.lAdelic))) := by
    simpa [hg, ← eq_sub_iff_add_eq', Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add,
      conjTranspose_nonsing_inv] using congrArg (· * D.lAdelic) h_pres
  let g₀ : G E s₀ :=
    ofMatrix (Y * D.iAdelic) (by simp [h_form_i, Matrix.mul_assoc, Matrix.mul_sub])
  refine ⟨-Y * D.lAdelic * a.valᴴ, -toAdele (j : E) • X * D.lAdelic * a.valᴴ, a, g₀,
    ext_adeleMatrix ?_, rfl, ?_⟩
  · -- Compare both sides on the frames `k`, `i` and `l`.
    refine D.eq_of_mul_kAdelic_of_mul_iAdelic_of_mul_lAdelic ?_ ?_ ?_
    · -- On `k` both act by `a`.
      simp [hk, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul]
    · -- On `i`: by `h_form_i`, the `k`-part of the right side is `X i`, as on the left.
      simp [hg, g₀, h_form_i, Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.mul_sub]
      abel
    · -- On `l`: `h_form_l` removes `Xᴴ`, which enters the right side through `bᴴ`.
      simp [hg, g₀, h_form_l, Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.mul_sub, conjTranspose_nonsing_inv]
      -- The coefficients of `k X l` and `k a lᴴ Yᴴ ε₀ Y l` agree as `j⁻¹ j = 1` and
      -- `2⁻¹ + 2⁻¹ = 1`.
      match_scalars <;> grind
  · -- The matrix of `g₀` is the `V₀`-block of `g`.
    simp [g₀, hg, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_add]

/-- The unipotent radical of the stabiliser of `A = range k` consists of the `radicalElement c b`:
an element `g` of the adelic unitary group of `V` is of this form exactly when it fixes the frame
`k` and acts as the identity on `A^⊥ / A`, that is, its `V₀`-block `iCoord * g * iAdelic` is `1`. -/
lemma exists_eq_radicalElement_iff :
    (∃ (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E)), g = D.radicalElement c b) ↔
      D.ActsOnFrame g 1 ∧ D.iCoord * (g.adeleMatrix * D.iAdelic) = 1 := by
  constructor
  · rintro ⟨c, b, rfl⟩
    exact ⟨D.actsOnFrame_radicalElement c b, by
      simp [↓radicalElement_mul_iAdelic, Matrix.mul_add]⟩
  · -- In the Levi decomposition of `g` both components of the Levi factor are `1`.
    rintro ⟨hk, hi⟩
    obtain ⟨c, b, t, g₀, hg, ht, hg₀⟩ := D.exists_eq_radicalElement_mul_levi hk
    obtain rfl : t = 1 := Units.ext ht
    obtain rfl : g₀ = 1 := ext_adeleMatrix (by rw [hg₀, hi, G.adeleMatrix_one])
    exact ⟨c, b, by rw [hg, Prod.mk_one_one, map_one, mul_one]⟩

/-! ### The law of the mixed model, and adapted points -/

/-! ### Rational elements -/

end Space.Splitting

end New

end Splitting

/-! ## Two opposite parabolic subgroups generate the group of a split space -/

section SiegelParabolic

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial

variable {E p : Type*} [Field E] [CMType E] [Fintype p]

/-- The standard hermitian form `xᴴ x` over the CM field `E` is anisotropic. -/
lemma eq_zero_of_star_dotProduct_self {x : p → E} (hx : star x ⬝ᵥ x = 0) : x = 0 := by
  -- Any complex embedding `φ` turns the conjugation of `E` into complex conjugation.
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  have h_image : star (φ ∘ x) ⬝ᵥ (φ ∘ x) = 0 := by
    simpa [dotProduct, map_star_complex] using congrArg φ hx
  open _root_.ComplexOrder in
  exact φ.injective.comp_left (by simpa using dotProduct_star_self_eq_zero.1 h_image)

/-- Let `a`, `c` be square matrices over the CM field `E` with `aᴴ c + cᴴ a = 0` and with no common
kernel. Then `a + t c` is invertible for some purely imaginary scalar `t`. -/
lemma exists_skew_isUnit_add_smul [WeilData E] [DecidableEq p] {a c : Matrix p p E}
    (h_iso : aᴴ * c + cᴴ * a = 0) (h_ker : ∀ v : p → E, a *ᵥ v = 0 → c *ᵥ v = 0 → v = 0) :
    ∃ t : E, star t = -t ∧ IsUnit (a + t • c) := by
  -- The polynomial `det (a + X c)` does not vanish at `1`, so it has finitely many roots.
  -- Indeed `(a + c)ᴴ (a + c) = aᴴ a + cᴴ c` is definite: `(a + c) v = 0` gives `a v = c v = 0`.
  have h_gram : (a + c)ᴴ * (a + c) = aᴴ * a + cᴴ * c :=
    calc (a + c)ᴴ * (a + c)
      _ = aᴴ * a + cᴴ * c + (aᴴ * c + cᴴ * a) := by
        rw [conjTranspose_add]
        noncomm_ring
      _ = aᴴ * a + cᴴ * c := by rw [h_iso, add_zero]
  have h_one : (a + c).det ≠ 0 := by
    rw [Ne, ← exists_mulVec_eq_zero_iff]
    rintro ⟨v, hv_ne, hv⟩
    have h_form (m : Matrix p p E) : star (m *ᵥ v) ⬝ᵥ m *ᵥ v = star v ⬝ᵥ (mᴴ * m) *ᵥ v := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    let u : p ⊕ p → E := Sum.elim (a *ᵥ v) (c *ᵥ v)
    have h_zero : u = 0 := eq_zero_of_star_dotProduct_self <|
      calc star u ⬝ᵥ u
        _ = star (a *ᵥ v) ⬝ᵥ a *ᵥ v + star (c *ᵥ v) ⬝ᵥ c *ᵥ v := by simp [u, dotProduct]
        _ = star ((a + c) *ᵥ v) ⬝ᵥ (a + c) *ᵥ v := by
          simp only [h_form, h_gram, add_mulVec (aᴴ * a), dotProduct_add]
        _ = 0 := by rw [hv, dotProduct_zero]
    exact hv_ne (h_ker v (congrArg (· ∘ Sum.inl) h_zero) (congrArg (· ∘ Sum.inr) h_zero))
  let P : E[X] := (a.map C + (X : E[X]) • c.map C).det
  have h_eval (t : E) : P.eval t = (a + t • c).det := by
    rw [← coe_evalRingHom, RingHom.map_det]
    exact congrArg det (Matrix.ext fun i j ↦ by simp [mul_comm t])
  have h_ne : P ≠ 0 := fun h_zero ↦ h_one (by simpa [h_zero] using (h_eval 1).symm)
  -- The multiples of `j` by natural numbers are infinitely many purely imaginary scalars.
  have h_inf : (Set.range fun m : ℕ ↦ (m : E) * WeilData.j).Infinite :=
    Set.infinite_range_of_injective
      ((mul_left_injective₀ WeilData.j_ne_zero).comp Nat.cast_injective)
  obtain ⟨t, ⟨m, rfl⟩, h_root⟩ : ∃ t ∈ Set.range fun m : ℕ ↦ (m : E) * WeilData.j, ¬P.IsRoot t :=
    h_inf.exists_notMem_finite (finite_setOfPred_isRoot h_ne)
  have h_det : (a + ((m : E) * WeilData.j) • c).det ≠ 0 := by rwa [← h_eval]
  exact ⟨m * WeilData.j, by simp [WeilData.star_j], (isUnit_iff_isUnit_det _).2 h_det.isUnit⟩

namespace Space.Splitting

variable [DecidableEq p] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} (D : V.Splitting (stdSpace E Empty) p)

/-- The parabolic subgroup of a splitting `D` without middle part: the rational unitary `γ` that
map the maximal isotropic subspace spanned by the frame `D.k` onto itself. The opposite parabolic
subgroup, of the dual frame `D.l`, is `D.symm.siegelParabolic`. -/
def siegelParabolic : Subgroup (U V.J) where
  carrier := {γ : U V.J | ∃ a : GL p E, γ.val.val * D.k = D.k * a.val}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro γ δ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, by simp [Matrix.mul_assoc, hb, ← Matrix.mul_assoc γ.val.val, ha]⟩
  inv_mem' := by
    rintro γ ⟨a, ha⟩
    refine ⟨a⁻¹, ?_⟩
    calc γ⁻¹.val.val * D.k
      _ = γ⁻¹.val.val * (γ.val.val * D.k) * a⁻¹.val := by simp [ha, Matrix.mul_assoc]
      _ = D.k * a⁻¹.val := by simp

/-- For a skew-hermitian matrix `b`, the translation `k ↦ k`, `l ↦ l + k b` of the frames of `D` is
given by an element of the parabolic subgroup of `D`. -/
lemma exists_mem_siegelParabolic_mul_l_eq {b : Matrix p p E} (hb : bᴴ = -b) :
    ∃ u ∈ D.siegelParabolic, u.val.val * D.k = D.k ∧ u.val.val * D.l = D.l + D.k * b := by
  have h_kk (X : Matrix p n E) : D.kᴴ * (V.J * (D.k * X)) = 0 := by simp [← Matrix.mul_assoc]
  have h_form : (1 + D.k * b * (D.kᴴ * V.J))ᴴ * V.J * (1 + D.k * b * (D.kᴴ * V.J)) = V.J := by
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, V.conjTranspose_J, hb, h_kk]
  let u : U V.J := U.of V.isUnit_J _ h_form
  have hu (X : Matrix n p E) : u.val.val * X = X + D.k * b * (D.kᴴ * V.J * X) := by
    simp [u, Matrix.add_mul, Matrix.mul_assoc]
  have h_k : u.val.val * D.k = D.k := by rw [hu, D.gram_kk, Matrix.mul_zero, add_zero]
  exact ⟨u, ⟨1, by simpa using h_k⟩, h_k, by rw [hu, D.gram_kl, Matrix.mul_one]⟩

variable {D} {g : U V.J} {a c : Matrix p p E}

/-- The big cell: if `g k = k a + l c` with `a` invertible, then some element of the opposite
parabolic subgroup moves `g` into the parabolic subgroup of `D`. -/
lemma exists_mul_mem_siegelParabolic (hg : g.val.val * D.k = D.k * a + D.l * c) (ha : IsUnit a) :
    ∃ v ∈ D.symm.siegelParabolic, v * g ∈ D.siegelParabolic := by
  -- Take the translation `l ↦ l`, `k ↦ k - l c a⁻¹`.
  obtain ⟨a, rfl⟩ := ha
  have h_iso : cᴴ * a = -(a.valᴴ * c) :=
    eq_neg_of_add_eq_zero_right (conjTranspose_mul_add_eq_zero hg)
  have h_skew : (-(c * a⁻¹.val))ᴴ = -(-(c * a⁻¹.val)) :=
    calc (-(c * a⁻¹.val))ᴴ
      _ = -(a⁻¹.valᴴ * (cᴴ * a) * a⁻¹.val) := by simp [Matrix.mul_assoc]
      _ = -(-(c * a⁻¹.val)) := by simp [h_iso, ← Matrix.mul_assoc, ← conjTranspose_mul]
  obtain ⟨v, hv, hv_l, hv_k⟩ : ∃ v ∈ D.symm.siegelParabolic,
      v.val.val * D.l = D.l ∧ v.val.val * D.k = D.k + D.l * -(c * a⁻¹.val) :=
    D.symm.exists_mem_siegelParabolic_mul_l_eq h_skew
  refine ⟨v, hv, a, ?_⟩
  calc (v * g).val.val * D.k
    _ = v.val.val * D.k * a.val + v.val.val * D.l * c := by
      simp [hg, Matrix.mul_assoc, Matrix.mul_add]
    _ = D.k * a.val := by simp [hv_k, hv_l, Matrix.add_mul, Matrix.mul_assoc]

variable (D)

/-- In a splitting without middle part every vector is the sum of its components along the frames
`k` and `l`. -/
lemma k_mul_add_l_mul_eq_one : D.k * (D.lᴴ * V.J) + D.l * (D.kᴴ * V.J) = 1 := by
  have h_card : Fintype.card n = Fintype.card (p ⊕ p) := by simp [D.card_eq, two_mul]
  rw [← fromCols_mul_fromRows, mul_eq_one_comm_of_card_eq _ _ _ h_card, fromRows_mul_fromCols,
    D.gram_lk, D.gram_ll, D.gram_kk, D.gram_kl, fromBlocks_one]

/-- Let `D` be a splitting of `V` without middle part. The stabilizers of the spans of the two
isotropic frames `D.k` and `D.l` generate the rational unitary group of `V`. -/
lemma siegelParabolic_sup_symm_eq_top [WeilData E] :
    D.siegelParabolic ⊔ D.symm.siegelParabolic = ⊤ := by
  -- Write `g k = k a + l c`. A translation `u : l ↦ l + t k` turns `a` into `a + t c`, which is
  -- invertible for a suitable `t`; then `u g` lies in the big cell.
  refine eq_top_iff.2 fun g _ ↦ ?_
  obtain ⟨a, c, hg⟩ : ∃ a c : Matrix p p E, g.val.val * D.k = D.k * a + D.l * c := by
    refine ⟨D.lᴴ * V.J * (g.val.val * D.k), D.kᴴ * V.J * (g.val.val * D.k), ?_⟩
    rw [← Matrix.mul_assoc D.k, ← Matrix.mul_assoc D.l, ← Matrix.add_mul, k_mul_add_l_mul_eq_one,
      Matrix.one_mul]
  have h_ker (v : p → E) (hav : a *ᵥ v = 0) (hcv : c *ᵥ v = 0) : v = 0 :=
    calc v
      _ = ((g.val.val * D.l)ᴴ * V.J) *ᵥ (g.val.val * D.k) *ᵥ v := by
        rw [mulVec_mulVec, U.gram_invariant, D.gram_lk, one_mulVec]
      _ = 0 := by simp [hg, add_mulVec, ← mulVec_mulVec, hav, hcv]
  obtain ⟨t, ht, h_unit⟩ : ∃ t : E, star t = -t ∧ IsUnit (a + t • c) :=
    exists_skew_isUnit_add_smul (conjTranspose_mul_add_eq_zero hg) h_ker
  obtain ⟨u, hu, hu_k, hu_l⟩ : ∃ u ∈ D.siegelParabolic,
      u.val.val * D.k = D.k ∧ u.val.val * D.l = D.l + D.k * (t • 1) :=
    D.exists_mem_siegelParabolic_mul_l_eq (by simp [ht])
  have h_ug : (u * g).val.val * D.k = D.k * (a + t • c) + D.l * c := by
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, hg, Matrix.mul_add,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu_k, hu_l]
    simp [Matrix.add_mul, Matrix.mul_add, add_assoc, add_comm (D.l * c)]
  obtain ⟨v, hv, h_vug⟩ : ∃ v ∈ D.symm.siegelParabolic, v * (u * g) ∈ D.siegelParabolic :=
    exists_mul_mem_siegelParabolic h_ug h_unit
  rw [← mul_mem_cancel_left (Subgroup.mem_sup_left hu),
    ← mul_mem_cancel_left (Subgroup.mem_sup_right hv)]
  exact Subgroup.mem_sup_left h_vug

end Space.Splitting

end New

end SiegelParabolic

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Witt.IwasawaDecomposition
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Maximal compact subgroup, splittings of isotropic frames and the Iwasawa decomposition

The file concerns the adelic unitary group `New.G E s` of a CM field `E` and its maximal compact
subgroup `New.maxCompact E s`, and the stabiliser of the span of k for a splitting of a hermitian
space along dual isotropic frames k, l. After the first section `E` carries a CM type and, for the
most part, Weil data (`New.WeilData`: roots of unity of order 5040, a purely imaginary element `j`
and further choices).

## Main definitions and results

* `New.Space.exists_splitting`: every isotropic frame `k` of a hermitian space `V` is part of a
  splitting `V = range l ⊕ V₀ ⊕ range k` (`New.Space.Splitting`, a Witt decomposition). The proof
  compares `V` with the sum of a hyperbolic space and a standard space by Landherr's theorem
  (`New.Space.landherr`) and moves the frame by Witt's theorem (`New.Space.witt`).
* `New.Space.Splitting.radicalCentre`: the centre of the radical, parametrised additively by adelic
  matrices M through M − M*; it sends rational matrices to rational points.
* `New.Space.Splitting.centreCoeff`: the Fourier coefficients of a function along this centre.
* `New.Space.Splitting.iwasawa`: the Iwasawa decomposition for the maximal compact subgroup
  `New.maxCompact`, obtained at each infinite place and over the finite adeles from Witt's theorem
  (`New.Space.Splitting.iwasawa_of_witt`). The compact factor can be taken trivial where the given
  element is (`New.Space.Splitting.exists_mem_maxCompact_actsOnFrame_and_eq_one`).
* `New.Space.Splitting.exists_eq_radicalElement_mul_levi_mul_isAdapted`: every element is a product
  of an element of the radical, a Levi element and an element adapted to the splitting.

Notions from other files:
* `New.G E s`: the adelic unitary group of the form ε (`New.stdForm`) that is diag(s) at the
  infinite places and the identity at the finite places; `g.adeleMatrix` is the adelic matrix of
  `g`.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with
  xᴴJx = ε; `W.Γ` is the group of rational points in `New.G E s`.
* `New.U A`: the unitary group of a matrix A.
* `New.parabolic`: the invertible matrices that are block upper triangular for a level function.

## Relation to the literature

Known results: Witt's extension theorem for hermitian forms and for unimodular hermitian lattices,
and the Iwasawa decomposition. Witt's theorem is imported: over fields with a nontrivial involution
for invertible hermitian forms (`New.witt`), and over the integral finite adeles only for primitive
frames of the identity form over a CM field containing the roots of unity of order 5040
(`New.witt_Ô`). Its form in the maximal compact subgroup at an infinite place is deduced here: an
isotropic subspace is the graph of an isometry between the coordinates of the two signs. Source: U.
A. First, Witt's extension theorem for quadratic spaces over semiperfect rings, J. Pure Appl.
Algebra 219 (2015), Cor. 4.9 (for fields, Dieudonné, La géométrie des groupes classiques, 1955; for
lattices, Jacobowitz, Amer. J. Math. 84 (1962)). For the Iwasawa decomposition at the finite places:
J. Tits, Reductive groups over local fields, Proc. Sympos. Pure Math. 33 (1979), part 1, 3.3.2 and
3.8.1.
-/

noncomputable section

/-!
## The maximal compact subgroup of the adelic unitary group

`New.G E s` is the adelic unitary group of the CM field `E`: one complex unitary group of the sign
matrix `New.signMatrix s` for each infinite place, times the unitary group of the identity matrix
over the finite adeles.
-/

/-! ## Existence of splittings of isotropic frames -/

/-!
## Adapted elements, the centre of the radical and the Iwasawa decomposition

H is a splitting of W over W₀ (`New.Space.Splitting`): dual isotropic frames k, l and a copy of W₀
orthogonal to both. In standard adelic coordinates k is `New.Space.Splitting.kAdelic`; the
stabiliser of its span has a unipotent radical with elements `New.Space.Splitting.radicalElement`
and a Levi subgroup parametrised by `New.Space.Splitting.levi`.
-/

namespace New.Space.Splitting

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.ComplexOrder _root_.GRHReadable.New.G

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n n₀ p : Type _} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {W : Space E n s} {W₀ : Space E n₀ s₀}
  (H : W.Splitting W₀ p)

/-! ### Adapted elements -/

/-! ### The centre of the radical -/

/-- The Fourier coefficient at T of a function D at g: the mean of ψ(tr TM)·D(z(M)g) over adelic
matrices M modulo rational ones, z = `New.Space.Splitting.radicalCentre`. -/
def centreCoeff (T : Matrix p p E) (D : G E s → ℂ) (g : G E s) : ℂ :=
  quotMean (ratMatrices E p p) fun M : Matrix p p (𝔸 E) ↦
    stdAddChar E (T.map toAdele * M).trace * D (H.radicalCentre M * g)

/-! ### The Iwasawa decomposition -/

end New.Space.Splitting

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.GlModule end GRHReadable.New.GlModule
namespace GRHReadable.New.HCParam end GRHReadable.New.HCParam
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Flensted-Jensen's integral, analyticity of c_λ and its Casimir eigenvalue

This file studies the coefficient c_λ = `New.HCParam.dsCoeff l`, with `l = 2λ`, on the group
`U(diag ε)`, where `K = U(diag ε) ∩ U(n)`. It proves that c_λ is complex analytic, so defines a
smooth function `New.HCParam.dsCoeffSmooth` in `New.SmoothU`. For a parameter with a gap
(`New.HCParam.HasGap`, assumed in all results listed below), Flensted-Jensen's integral over `K`,
which gives c_λ, does not depend on the admissible block diagonal factor, and c_λ is an
eigenfunction of the Casimir operator of `gl_n`.

## Main definitions and results

* `New.flenstedJensen_eq_of_accretive`, `New.dsCoeff_eq_flenstedJensen`: any block diagonal `a` with
  `a⁻¹ g` accretive (`Matrix.IsAccretive`: `z + zᴴ` positive definite) gives the same value. The
  integrand is a density on the flag variety of `K_ℂ`; polarization makes the integral locally
  constant, and the admissible `a` form a convex set.
* `New.flenstedJensen_eq_integral_of_eq_mul_mul_conjTranspose`,
  `New.dsCoeff_eq_integral_of_eq_mul_mul_conjTranspose`: the value as an integral over `K` for any
  splitting `g = p z qᴴ` with `p`, `q` block diagonal and `z` accretive.
* `New.DiscreteSeries.splitCoeff_triangular_mul_mul_triangular`,
  `New.DiscreteSeries.flenstedJensen_triangular_mul_mul_triangular`: block diagonal triangular
  factors, lower on the left and upper on the right, come out as characters.
* `New.casimir_dsCoeffSmooth`: the function c_λ (`New.HCParam.dsCoeffSmooth`, l = 2λ) on U(diag ε)
  is an eigenfunction of the Casimir operator Σ_{a,b} E_ab E_ba of gl_n, acting by right derivatives
  (`New.rightDeriv`), with eigenvalue `New.HCParam.casimirValue` l = |λ|² − |ρ|². Near a point c_λ
  is an average over k in K = `New.maxCompactU` of functions that are lowest weight vectors of
  weight λ + ρ (highest vectors for the roots positive for −l) in the basis k E_ab k⁻¹ of gl_n, and
  the Casimir operator does not depend on the basis.

Notions from other files:
* `New.USign`: For a vector of signs ε, the unitary group U(J) of the diagonal matrix J=diag(ε).
* `New.SmoothU`: Smooth functions on `U(diag ε)`: the restrictions of the smooth functions on all
  matrices.
* `New.HCParam.HasGap`: the entries of `l = 2λ` are distinct, of the parity of `card n - 1`, and
  those with different signs differ by at least `2h`.
* `New.blockDiagAlg ε`: the matrices that commute with `diag ε`, the block diagonal matrices.

## Relation to the literature

Known; see `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes` for sources.
-/

/-!
## Flensted-Jensen's integral and analyticity of the coefficient

Flensted-Jensen's integral `New.HCParam.flenstedJensen l a z` is the integral over
`K = U(diag ε) ∩ U(n)` of `m_Λ(a k) * conj m_Λ(k) / m_{-λ-ρ}(kᴴ z k)`, normalised by `∫ |m_Λ|²`,
where `m_w = New.weightMinors w` is a product of principal minors, `Λ = New.HCParam.lowestKType l`
and `λ + ρ = New.paramAddRho l`. The function `New.HCParam.dsCoeff l g` is its value at
`(a, a⁻¹ g)` with `a = New.blockDiagPart ε g` the block diagonal part of `g`.

For a parameter of some gap the value is the same for every block diagonal `a` with `a⁻¹ g`
accretive: these `a` form a convex set, so it is enough that the derivative in `a` vanishes. Up to
the normalising constant the integral is `I(a, 1)`, where `I = New.HCParam.splittingIntegral l g` is
analytic at each pair `(p, r)` with `r g⁻¹ p` accretive. For a parameter of some gap the integrand
of `I` is a density for the triangular subgroup of `K_ℂ`, so `I(p x, xᴴ r) = I(p, r)` for invertible
block diagonal `x`. Polarization of this invariance shows that the derivative of `I` in `p` vanishes
in the block diagonal directions.
-/

/-! ## Triangular factors -/

/-! ## c_λ as a smooth function on U(diag ε) -/

/-! ## The Casimir eigenvalue of c_λ -/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Filter _root_.Matrix.Norms.L2Operator _root_.ContinuousMap _root_.GRHReadable.New.GlModule _root_.GRHReadable.New.U _root_.GRHReadable.New.HCParam

variable {n : Type _} [Fintype n] {ε : n → ℤˣ} {h : ℕ}

/-- The indices can be numbered so that an injective integer vector l is strictly increasing. -/
theorem exists_equiv_fin_lt_iff {l : n → ℤ} (hl : l.Injective) :
    ∃ e : Fin (Fintype.card n) ≃ n, ∀ a b : Fin (Fintype.card n), l (e a) < l (e b) ↔ a < b := by
  -- Enumerate `n` increasingly for the linear order pulled back along `l`.
  let _ : LinearOrder n := .lift' l hl
  exact ⟨(monoEquivOfFin n rfl).toEquiv, fun a b ↦ (monoEquivOfFin n rfl).lt_iff_lt⟩

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.GramMatrix
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fock pairing, Hermitian norm and Cartan products for the Gram matrix of the Weyl kernel

This file uses the Fock pairing `⟨P, Q⟩ = P(∂) Q (0)` (`New.fockPairing`) and Schur's lemma to show
that the Gram matrix `G = New.weylGram` times the matrix of the Fock pairings of the basis
`b_i = New.nablaBasis` (products of minors) of the semi-invariants `New.nablaFamily` is the hook
number `New.hookNumber κ N = ⟨f, f⟩`, the Fock pairing of `f = New.highestPoly` with itself.
It treats weights with one row at each place. It defines the squared
norm `New.weylNormSq ξ = re (ξ* G ξ)` and builds a tight frame of integral vectors. It shows that
this norm is submultiplicative under Cartan multiplication of polynomials of weights `κ` and `κ'`,
and defines the products of determinants `New.pairedDetProd`.

## Main definitions and results

* `New.weylGram_mul_fockPairing`, `New.fockPairing_toPoly_nablaBasis`: by Schur's lemma, `G` times
  the matrix of the Fock pairings `⟨b_i, b_j⟩` is the hook number `New.hookNumber`.
* `New.GL.comulMatrix`: the matrix `C`, in the bases `New.nablaBasis`, of multiplication of
  polynomials of weights `κ` and `κ'` into those of weight `κ + κ'`;
  `New.GL.vecMul_comulMatrix_eq_iff`: acting on row vectors, `C` multiplies polynomials;
  `New.GL.comulMatrix_mulVec_weylEval`: acting on columns, it sends an evaluation vector to a tensor
  product of two.
* `New.GL.comulMatrix_isometry`, `New.GL.comulMatrix_equivariant`, `New.GL.hasLeftInv_comulMatrix`:
  `C` is an isometry for the Gram matrices, intertwines the Schur matrices, and has a left inverse
  over `ℤ`.

Notions from other files:
* `New.WeylIndexFamily n κ`: families that choose, for each place `τ`, a standard filling with rows
  `n τ`; they index the basis `b_i`.
* `New.schur κ z`: the Schur matrix `S_κ(z)` of matrices `z τ` of size `n' τ × n τ`. Row `i`
  holds the coordinates of `b'_i(z y)` in the products `b_j(y) · ∏_τ det(y_τ)^{d_τ}`, where `b'` is
  the basis for the rows `n'` and `d = New.schurDetExp n n' κ`.
* `New.mem_range_scalar_of_commute_schur` (`Lib.GLn.SchurModule.WeylKernel`): Schur's lemma, a
  matrix that commutes with `New.schur κ g` for all unitary `g` is scalar.

## Relation to the literature

Known; see `Lib.GLn.SchurModule.SchurNorm` and `Lib.GLn.Dual` for sources.
-/

/-!
## The Fock form and the Gram matrix

A vector `ξ` pairs with a polynomial `P = ∑ c_k b_k` in two ways, by `ξ(P) = ∑ ξ_k c_k` and by the
Fock pairing `⟨ξ̂, P⟩` with `ξ̂ = New.toPoly n κ ξ`. By Schur's lemma the two are proportional, and
the factor is the hook number.
-/

/-!
## Weights with one row at each place

If only columns of height one occur, with `κ τ 1` of them at `τ`, the basis polynomials are
monomials in the first columns `z_τ` of variables.
-/

/-!
## The Hermitian norm

* `New.weylNormSq`: the squared norm `re (ξ* G ξ)` of a complex coordinate vector `ξ`.
* `New.GL.weylNormSq_weylEval_permArray`: the evaluation vector `New.weylEval` at the permutation
  array of enumerations of the rows has norm `1`.
* `New.GL.exists_tightFrame`: the hook number times the orthogonal projections of the basis tensors
  to the Weyl module form a tight frame of integral vectors; `New.GL.card_columnFilling_le` bounds
  the number of basis tensors.
-/

namespace New

open _root_.MvPolynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.ComplexOrder

variable {Φ : Type} {R : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  {κ : Φ → ℕ → ℕ} (ξ : WeylIndexFamily n κ → ℂ)

namespace «GL»

/-- As a complex number, the squared Gram norm `weylNormSq ξ` is `ξ* G ξ` itself: its imaginary part
is zero because G is positive semidefinite. -/
lemma coe_weylNormSq : weylNormSq ξ = star ξ ⬝ᵥ weylGramOver *ᵥ ξ :=
  (eq_re_of_ofReal_le (weylGramOver_posDef.posSemidef.dotProduct_mulVec_nonneg ξ)).symm

omit [DecidableEq Φ] in
/-- The complex conjugate of the evaluation vector at y (the values `b_i y` of the basis minor
products) is the evaluation vector at the conjugate array, since the `b_i` have integer
coefficients. -/
lemma star_weylEval (y : ((τ : Φ) × n τ) × ℕ → ℂ) :
    star (weylEval n κ y) = weylEval n κ (star y) := by
  ext i
  simp [weylEval, map_eval, Function.comp_def, Pi.star_def]

/-- For enumerations `e τ` of the rows, the evaluation vector at the permutation array of e (entry
1 at row `(τ, a)` and column `e τ a`, and 0 elsewhere) has Gram norm 1. -/
lemma weylNormSq_weylEval_permArray (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) :
    weylNormSq (weylEval n κ (permArray e)) = 1 := by
  -- The array `y = permArray e` is real, so the vector is its own conjugate; its Gram form is the
  -- kernel at `y` evaluated at `y`, which is `1`.
  set y : ((τ : Φ) × n τ) × ℕ → ℂ := permArray e with hy_def
  have h_star : star (weylEval n κ y) = weylEval n κ y := by
    rw [star_weylEval]
    congr 1
    ext x
    simp [hy_def, permArray, apply_ite]
  have h_form : star (weylEval n κ y) ⬝ᵥ weylGramOver *ᵥ weylEval n κ y = 1 := by
    rw [h_star, ← eval_toPoly, toPoly_weylEval]
    exact eval_weylKernel_permArray e
  show re (star (weylEval n κ y) ⬝ᵥ weylGramOver *ᵥ weylEval n κ y) = 1
  rw [h_form, one_re]

end «GL»

end New

/-!
## Cartan multiplication and norms of products

`New.WeylIndexFamily n κ` indexes the basis, and `New.weylEval n κ y` is the vector of values of the
basis at `y`. The tensor product `(p, q) ↦ a p * b q` is written `(vecMulVec b a).vec`, since
`Matrix.vec` swaps the two indices.
-/

/-!
## Products of determinants

* `New.pairedDetProd`: the product of the determinants `det (η τ k * Y τ)`, with one matrix `Y τ`
  for each `τ : Φ`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.SchurOrthogonality
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.GL end GRHReadable.New.GL
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraic representations of GL(n) on unitary groups: Schur orthogonality

A weight `(κ, e)` consists of the numbers `κ τ h` of columns of height `h` and an exponent `e τ` of
the determinant. Only the heights below `card n` enter the index type `New.WeylIndex n κ` and, for
square matrices, `New.schur`. `New.weylRep κ e g` is `∏ τ, det (g τ) ^ e τ` times `schur κ g`. These
representations are restricted to products of unitary groups `U(s)^Φ`. The file defines the
hermitian Gram form, which is invariant when all signs are `1` (`New.gramForm_conjWeylRep`, in
`Lib.GLn.SchurModule.SchurNorm`), and the highest vectors.

## Main definitions and results

* `New.conjWeylMatrix`, `New.conjWeylRep`: the conjugate action of weight `(κ, e)`, as matrices and
  as a representation: `g` acts by `New.weylRep κ e` at the entrywise complex conjugate of `g`.
* `New.gramForm`: the hermitian form `ξ* G η` of the Gram matrix `G = weylGramOver`.
* `New.decreasingPosition`, `New.highestVector`: the order that a vector `l` puts on the rows, and
  the evaluation vector at the frame of that order.
* `New.weylRep_coeff_eq_prod_weightMinors`: the matrix coefficient of `New.weylRep κ e` at a highest
  vector is a product of the functions `New.weightMinors`, products of principal minors.
* `New.schur_orthogonality`: Schur's orthogonality relations on the compact group U(n)^Φ.

Notions from other files:
* `New.schur`: The Schur matrix S_κ(z) of matrices z_τ of size n'_τ×n_τ. Row i holds chosen
  coordinates of b'_i(zy) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}. Here b'_i and b_j are the
  standard basis polynomials in the rows n' and n, and d is given by `New.schurDetExp`.
* `New.WeylIndex`: The type of families of chosen standard fillings over the places, in the case
  where the row type is the same finite type n at every place, that is
  `WeylIndexFamily (fun _ ↦ n) κ`; `WeylIndexFamily` allows a row type n_τ at each place τ.
* `New.nablaBasis`: For a family i of chosen standard fillings, the polynomial b_i, the product over
  the places τ of the minor products of the fillings i_τ.
* `New.weylEval`: For an array y, the vector of the values b_i(y).
* `New.weightMinors`: For a matrix `g` and integer weights `l`, the product over integers `t` of the
  principal minor of `g` on `{i | t ≤ l i}`, each factor with `t ≤ 0` divided by `det g`.

## Relation to the literature

Known; see `Lib.GLn.SchurModule.SchurNorm` and `Lib.GLn.SchurModule.MinorBasis` for sources.
-/

noncomputable section

/-!
## The conjugate representation, Gram form and highest vector

* `New.hcParameter`, `New.IsHCParam`: twice the Harish-Chandra parameter of a weight.
* `New.Exchange.schur_eq_one`: the Schur matrix when all columns have full height.
-/

section CompactRep

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New

variable {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
  {R : Type} [CommRing R] (κ : Φ → ℕ → ℕ) (e : Φ → ℤ) (l : Φ → n → ℤ) {s : n → ℤˣ}

/-! ### Highest vector and Harish-Chandra parameter -/

/-- For an integer vector l and an index i, the number of indices j with l_j > l_i. -/
def decreasingPosition (l : n → ℤ) (i : n) : ℕ := #{j : n | l i < l j}

/-- The complex evaluation vector of weight κ at the array with entry 1 in row a of block w
exactly in column #{j : l_w(j) > l_w(a)}, and 0 elsewhere. -/
def highestVector : WeylIndex n κ → ℂ := weylEval _ κ
  (permArray fun τ i ↦ decreasingPosition (l τ) i)

/-- The integer 2μ_p + N − 1 − 2p, entry p (counted from 0) of twice the Harish-Chandra parameter
μ + ρ in rank N, where μ_p = e_w + Σ_{p<h<N} κ_w(h) is the highest weight at the place w; the sum is
`diagramWeight (fun _ ↦ N) κ (w, p)`. -/
def hcParameter (N : ℕ) (w : Φ) (p : ℕ) : ℤ :=
  2 * (e w + diagramWeight (fun _ ↦ N) κ (w, p)) + N - 1 - 2 * p

/-- `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`, in some order: at each
place `w` the numbers `l w i` are distinct, and each of them is `hcParameter κ e (card n) w p` for
some position `p < card n`. As `hcParameter` is strictly decreasing in `p`, the position of `i` is
necessarily `decreasingPosition (l w) i`, the number of `j` with `l w i < l w j`. -/
def IsHCParam : Prop :=
  ∀ w : Φ,
    (l w).Injective ∧ ∀ i : n, ∃ p < Fintype.card n, l w i = hcParameter κ e (Fintype.card n) w p

variable {κ}

/-- The sesquilinear form (ξ,η) ↦ ξ* G η on complex coordinate vectors of weight κ, conjugate
linear in ξ, with G the integer Gram matrix. -/
def gramForm : (WeylIndex n κ → ℂ) →ₗ⋆[ℂ] (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ :=
  (dotProductBilin ℂ ℂ).compl₂ weylGramOver.mulVecLin ∘ₛₗ (starLinearEquiv ℂ).toLinearMap

/-- The Gram form at `ξ` and `η` is `ξ* G η` for the Gram matrix `G = weylGramOver`. -/
lemma gramForm_apply (ξ η : WeylIndex n κ → ℂ) : gramForm ξ η = star ξ ⬝ᵥ weylGramOver *ᵥ η := rfl

end New

end CompactRep

/-!
## Matrix coefficients and Schur's orthogonality relations on U(n)^Φ

* `New.exists_intertwining_mean`: averaging a matrix over a compact group gives an intertwiner.
-/

section SchurOrthogonality

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Fin _root_.Matrix.Fin _root_.Matrix.Norms.Operator _root_.GRHReadable.New.GL

namespace New

variable {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
  {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {l : Φ → n → ℤ} {s : n → ℤˣ}

/-- The index type `WeylIndex n κ` is never empty: it indexes the coordinates of a vector of norm
one. -/
instance instNonemptyWeylIndex : Nonempty (WeylIndex n κ) := by
  by_contra! h_empty
  simpa [weylNormSq] using weylNormSq_weylEval_permArray (κ := κ) (rowEquivFin fun _ ↦ n)

omit [DecidableEq Φ] in
/-- For any integer labels `l w : n → ℤ` of the rows at each place `w`, `highestVector κ l` is the
complex evaluation vector of weight `κ` at the array whose block `w` has entry 1 in row `a` exactly
at column `#{j : l w j > l w a}`, and 0 elsewhere. This highest vector has real (integer)
coordinates: it is its own complex conjugate. -/
lemma star_highestVector : star (highestVector κ l) = highestVector κ l := by
  refine (star_weylEval _).trans ?_
  rcongr
  simp [permArray]

omit [DecidableEq n] in
/-- For injective l, the position in decreasing order is a bijection onto {0, …, |n| − 1}, and
that for −l is the reversed one. -/
lemma exists_equiv_decreasingPosition {l : n → ℤ} (hl : l.Injective) :
    ∃ e : n ≃ Fin (Fintype.card n), ∀ a : n,
      decreasingPosition l a = e a ∧ decreasingPosition (-l) a = (e a).rev := by
  -- Enumerate `n` by `e` in the decreasing order of `l`; then `a` indices precede `e a` and
  -- `card n - 1 - a` follow it.
  obtain ⟨e, he⟩ : ∃ e : Fin (card n) ≃ n, ∀ a b, l (e b) < l (e a) ↔ a < b := by
    simpa using exists_equiv_fin_lt_iff (neg_injective.comp hl)
  refine ⟨e.symm, e.forall_congr_right.1 fun a ↦ ?_⟩
  simp [decreasingPosition, card_filter, ← e.sum_comp, filter_gt_eq_Iio, he, filter_lt_eq_Ioi,
    Nat.sub_sub, add_comm 1]

end New

end SchurOrthogonality

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Semisimple representations: conjugacy, continuity, cancellation and stable lattices

This file studies representations `r : G →* GL n k` over an algebraically closed field `k` of
characteristic zero, with semisimplicity expressed by `New.IsTraceNondeg r`. It proves the
Wedderburn–Artin decomposition for maps with semiprime span and Clifford's theorem for
restriction to a normal subgroup. It then shows that equal traces give conjugate
representations, and that continuity follows from the trace. It treats twists by characters
and the cancellation of characters. For continuous ℓ-adic representations of compact groups it
constructs stable lattices over rings of integers `O`.

## Main definitions and results

* `New.IsTraceNondeg.exists_conj_of_trace_eq`: equal traces give conjugate representations.
* `New.IsTraceNondeg.continuous_of_trace`: continuity from the trace.
* `New.IsTraceNondeg.exists_cancel_chars`: if two representations have the same trace after
  subtracting two families of characters with no common member, this common function is the trace
  of a representation.
* `New.eventually_exists_isLatticeIn`: a continuous representation r of a compact group has a
  lattice over every large enough O.

Notions from other files:
* `New.IsTraceNondeg`: Non-degeneracy of the trace form on the span of r(G): any x in that span with
  tr(x r(g)) = 0 for all g is zero.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`, where the
  class `ThePrime ℓ` records that ℓ is the fixed prime.

## Relation to the literature

Known; see `Lib.GaloisRep.Pseudocharacter.Pseudorepresentations` for sources.
-/

noncomputable section

/-!
## Wedderburn–Artin, Clifford's theorem and conjugacy from traces

For a map `ρ : G →* B` into a finite-dimensional algebra, semisimplicity is used in the form
`New.HasSemiprimeSpan k ρ`. The Wedderburn–Artin theorem writes the restriction of `ρ` to a normal
subgroup as an algebra map out of a product `New.PiMatrix` of matrix algebras. Maps out of such a
product are compared through the matrix units `New.piMatrixUnit`.

* `New.exists_rep_of_trace`: a tracial form with natural values at the matrix units is a character.
* `New.IsTraceNondeg.comp`: restriction to a normal subgroup stays semisimple (Clifford).
-/

section SemisimpleReps

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.Fintype _root_.ConjAct _root_.IsArtinianRing _root_.GRHReadable.Set _root_.Set _root_.Algebra _root_.Pi _root_.Units _root_.LinearMap

namespace New

variable {k G H n N B : Type} [Field k] [Group G] [Fintype n] [DecidableEq n] [Fintype N]
  [DecidableEq N] {m : ℕ} {d : Fin m → ℕ}
  {r : G →* GL n k} [∀ i, NeZero (d i)]

/-! ### Products of matrix algebras and idempotents -/

/-- The R-algebra homomorphism from ∏_i M_{m_i}(R) to matrices indexed by the disjoint union of
the m_i, sending a family of square matrices to the block diagonal matrix. -/
@[simps!]
def blockDiagonalAlgHom {R o : Type*} {m : o → Type} [CommRing R] [DecidableEq o] [Fintype o]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] :
    (∀ i : o, Matrix (m i) (m i) R) →ₐ[R] Matrix (Σ i : o, m i) (Σ i : o, m i) R :=
  AlgHom.mk'
    { toFun := blockDiagonal'
      map_one' := by simp
      map_mul' := by simp [Pi.mul_def]
      map_zero' := by simp
      map_add' := by simp }
    (by simp)

attribute [local ext] ext_linearMap

/-! ### Intertwiners between algebra maps -/

/-! ### The Wedderburn decomposition and its consequences -/

/-! ### Continuity -/

end New

end SemisimpleReps

/-!
## Twists by characters and cancellation of characters

* `New.twistByChar`, `New.IsTraceNondeg.twist`: the twist by a character, which keeps nondegeneracy.

The proof of `New.IsTraceNondeg.exists_cancel_chars` decomposes both sides at once through a product
of matrix algebras (`New.exists_wedderburn`). It then shows that the common virtual character has
multiplicities in `ℕ`.
-/

/-!
## Stable lattices for ℓ-adic representations of compact groups

* `New.Selmer.IsLatticeIn`: a representation u with values in matrices over O is conjugate to a
  given ℓ-adic representation r.

Auerbach's lemma (`New.exists_auerbach`) gives a basis in which all entries have norm at most 1.
Baire's theorem and compactness put them in one finite extension.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.PadicLimitsValuation
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraicity from ℓ-adic bounds, roots of unity as limits, and the ℓ-adic valuation

This file proves three groups of facts. `New.isAlgebraic_of_norm_complexToCp_le` shows that a
complex number that stays ℓ-adically bounded under all isomorphisms ℂ ≅ ℚ̄_ℓ, for one prime ℓ, is
algebraic. The second section approximates the roots of unity ζ in ℂ_p with ζ^{q_p} = ζ by images of
integers of K = ℚ(√−d); the third collects properties of the ℓ-adic valuation and of coefficient
rings.

* `quadInt d` is the ring of integers of K inside ℂ, and a `PadicPlace p` fixes a map ιₚ : ℂ → ℂ_p.
* `primeNorm d p` is the number q_p, equal to p² if the Legendre symbol `chiK d p` = (p/d) is −1 and
  to p otherwise.
* v = `New.ellVal` is the normalised valuation on ℚ̄_ℓ = `PadicAlgCl ℓ`, truncated to 0 on elements
  of norm at least 1, so that its values lie in [0, ∞].
* O denotes a ring in `New.CoeffRing ℓ`: the ring of integers of a finite Galois extension of ℚ_ℓ
  inside ℚ̄_ℓ. `ThePrime ℓ` says that ℓ is prime.

## Main definitions and results

* `New.mem_normPairClosure_of_pow_eq`: an element `ζ` of `ℂ_p` of norm 1 with `ζ ^ q_p = ζ` is a
  limit of images of integers `α` of `K`, in such a way that the image of `α ᾱ` tends to
  `ζ ^ (p + 1)`.
* `New.CoeffRing.normLength`, `New.CoeffRing.normLength_addVal`: the rescaling of lengths of
  O-modules that sends the additive valuation of x to v(x), so that they become comparable for
  different O.
* `New.CoeffRing.eventually_exists_isPrimitiveRoot`: all large O hold a primitive k-th root of
  unity.

## Relation to the literature

Known result: Teichmüller representatives as limits of powers. Source: Serre, Local Fields, Chapter
II.
-/

/-!
## An ℓ-adic criterion for algebraicity of complex numbers

A transcendental number can be sent to any transcendental element of `PadicAlgCl ℓ` by
`New.exists_ringEquiv_extend`, and these elements have unbounded norm.
-/

namespace New

/-!
## Roots of unity as limits of integers of `K`

Proof idea: lift the residue of `ζ` to an integer `a` of `K` and take the powers `a ^ q_p ^ n`.
-/

/-!
## The normalised ℓ-adic valuation and normalised lengths

We have v(x) = −log_ℓ |x| for |x| ≤ 1, with v(ℓ) = 1 and v(0) = ∞, and v(x) = 0 for |x| ≥ 1.
By this truncation, v is in general only subadditive on products (`New.ellVal_mul_le`). Each O is an
instance of `New.PadicIntegerRing`; in particular O/x is finite for x ≠ 0.
-/

section Valuation

open _root_.IsDiscreteValuationRing _root_.Real _root_.ENNReal _root_.NeZero

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {x y : PadicAlgCl ℓ} {c : NNReal}

/-! ### The valuation on ℚ̄_ℓ -/

@[simp]
lemma ellVal_pow (k : ℕ) : ellVal (x ^ k) = k * ellVal x := by
  obtain rfl | hk := eq_or_ne k 0
  · simp [ellVal]
  obtain rfl | hx_ne := eq_or_ne x 0
  · simp [ellVal, hk]
  · simp [← mul_neg, ellVal, logb_pow, hx_ne]

@[simp]
lemma ellVal_ell : ellVal (ℓ : PadicAlgCl ℓ) = 1 := by
  simp [norm_p_eq_inv, ellVal, NeZero.ne, Fact.out]

namespace CoeffRing

/-! ### Coefficient rings: units, lengths, roots of unity and finite quotients -/

variable (O) in
/-- A chosen uniformiser of the discrete valuation ring `O`. -/
protected noncomputable def uniformizer : ↑O := (exists_irreducible O).choose

/-- Normalised length: the additive map sending n to n·v(ϖ) and ∞ to ∞, where ϖ is the chosen
uniformiser `O.uniformizer` and v(ℓ) = 1. The value does not depend on the choice of ϖ
(`normLength_natCast_of_irreducible`). -/
noncomputable def normLength : ℕ∞ →+ ℝ≥0∞ :=
  AddMonoidHom.ENatMap
    { toFun n := n * (-logb ℓ ‖O.uniformizer.val‖).toNNReal
      map_zero' := by simp
      map_add' := by simp [add_mul] }

@[simp]
lemma normLength_natCast_mul (k : ℕ) (g : ℕ∞) : O.normLength (k * g) = k * O.normLength g := by
  simp [← nsmul_eq_mul]

@[gcongr]
lemma normLength_mono : Monotone O.normLength := fun a b hab ↦ by
  obtain ⟨c, rfl⟩ := le_iff_exists_add.1 hab
  simp

end CoeffRing

end Valuation

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Characters
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# p-adic avatars of Hecke characters and local conditions for twists and characters

The file constructs the `p`-adic avatar of an algebraic Hecke character of a totally complex field
`K`. This is a continuous character of the absolute Galois group `Γ`, defined after fixing
`ι : ℂ ≃ ℚ̄_p`. The file then studies local conditions on a Galois representation `r` at a place `A`
of `Ω`: finite type, good, Hodge–Tate jumps, and polynomials killing an element.

## Main definitions and results

* `New.AlgHeckeChar.avatar`: the continuous character of `Γ` obtained from an algebraic Hecke
  character `(θ, n)` by correcting `ι ∘ θ` at the places above `p`. It is multiplicative in
  `(θ, n)`.
* `New.GaloisRep.localConditions_twist`: how the local conditions `New.GaloisRep.IsFiniteTypeAt`
  (finite type), `New.GaloisRep.IsGoodAt` (unramified, or crystalline above `ℓ`),
  `New.GaloisRep.JumpsRelAt` (Hodge–Tate jumps) and `New.GaloisRep.PolyKillsAt` (a polynomial kills
  an element) behave when a representation is multiplied by a character. It collects the four
  lemmas `IsFiniteTypeAt.twist`, `IsGoodAt.twist`, `JumpsRelAt.twist` and `PolyKillsAt.twist`.
* `New.Period.isPotentiallyCrystalline_of_unramified_char`: take a continuous `p`-adic character `ν`
  of an open subgroup of `G_p`, trivial on inertia near `1`. An algebra on which `ν` acts by scalars
  is potentially crystalline (`IsPotentiallyCrystalline.of_unramified_char`) with the jumps of the
  trivial action (`jump_eq_jump_one_of_unramified_char`). Weil elements act on its Weil–Deligne
  representation through `ν` (`isKilledBy_X_sub_C_of_unramified_char`).
* `New.GaloisRep.localConditions_char_of_finite_image_inertia`: the conditions for a character with
  finite image on inertia, collected from `IsFiniteTypeAt.scalar_of_finite_image_inertia`,
  `hasJumpsAt_zero_of_finite_image_inertia` and `polyKillsAt_X_sub_C_of_finite_image_inertia`.
* `New.GaloisRep.AvatarCompatAt`: local-global compatibility for the ℓ-adic avatar
  `New.AlgHeckeChar.avatar` of an algebraic Hecke character θ of a totally complex field E;
  `New.GaloisRep.AvatarCompatAt.isSphericalAbove_of_unramified` is its consequence where θ is
  unramified.
* `New.GaloisRep.avatarCompatAt_of_type_eq_zero`: it holds at a place w of E if the infinity type
  vanishes at the embeddings over w.

Notions from other files:
* `New.AlgHeckeChar`: The type of algebraic Hecke characters of K: pairs (θ, n) of a character of
  the finite ideles and its infinity type, as in `New.algHeckeChars`.
* `New.Period.IsPotentiallyCrystalline`: the elements of `Bmax ⊗ T` fixed by all `g` near `1`
  (`New.Period.Dpcris`) span `Bmax ⊗ T` over `Bmax`.
* `New.GaloisRep.HasJumpsAt`: For each local datum at `A` with embedding `e`, each `g` in
  `Gal(ℚ̄_ℓ/ℚ_ℓ)` and the embedding `γ` of `ℚ̄_ℓ` in `ℂ_ℓ` given by `g`, the Hodge–Tate jumps of
  `r` at `γ`, with multiplicity, are `J` at the embedding `ι_ℓ⁻¹ ∘ g⁻¹ ∘ e` of `E` in `ℂ`.
* `New.Period.IsKilledBy`: `T` is potentially crystalline and the polynomial `P` kills
  `New.Period.linearFrob ρ s k`, the `Bmax`-linear extension of `φ ^ k s ⊗ ρ s` from `Dpcris`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.

## Relation to the literature

Known result: Characters with finite image on inertia are potentially crystalline of weight 0. Only
the potentially unramified case of the theorem on locally algebraic characters is covered, together
with the jumps and the action of Weil elements. The period is a solution of Lang's equation for GL_1
in A_inf with coefficients, and no Lubin–Tate theory is used. Source: B. Conrad, Lifting global
representations with local properties (preprint 2011), Appendix B; J.-P. Serre, Abelian l-adic
representations (1968), III, Appendix.

See also `Lib.ClassField.Avatar.LocalGlobalCompatibility` and
`Lib.PadicHodge.Crystalline.Regularity`.
-/

/-!
## p-adic avatars of algebraic Hecke characters

Let `K` be a totally complex number field with absolute Galois group `Γ`, and fix `ι : ℂ ≃ ℚ̄_p`. An
algebraic Hecke character (`New.AlgHeckeChar`) is a pair `(θ, n)`: a character of the finite ideles
with open kernel (`θ.character` in the code) and integers `n σ` (`θ.infinityType σ`), with
`θ x = ∏ σ, σ x ^ (-n σ)` on `Kˣ`. Correcting `ι ∘ θ` at the places above `p` gives a character that
is trivial on `Kˣ`, so it comes from `Γ` by `New.exists_comp_artinMap`.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Finset _root_.Finset

variable {K : Type} [Field K] [EmbeddedNumberField K] {p : ℕ} [Fact p.Prime] [PadicIso p]
  [IsTotallyComplex K] (θ : AlgHeckeChar K)

/-- There is a homomorphism `av` from algebraic Hecke characters `(θ, n)` to characters of `Γ` with
values in `ℚ̄_pˣ` such that (a) `av θ` is continuous and (b) if `g` maps to the Artin symbol of the
finite idele `x`, then `av θ g = ι (θ x) * ∏ σ, (ι σ x) ^ n σ`. Here `Γ = Gal(Ω/K)` with `Ω` an
algebraic closure of `K`, and `ι` is the fixed isomorphism `ιℓ : ℂ ≃ ℚ̄_p`, `θ x` is
`θ.character x`, `n σ` is `θ.infinityType σ`, and `ι σ x` (written with `adeleExtension`) is the
image of the component of `x` at the prime induced by `ι ∘ σ`.

A case of Weil's construction of Galois characters attached to algebraic Hecke characters, for `K`
totally complex. -/
lemma exists_avatar :
    ∃ av : AlgHeckeChar K →* Gal(Ω/K) →* (PadicAlgCl p)ˣ, ∀ θ : AlgHeckeChar K,
      -- (a) the avatar is continuous
      Continuous (av θ) ∧
      -- (b) its value on the Artin symbol of an idele `x`
      ∀ (x : (𝔸f K)ˣ) (g : Gal(Ω/K)), artinMap Gal(Ω/K) x = ⟦g⟧ →
        (av θ g).val = ιℓ (θ.character x) *
          ∏ σ : K →+* ℂ, adeleExtension (ιℓ.toRingHom.comp σ) x ^ θ.infinityType σ := by
  -- The right-hand side `ψ θ` is a continuous character of the ideles, trivial on `Kˣ`, so it
  -- factors through the Artin map by `exists_comp_artinMap`.
  let ψ (θ : AlgHeckeChar K) : (𝔸f K)ˣ →* (PadicAlgCl p)ˣ :=
    (Units.map ιℓ).comp θ.character * ∏ σ : K →+* ℂ,
      Units.map (adeleExtension (ιℓ.toRingHom.comp σ)).toMonoidHom ^ θ.infinityType σ
  have hψ_cont (θ : AlgHeckeChar K) : Continuous (ψ θ) := by
    -- `θ` has open kernel, and the embeddings `adeleExtension` are continuous.
    refine .mul (.of_isOpen_ker _ (isOpen_mono (fun x hx ↦ ?_) θ.property.1)) ?_
    · simp [MonoidHom.mem_ker.1 hx]
    · simp only [MonoidHom.coe_finsetProd, Finset.prod_fn]
      exact continuous_finsetProd _ fun σ _ ↦ (continuous_adeleExtension _).units_map.zpow _
  have hψ_rat (θ : AlgHeckeChar K) (x : Kˣ) : ψ θ (principalIdele x) = 1 := by
    -- `θ x = ∏ σ, σ x ^ (-n σ)` cancels the product.
    have h_rat : (θ.character (principalIdele x)).val = ∏ σ : K →+* ℂ, σ x ^ (-θ.infinityType σ) :=
      θ.property.2 x
    simp [ψ, Units.ext_iff, h_rat, prod_eq_zero_iff, zpow_ne_zero]
  have h_factor (θ : AlgHeckeChar K) : ∃ μ : Gal(Ω/K) →* (PadicAlgCl p)ˣ, Continuous μ ∧
      ∀ (x : (𝔸f K)ˣ) (g : Gal(Ω/K)), artinMap Gal(Ω/K) x = ⟦g⟧ → μ g = ψ θ x :=
    exists_comp_artinMap Gal(Ω/K) (ψ θ) (hψ_cont θ) (hψ_rat θ)
  choose μ hμ_cont hμ using h_factor
  -- The Artin map is onto, so `μ θ` is determined by `ψ θ`, which is multiplicative in `θ`.
  have hμ_mul (θ θ' : AlgHeckeChar K) : μ (θ * θ') = μ θ * μ θ' := by
    ext g : 1
    obtain ⟨x, hx⟩ := artinMap_surjective Gal(Ω/K) ⟦g⟧
    have hψ_mul : ψ (θ * θ') x = ψ θ x * ψ θ' x := by
      simp [ψ, AlgHeckeChar.character, AlgHeckeChar.infinityType, zpow_add, prod_mul_distrib,
        mul_mul_mul_comm]
    rw [MonoidHom.mul_apply, hμ _ x g hx, hμ θ x g hx, hμ θ' x g hx, hψ_mul]
  exact ⟨.mk' μ hμ_mul, fun θ ↦ ⟨hμ_cont θ, fun x g hg ↦ by simp [ψ, hμ θ x g hg]⟩⟩

namespace AlgHeckeChar

/-- The p-adic avatar: a chosen homomorphism sending the algebraic Hecke character (θ, n) to the
continuous character μ of Γ with μ(Art x) = ι(θ(x)) ∏_σ (ισ)(x)^{n_σ}. Here ι is `ιℓ` and (ισ)(x) is
the image under ισ of the component of x at the prime induced by ισ. Its defining properties are
`continuous_avatar` and `avatar_apply_of_artinMap_eq`. -/
noncomputable def avatar : AlgHeckeChar K →* Gal(Ω/K) →* (PadicAlgCl p)ˣ :=
  (exists_avatar (K := K)).choose

/-- Let `θ` be an algebraic Hecke character of the totally complex number field `K`, with infinity
type `n`. Its `p`-adic avatar `avatar θ` is the Galois character `μ` with
`μ(Art x) = ι(θ(x)) ∏_σ (ισ)(x)^{n_σ}`, where `ι` is the chosen isomorphism `ℂ ≅ ℚ̄_p`. This lemma
states that `avatar θ` is continuous. -/
@[fun_prop]
lemma continuous_avatar : Continuous (avatar θ) :=
  (exists_avatar.choose_spec θ).1

/-- The defining formula of the avatar of `(θ, n)`. If the class of `g` is the Artin symbol of the
finite idele `x`, then `avatar θ g = ι (θ x) * ∏ σ, (ι σ x) ^ n σ`. Here `ι` is `ιℓ : ℂ ≃ ℚ̄_p`,
`θ x` and `n σ` are `θ.character x` and `θ.infinityType σ`, and `ι σ x`, written with
`adeleExtension`, is the image under `ι ∘ σ` of the component of `x` at the prime induced by
`ι ∘ σ`. -/
lemma avatar_apply_of_artinMap_eq {x : (𝔸f K)ˣ} {g : Gal(Ω/K)} (hg : artinMap Gal(Ω/K) x = ⟦g⟧) :
    (avatar θ g).val = ιℓ (θ.character x) *
      ∏ σ : K →+* ℂ, adeleExtension (ιℓ.toRingHom.comp σ) x ^ θ.infinityType σ :=
  (exists_avatar.choose_spec θ).2 x g hg

/-- Let `A` lie over the place `v`, and suppose that `v ∤ p`, or that the exponent
`n σ = θ.infinityType σ` is zero for every `σ` such that `ι ∘ σ` induces `v`. If `g` lies in the
decomposition group of `A` and its class is the local Artin symbol of `x` at `v`, then the avatar of
`(θ, n)` takes at `g` the value `ι (θ x)`, where `x` is viewed as the idele `locIdele v x` supported
at `v`. -/
lemma avatar_localArtin {A : ValuationSubring Ω} {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hA : IsPlaceOver A v)
    (hv : ↑p ∉ v.asIdeal ∨ ∀ σ : K →+* ℂ, inducedPrime σ = v → θ.infinityType σ = 0)
    {x : (v.adicCompletion K)ˣ} {g : decompGroup Gal(Ω/K) A}
    (hg : localArtin Gal(Ω/K) A v x = ⟦g⟧) :
    (avatar θ g).val = ιℓ (θ.character (locIdele v x)) := by
  -- The global Artin symbol of `locIdele v x` is the local symbol of `x`.
  have h_artin : artinMap Gal(Ω/K) (locIdele v x) = ⟦g.val⟧ := by
    simp [hA.artinAt_eq_of_localArtin_eq hg]
  -- Each factor of the product in `avatar_apply_of_artinMap_eq` is `1`.
  have h_factor (σ : K →+* ℂ) :
      adeleExtension (ιℓ.toRingHom.comp σ) (locIdele v x) ^ θ.infinityType σ = 1 := by
    rcases eq_or_ne (inducedPrime σ) v with rfl | hσ
    · -- The place induced by `σ` lies above `p`, so the exponent is zero.
      rw [hv.resolve_left (not_not.2 (natCast_mem_placeOfEmb _)) σ rfl, zpow_zero]
    · -- At the place induced by `σ` the idele has component `1`.
      -- (Without excluding the last simp lemma `adeleExtension` does not unfold.)
      simp [adeleExtension, locIdele_apply_of_ne hσ, -RingEquiv.toRingHom_eq_coe]
  rw [θ.avatar_apply_of_artinMap_eq h_artin, prod_eq_one fun σ _ ↦ h_factor σ, mul_one]

end AlgHeckeChar

end New

/-!
## Local conditions at a place and closure properties of killing polynomials

The local conditions on a representation `r` of `Gal(Ω/E)` at a place `A` of `Ω` used here are:
* `New.GaloisRep.IsFiniteTypeAt`: trivial on inertia near `1` away from `ℓ`, potentially
  crystalline above `ℓ`;
* `New.GaloisRep.IsGoodAt`: unramified away from `ℓ`, crystalline above `ℓ`;
* `New.GaloisRep.PolyKillsAt`: a polynomial kills `r s` away from `ℓ` and, above `ℓ`, kills
  `linearFrob` of each Weil pair `(s, k)`, its action on the Weil–Deligne representation.
-/

/-! ## Local conditions of the twist of a representation by a character -/

/-!
## Potential crystallinity of p-adic characters unramified near 1

Let `Γ` be a topological group and `toGp`, from the instance `𝒥 : OverGp Γ p`, the given
homomorphism from `Γ` to `G_p`. If `toGp` is an open embedding, a continuous `p`-adic character `ν`
of `Γ` that is trivial on inertia near `1` is potentially crystalline. The monoid
`New.Period.FrobGal = ℕ × G_p` acts on `New.Period.Ainf`, the pair `(k, s)` as `φ ^ k s`.
`New.Period.IsWeilPair s k` says that `s` acts on the residue field as `x ↦ x ^ (1 / p ^ k)`.

* `New.Period.exists_unramified_period`: a case of Lang's theorem, a unit `y` of `A_inf ⊗ T`, for a
  finite free `ℤ_p`-algebra `T` and `a ∈ T`, with `φ ^ k s y = y` and `s y = a ^ k y` for every Weil
  pair `(s, k)`, when `1 - a` is nilpotent modulo `p`.
-/

/-!
## Local conditions for characters and for avatars with vanishing type

The local conditions `New.GaloisRep.IsFiniteTypeAt`, `New.GaloisRep.IsGoodAt`,
`New.GaloisRep.HasJumpsAt` and `New.GaloisRep.PolyKillsAt` for characters, at a valuation subring A
of Ω over a place w of E.
-/

namespace New.GaloisRep

open _root_.NumberField _root_.Matrix.GeneralLinearGroup _root_.Polynomial _root_.GRHReadable.New.Period _root_.QuotientGroup _root_.GRHReadable.New.AlgHeckeChar

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [EmbeddedNumberField E]
  {A : ClosurePlace} {w : FinPlace E} {μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}
  {m : Type} [Fintype m] [DecidableEq m]

variable [IsTotallyComplex E] (θ : AlgHeckeChar E)

/-! ### Avatars of algebraic Hecke characters -/

/-- If w ∤ ℓ and θ is unramified at w, the ℓ-adic avatar of θ at a geometric Frobenius at A over
w equals ι of the value of θ at the local idele of the chosen uniformiser at w. -/
lemma _root_.GRHReadable.New.AlgHeckeChar.avatar_frob (hA : IsPlaceOver A w) (hℓ : ↑ℓ ∉ w.asIdeal)
    (h_unr : New.CharUnramifiedAt θ.character w) {s : Gal(Ω/E)} (hs : IsFrob A w.q s⁻¹) :
    (avatar θ s).val = ιℓ (heckeCoeff θ.character ∅ w) := by
  -- The class of `s` is the local Artin symbol of an `x` with the valuation of a uniformiser.
  obtain ⟨x, hx, hxs⟩ := hA.exists_localArtin_eq_of_isFrob hs
  -- Off `ℓ` the avatar at `s` is `ιℓ (θ x)`, and `θ x` depends only on the valuation of `x`.
  simp [hx, h_unr.apply_locIdele_eq_zpow x, heckeCoeff, θ.avatar_localArtin hA (.inl hℓ) hxs]

/-- For most geometric Frobenius elements s at places w (the filter `New.mostFrobenii`), the avatar
of θ at s is ι of the value of θ at the chosen uniformiser at w. -/
lemma _root_.GRHReadable.New.AlgHeckeChar.eventually_avatar_frob :
    ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (avatar θ y.frob).val = ιℓ (heckeCoeff θ.character ∅ y.place) := by
  -- Almost all places are unramified for `θ` and prime to `ℓ`.
  obtain ⟨h_open, -⟩ := θ.property
  have h_good : ∀ᶠ w : FinPlace E in .cofinite, CharUnramifiedAt θ.character w ∧ ↑ℓ ∉ w.asIdeal :=
    (eventually_unramified _ h_open).and (finite_natCast_mem ℓ).compl_mem_cofinite
  exact eventually_mostFrobenii h_good fun y ⟨h_unr, hℓ⟩ ↦
    θ.avatar_frob y.isPlaceOver hℓ h_unr y.isFrob_inv

end New.GaloisRep
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Limit.CrystallineLimit
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Uniform period bounds and limits of crystalline lattices with bounded jumps

Let `A = New.Period.Amax` and `B = New.Period.Bmax`, with tensor products over `ℤ_p`. A continuous,
trace-nondegenerate `p`-adic limit of continuous crystalline representations with jumps in `[0, h]`
is crystalline. The limit is formulated through representations of the group ring `ℤ_p[G]`,
restricted along a multiplicative map from a local Galois group.

## Main definitions and results

* `New.Period.IsCrystallineUpTo`: crystalline with all Hodge–Tate jumps (`New.Period.jump`) in [0,
  h].
* `New.Period.PadicRep`: a matrix representation of Γ over Q̄_p, bundled with its index set.
* `New.Lift.uniform_period_bound`: one element `a` of the period ring `A = New.Period.Amax` bounds
  the denominators of the periods of all crystalline `ℤ_p`-lattices with Hodge–Tate jumps in
  `[0, h]` (`New.Period.IsCrystallineUpTo`). The element `a` is chosen for the given `Γ`, with its
  `OverGp Γ p` instance (the map `toGp` to `G_p`), and for the given `h`.
* `New.Period.exists_finite_groupRing_quotient`: the image of `ℤ_p[G]` in finitely many continuous
  representations is a finite free `ℤ_p`-algebra with the properties
  `New.Period.IsFiniteGroupRingQuotient`.
* `New.Period.isCrystalline_of_trace_limit`: the limit theorem.

Notions from other files:
* `New.Period.IsCrystalline`: T is crystalline: the elements of B⊗T fixed by all of Γ span B⊗T over
  B.
* `New.Period.Amax`: Colmez's period ring A_max, the p-adic completion of A_inf[X]/(pX − ξ).
* `New.Period.Bmax`: The period ring B = B^+[1/μ] (Colmez's B_max, used in place of Fontaine's
  B_cris), over which crystalline representations are defined; B^+ = A[1/p] is `New.Period.BPlus`.
* `New.IsTraceNondeg`: for a representation r, any x in the span of r(G) with tr(x r(g)) = 0 for all
  g is zero.
* `OverGp Γ p`: a group Γ with a homomorphism `toGp` to G_p = Gal(Q̄_p/Q_p) whose image is open.
* `New.Period.fixedPeriods ρ B F`: the elements of B ⊗ T fixed by `toGp g ⊗ ρ g` for F-almost all g.
* `New.Lift.Chart` c with `c.IsChartOf j`: a chart W(F_q)⟦X⟧ → A_inf with coefficients `WittFq c.f`,
  sending X to z; `IsChartOf j` says that every g in G_p that fixes `WittFq c.f` pointwise and fixes
  θ(z) lies in j(Γ).
* `New.Lift.AdicBasis I A`: for an ideal I of a ring Λ and a Λ-module A, a topological basis of A
  for the I-adic topology, with coordinate forms.

## Relation to the literature

Known; see `Lib.PadicHodge.Limit.TraceLimit` and `Lib.PadicHodge.RadiusLemma` for sources.
-/

/-! ## Crystalline modules with Hodge–Tate jumps in [0, h] -/

namespace New.Period

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Module

variable {p : ℕ} [ThePrime p]
  {Γ T R : Type} [Group Γ] [OverGp Γ p] [AddCommGroup T] [Module ℤ_[p] T] [CommRing R] [Module R T]
  [Algebra ℤ_[p] R] [IsScalarTower ℤ_[p] R T]

/-- A finite index type m with a group homomorphism Γ → GL_m(ℚ̄_p): a matrix representation of
unspecified dimension. -/
structure PadicRep (Γ : Type*) [Group Γ] (p : ℕ) [ThePrime p] where
  /-- The index set of the rows and columns. -/
  {Index : Type}
  /-- The index set is finite. -/
  [fintypeIndex : Fintype Index]
  [decEqIndex : DecidableEq Index]
  /-- The homomorphism from `Γ` to invertible matrices over the algebraic closure of `ℚ_p`. -/
  rep : Γ →* GL Index (PadicAlgCl p)

attribute [instance] PadicRep.fintypeIndex PadicRep.decEqIndex

end New.Period

/-! ## The uniform period bound -/

/-!
## Limits of crystalline representations in group-ring form

A continuous, trace-nondegenerate `p`-adic limit of continuous crystalline representations with
jumps in `[0, h]` is crystalline.

Representations of a compact group `G` are extended to the group ring (`New.Period.groupRingHom`)
and restricted along a multiplicative map `w : Δ →* ℤ_p[G]` from a local Galois group
(`New.Period.viaGroupRing`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.HeckeTower.HeckeData
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke elements in group rings, marked triples, local terms and neat levels

Hecke operators for a group `G` with a subgroup `K` are realised inside the group ring `k[G]`, so
they act on every representation of `G` without convolution. With this, the file sets up the data
for counting fixed points of Hecke correspondences for a CM field `E` over K₀ = ℚ(√-d₀). A rigidity
result for frames then shows that the objects counted have no automorphisms at deep level: levels
inside a large place are neat.

## Main definitions and results

* `New.Variety.fixedToEigen`: the elements that send `K`-fixed vectors to eigenvectors of a
  subgroup, in every representation.
* `New.Variety.MarkedTriple`, `New.Variety.countTerm`: triples (coset, rational matrix, mark) and
  the term that an orbit of triples contributes; `New.Variety.IsRegularHecke`: only separable
  matrices contribute.
* `New.Variety.IsSafe`, `New.Variety.invHeckeIsogeny`, `New.Variety.heckeSum`: the safe split places
  and the Hecke elements that appear in the congruence relation.
* `New.Variety.localTerm`: the local term of a fixed point, a polynomial whose coefficients are
  built from the roots of the characteristic polynomial.
* `New.Variety.IsSignedFrameFor.similitude_and_root_norm`: an automorphism scales the form, and its
  eigenvalues have equal moduli.
* `New.Variety.IsSignedFrameFor.eq_one_of_congr_large_norm`: if such an automorphism is congruent to
  `1` modulo an ideal of large norm, it is `1`.
* `New.Variety.eventually_isNeat`: hence levels inside a large place are neat.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K; for χ = 1, the K-fixed vectors.
* `New.ofSplitPlace`: For a split place w, the homomorphism sending g in GL_n(E_w) to the unitary
  finite adelic matrix with component g at w and 1 off w, w̄.
* `New.Variety.GU`: The unitary similitudes: the frames of the scalar forms `c • 1`, `c > 0`
  rational. `New.Variety.GUPlus`: those whose inverse has integral entries.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1;
  `New.stdLevel` is its subgroup of integral points, `New.stdSpace E n` the definite space with form
  `1`.
* `New.basicCosetRep U`: for a subspace U of k_wⁿ of dimension r (k_w the residue field at w), a
  chosen g in GL_n(E_w) with g and ϖg⁻¹ integral, det g of valuation r, and U the kernel of the
  reduction of g.
* `New.levelOf w H`: the elements of `New.stdLevel` whose reductions modulo the places `w i` lie in
  `H`; `New.classAut Γ K g`: the stabiliser Γ ∩ gKg⁻¹ of the coset gK.

## Relation to the literature

Known; see `Lib.Shimura.HeckeTower.Model`, `Lib.Shimura.IntegralModel.TowerExistence` and
`Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

noncomputable section

/-!
## The Hecke algebra inside the group ring, acting on fixed vectors

* `New.Variety.cosetFn`: the map `k[G] → k[G / K]`, `[g] ↦ [gK]`.
-/

/-!
## Marked triples, safe places and Hecke elements in the fixed point count

`Φ v` is the embedding chosen by the CM type at the infinite place `v`, and `v₀` is the one place at
which the hermitian forms may be indefinite. `New.Variety.IsSignedFrame x J` says that the adelic
matrix `x` is a frame for a rational form β that is positive definite off `v₀`, with β J positive
definite at `v₀`. `New.Variety.toFinGL` embeds rational matrices in adelic ones.
-/

section HeckeData

open _root_.NumberField _root_.Cardinal _root_.Polynomial _root_.Module _root_.Matrix.GeneralLinearGroup _root_.Prod _root_.MulAction

variable (E : Type) [Field.{0} E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype.{0} n] [DecidableEq n] {d d₀ : ℕ} [Fact (d % 4 = 3)]

namespace New.Variety

/-- The finite places w of E with w̄ ≠ w, that is, those split over the maximal real subfield. -/
abbrev SplitFinPlace : Type := {w : FinPlace E // w.IsSplit}

variable {E : Type}
  [Field.{0} E]
  [CMBase E]
  {n : Type}
  [Fintype.{0} n]
  [DecidableEq n]
  (t : E →+* ℂ)
  {ν : ℕ}
  (α : Fin ν → 𝓞 E)
  (P : E[X])
  (μ : ℂ)
  (k : Type*)
  [CommRing k]
  (𝔑 : 𝓞 E)

/-! ### Split places and the Hecke elements of the congruence relation -/

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] (v : SplitFinPlace E)

/-- For a split place v, the homomorphism sending g in GL_n(E_v) to the adelic matrix that is
g⁻ᵀ at v, the conjugate of g at v̄, and 1 elsewhere. -/
def conjAtSplit : GL n (LocField (v : FinPlace E)) →* GL n (𝔸f E) :=
  (invTransposeGL (n := n)).toMonoidHom.comp
    (MonoidHom.comp (N := Gf E n) (U 1).subtype (ofSplitPlace v.property))

/-- For a split place v, the homomorphism sending an adelic matrix to the inverse transpose of
its component at v, in GL_n(E_v); a left inverse of `New.Variety.conjAtSplit` at v. -/
def dualComponent : GL n (𝔸f E) →* GL n (LocField (v : FinPlace E)) :=
  (invTransposeGL (n := n)).symm.toMonoidHom.comp (Matrix.GeneralLinearGroup.map (evalAt v.val))

end

variable (n)

section

variable {E : Type}
  [Field.{0} E]
  [NumberField E]
  [IsCMField E]
  (n : Type)
  [Fintype.{0} n]
  [DecidableEq n]
  (k : Type*)
  [CommRing k]
  (v : SplitFinPlace E)
  (𝔑 : 𝓞 E)

/-- The principal level: the similitudes in `GL_n(Ô E)` that are congruent to `1` modulo `𝔑`. -/
def levelGU : Subgroup (GL n (𝔸f E)) :=
  GU E n ⊓ congruenceGL (Ô E ∙ algebraMap (𝓞 E) (𝔸f E) 𝔑) id

end

/-! ### The local term -/

end New.Variety

end HeckeData

/-!
## Rigidity of frames, neat levels and free action

Rigidity of frames, used to show that the objects counted have no automorphisms at deep level. A
matrix `x` over the finite adeles of the CM field `E` is a frame for the form `β`
(`New.Variety.IsFrameFor`) if `xᴴ β x` is the scalar matrix of a unit of `Ô ℚ`.
`New.Variety.IsSignedFrameFor x ℓ β` adds that `β` is positive definite at the infinite places other
than the base place `v₀`, and `β * ℓ` is so at `v₀`. `New.Variety.ratConj y ℓ` is `ℓ` conjugated by
the image of `y` under `Φ v₀`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.HeckeTower.Model
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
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
  {k W : Type}
  [CommRing k]
  [AddCommGroup W]
  [Module k W]
  {π : Representation k (GL n (𝔸f E)) W}
  {w : SplitFinPlace E}
  (g : GL n (LocField w.1))
  {x : W}

/-- The endomorphism of the unitary group {g : gᴴg = 1} of matrices over R indexed by `n` that
applies the involution of R to each entry. -/
def entryConj {R : Type*} [CommRing R] [StarRing R] :
    U (1 : Matrix n n R) →* U (1 : Matrix n n R) :=
  (invTransposeGL.toMonoidHom.comp (U 1).subtype).codRestrict (U (1 : Matrix n n R)) fun g ↦
    -- transpose the equation that makes `g⁻¹` unitary
    mul_eq_one_comm.1 (by
      show g⁻¹.1.1ᵀ * (g⁻¹.1.1ᵀᴴ * 1) = 1
      simpa [U, -coe_units_inv, conjTranspose, transpose_map] using
        congrArg Matrix.transpose g⁻¹.2)

@[simp]
lemma conjAtSplit_unitary : (conjAtSplit w g).1ᴴ * conjAtSplit w g = 1 := by
  simpa [U] using show conjAtSplit w g ∈ U (1 : Matrix n n (𝔸f E)) from
    (entryConj (ofSplitPlace w.2 g)).property

/-- `conjAtSplit w g` is a unitary similitude (with multiplier `1`). -/
@[simp]
lemma conjAtSplit_mem_GU : conjAtSplit w g ∈ GU E n := ⟨1, rfl, 1, by simp⟩

@[simp]
lemma evalAt_conjAtSplit : (conjAtSplit w g).map (evalAt w.1) = invTransposeGL g := by
  show invTransposeGL ((ofSplitPlace w.2 g).atPlace w.1) = invTransposeGL g
  rw [atPlace_ofSplitPlace]

@[simp]
lemma dualComponent_conjAtSplit : dualComponent w (conjAtSplit w g) = g := by simp [dualComponent]

/-! ### The level, place by place -/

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

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.BallModel
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.IsAppellHumbert end GRHReadable.New.IsAppellHumbert
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.ThetaTori.PeriodMap end GRHReadable.New.ThetaTori.PeriodMap
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Period signatures, analytic families of theta tori and the ball chart of moduli points

Φ v denotes the embedding E → ℂ that the CM type chooses at the infinite place v, and v₀ is the base
infinite place fixed by `New.CMBase`. Theta tori that vary analytically with a parameter b in a
domain of ℂⁿ⁻¹, all uniformised by one fixed space V, form analytic families. Near each b₀, their
theta coordinates become analytic after a common factor c(b) ≠ 0. For a fixed frame, the positive
lines form a ball, and the moduli points with this frame are the points of a single analytic family
over that ball.

## Main definitions and results

* `New.ThetaTori.PeriodMap.isSignedFrameFor`: the sign condition on the matrix of a polarised period
  map.
* `New.Variety.AnalyticFamily`: a family of theta tori, with periods Q_b analytic in b and with
  B(Q_b ·, ·) independent of b.
* `New.Variety.AnalyticFamily.exists_analytic_thetaCoord`: near b₀, after a common factor c(b) ≠ 0,
  the theta coordinates are analytic in (b, z).
* `New.Variety.positiveBall`, `New.Variety.exists_ball_chart`: the positive lines, in coordinates
  ℂ × ℂ^(n−1); the set is star-convex, hence connected.
* `New.Variety.ballPeriod`: an explicit period map (E ⊗ ℝ)ⁿ → `New.Variety.BallFibre`, affine in the
  point.
* `New.Variety.exists_analyticFamily_positiveBall`: the ball carries an analytic family
  `New.Variety.AnalyticFamily` with these periods and the reflections `New.Variety.formReflection`.
* `New.Variety.IsBallFamily`, `New.Variety.exists_isBallFamily`: the points with the frame of a
  given point o are the points `New.Variety.AnalyticFamily.ballPoint` of one analytic family. An
  isomorphism z in GL_n(E) from a translate o·(g, α) to o acts on the parameters near 0 by a linear
  map K, and its local term, a complex polynomial p (`New.Variety.localTerm`), satisfies
  p(t) = p(0)·det(1 − tK) for all t in ℂ.

Notions from other files:
* `New.Variety.IsSignedFrameFor` g ℓ β: the adelic matrix `g` is a frame for the matrix `β` over E,
  the matrix `β.map (Φ w)` is positive definite for every infinite place `w ≠ v₀`, and
  `β.map (Φ v₀) * ℓ` is positive definite.
* `New.Variety.IsPeriodMap` ℓ Q: Q carries iℓ at v₀ and i at the other places to multiplication by
  i.
* `New.Variety.BallBase`: The complex vector space ℂ^(n−1), which contains the parameter domains of
  the families of periods.
* `New.Variety.RealVectors`: The space (E ⊗ ℝ)ⁿ, written as n-tuples of elements of the product of
  copies of ℂ over the infinite places of E.
* `New.Variety.BallFibre`: The complex space (ℂ × ℂ^(n−1)) × ∏_{v ≠ v₀} ℂⁿ, the common target of the
  period maps of a family.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

noncomputable section

/-!
## The signature of the hermitian matrix of a polarised period map

The matrix `β` over `E` of a polarised period map (`New.ThetaTori.PeriodMap`) for the frame `g` and
the complex matrix `ℓ` satisfies the sign condition `New.Variety.IsSignedFrameFor g ℓ`.
-/

section PeriodSignature

open _root_.Pi _root_.ComplexOrder _root_.GRHReadable.New.Variety

/-- The matrix `β` of a polarised period map for `(g, ℓ)` has `g` as a frame (`gᴴ β g` is a
scalar matrix, a unit of `Ẑ`), `Φ v β` is positive definite for every infinite place `v ≠ v₀`,
and `Φ v₀ β * ℓ` is positive definite (hermitian in particular). -/
lemma New.ThetaTori.PeriodMap.isSignedFrameFor {E : Type} [Field E] [CMBase E] {V : Type}
    [FinComplexSpace V] {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ}
    (x : PeriodMap D g ℓ V) :
    IsSignedFrameFor g ℓ x.formMatrix := by
  refine ⟨x.isFrameFor, fun v ↦ ?_⟩
  -- Test the Riemann form on vectors `q a` concentrated at the place `v`. There `x.realEquiv`
  -- carries `I • ite (v = v₀) ℓ 1` to multiplication by `I` and `polarisationForm` has a single
  -- term, which gives `h_riemannForm_I_smul`; symmetry and positivity of the Riemann form then pass
  -- to `H`.
  set H : Matrix D.Index D.Index ℂ := x.formMatrix.map (Φ v) * ite (v = v₀) ℓ 1 with hH
  let q (a : D.Index → ℂ) : V := x.realEquiv (Pi.single v ∘ a)
  -- `Φ v D.ξ` is purely imaginary, so `Φ v D.ξ * I = -(Φ v D.ξ).im`
  have h_riemannForm_I_smul (a b : D.Index → ℂ) :
      -(2 * ((Φ v D.ξ).im * (star a ⬝ᵥ H.mulVec b).re)) =
        x.automorphyForm.riemannForm (Complex.I • q b) (q a) := by
    have h_per :
        x.automorphyForm.riemannForm
            (x.realEquiv (Complex.I • fun i u ↦
              (if u = v₀ then ℓ else 1).mulVec
                (fun j ↦ (Pi.single v ∘ b : RealVectors E D.Index) j u) i))
            (q a) =
          x.automorphyForm.riemannForm (Complex.I • x.realEquiv (Pi.single v ∘ b)) (q a) :=
      congrArg (fun p : V ↦ x.automorphyForm.riemannForm p (q a)) (x.isPeriodMap (Pi.single v ∘ b))
    simpa +contextual [q, hH, x.riemannForm_eq, polarisationForm, Fintype.sum_eq_single v,
      ← zero_def, D.xi_im_pos_and_re_eq_zero, ← smul_def, Matrix.mulVec_smul, -smul_eq_mul,
      smul_eq_mul _ (_ ⬝ᵥ _), -mul_ite] using h_per
  -- symmetry of `Re B` makes `riemannForm (I • y) z` symmetric in `y` and `z`
  have h_symm (y z : V) :
      x.automorphyForm.riemannForm (Complex.I • y) z = x.automorphyForm.riemannForm (Complex.I • z)
        y := by
    simpa [riemannForm_def, x.re_symm] using x.re_symm (Complex.I • _) (Complex.I • _)
  have h_re (a b : D.Index → ℂ) : (star a ⬝ᵥ H.mulVec b).re = (star b ⬝ᵥ H.mulVec a).re := by
    simpa [← h_riemannForm_I_smul, ne_of_gt, D.xi_im_pos_and_re_eq_zero] using h_symm (q b) (q a)
  -- test `h_re` on multiples of two basis vectors
  have h_herm : H.IsHermitian := by
    refine .ext fun i j ↦ ext_inner_right ℝ fun c ↦ ?_
    simpa using h_re (Pi.single j 1) (Pi.single i c)
  refine .of_dotProduct_mulVec_pos h_herm fun u hu ↦
    ⟨?_, (h_herm.im_star_dotProduct_mulVec_self u).symm⟩
  -- positivity of the Riemann form at `q u`, together with `0 < (Φ v D.ξ).im`
  have hq : q u ≠ 0 := by simp_all [q, funext_iff, single_apply]
  have h_form_pos : 0 < x.automorphyForm.riemannForm (q u) (Complex.I • q u) :=
    x.isPosRiemann.riemannForm_pos (q u) hq
  -- By `h_riemannForm_I_smul` and the alternation of the Riemann form, this value is
  -- `2 Im (Φ v D.ξ) re H(u, u)`.
  have h_form_eq :
      x.automorphyForm.riemannForm (q u) (Complex.I • q u) =
        2 * ((Φ v D.ξ).im * (star u ⬝ᵥ H.mulVec u).re) := by
    rw [riemannForm_swap, ← h_riemannForm_I_smul, neg_neg]
  have h_prod : 0 < (Φ v D.ξ).im * (star u ⬝ᵥ H.mulVec u).re := by
    rw [h_form_eq] at h_form_pos
    linarith
  simpa using pos_of_mul_pos_right h_prod (D.xi_im_pos v).le

end PeriodSignature

/-!
## Analytic families of theta tori and analytic theta coordinates

A theta torus (`New.ThetaTori.ThetaTorus`) has a period map Q onto V, a form B and lattices
`New.ThetaTori.PeriodMap.latticeOver` S. Its theta functions for the lattice over S = `D.lagrangian`
are the multiples of one function, chosen for each b with no regularity in b, and
`New.ThetaTori.PeriodMap.thetaCoord` lists its normalised translates by t ∈ T. The factor c(b)
replaces the chosen function by a Poincaré series (`New.IsAppellHumbert.poincareSeries`), which does
depend analytically on b.
-/

namespace New.Variety

open _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.New.ThetaTori.PeriodMap _root_.GRHReadable.New.IsAppellHumbert

variable {E : Type} [Field E] [CMBase E] {D : PEL E}

/-- A family of theta tori with fixed frame g over a parameter domain U = `domain` in ℂ^(n−1). The
periods are analytic, and their differential is injective modulo ℂ-linear maps. The matrix β and the
forms B(Q·, ·) are constant, and Re B is positive definite. -/
structure AnalyticFamily (D : PEL E) where
  /-- The parameter domain, an open subset of ℂⁿ⁻¹. -/
  domain : TopologicalSpace.Opens (BallBase D.Index)
  /-- The domain is non-empty and connected. -/
  isConnected : IsConnected domain.1
  /-- The adelic frame g, the same for all members of the family. -/
  frame : GL D.Index (𝔸f E)
  /-- The reflection J_b attached to the parameter b. -/
  reflection : BallBase D.Index → Matrix D.Index D.Index ℂ
  /-- The theta torus of the point (g, J_b), with period map Q_b onto the fixed space
  V = `New.Variety.BallFibre`. -/
  torus (b : BallBase D.Index) : ThetaTorus D frame (reflection b) (BallFibre E D.Index)
  /-- For each vector w, the period b ↦ Q_b w is analytic at every point of the domain. -/
  analyticAt : ∀ b₀ ∈ domain, ∀ w : RealVectors E D.Index, AnalyticAt ℂ (torus · |>.realEquiv w) b₀
  /-- On the domain, the derivative of Q in the direction v is complex linear for the complex
  structure given by Q_b only if v = 0. -/
  eq_zero_of_linear : ∀ b ∈ domain, ∀ v : BallBase D.Index,
    let d (y : BallFibre E D.Index) := fderiv ℂ (torus · |>.realEquiv ((torus b).realEquiv.symm y))
      b v
    (∀ y : BallFibre E D.Index, d (Complex.I • y) = Complex.I • d y) → v = 0
  /-- The matrix β over E and the complex linear forms B(Q_b w, ·) on V do not depend on b. -/
  form_const (b' b : BallBase D.Index) :
      (torus b).formMatrix = (torus b').formMatrix ∧
      ∀ w : RealVectors E D.Index, (torus b).automorphyForm ((torus b).realEquiv w) =
        (torus b').automorphyForm ((torus b').realEquiv w)
  /-- For every b, the real part of B(u, u) is positive for u ≠ 0. -/
  re_pos (b : BallBase D.Index) : ∀ u ≠ (0 : BallFibre E D.Index),
    0 < ((torus b).automorphyForm u u).re

attribute [local fun_prop] analyticAt_fst analyticAt_snd ContinuousLinearMap.analyticAt

end New.Variety

/-!
## The ball chart of moduli points with a given frame

A point `New.Variety.ModuliPoint` is a triple (x, ℓ, P): an adelic frame x, a line in ℂⁿ, recorded
as the reflection ℓ that fixes it, and vectors P_i in (E ⊗ ℝ)ⁿ. For fixed x the frame determines a
form β, and the lines that occur are those positive for H = Φ_{v₀}(β); they form a ball in ℂ^(n−1).
-/

section BallModel

open _root_.Topology _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.ComplexOrder _root_.Complex _root_.LinearMap _root_.Real _root_.Fintype _root_.GRHReadable.Finset _root_.Finset

namespace New.Variety

section PeriodsOnTheBall

variable (E : Type)
  {n : Type} [Field E] [Ψ : CMBase E] [Fintype.{0} n] [DecidableEq n]
  {D : PEL E} (e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n) (H : Matrix n n ℂ)

/-- For a continuous linear isomorphism e : ℂⁿ ≃ ℂ × ℂ^(n−1) and a complex matrix H, the map,
ℂ-linear in q = (q₁, q') and ℝ-linear in w, with value ((e⁻¹q)ᵀHw₀, q₁y₂ − y₁q', (q₁w_v)_{v≠v₀}),
where w₀ = w_{v₀} and (y₁, y₂) = e(w̄₀). -/
@[simp]
def ballPeriod : ℂ × BallBase n →ₗ[ℂ] RealVectors E n →ₗ[ℝ] BallFibre E n := by
  apply mk₂' ℂ ℝ fun q w ↦
    ((e.symm q ⬝ᵥ H *ᵥ (w · v₀)) • (1, 0) + q.1 • e (star (w · v₀)) - (e (star (w · v₀))).1 • q,
      fun v ↦ q.1 • (w · v))
  -- additive and homogeneous in `q` (over ℂ) and in `w` (over ℝ), coordinate by coordinate
  all_goals
    intros
    ext <;> simp [-smul_eq_mul, ← Pi.smul_def, smul_smul, ← Pi.add_def, mulVec_add,
      ← Complex.coe_smul, mulVec_smul] <;> ring

end PeriodsOnTheBall

variable {E : Type} {n : Type} [Field E] [Ψ : CMBase E] [Fintype.{0} n]
  {D : PEL E} (e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n) {H : Matrix n n ℂ}

/-- The point of an analytic family f at p = (b, z): it has the frame of f, the reflection of the
member b, and the vectors Q_b⁻¹(z_i) + P_i, where Q_b is the period map of the member b. -/
@[simp]
def AnalyticFamily.ballPoint {ν : ℕ} (f : AnalyticFamily D) (P : Fin ν → RealVectors E D.Index)
    (p : BallBase D.Index × (Fin ν → BallFibre E D.Index)) :
    ModuliPoint E D.Index ν :=
  ModuliPoint.mk f.frame (f.reflection p.1) ((f.torus p.1).realEquiv.symm ∘ p.2 + P)
    ⟨(f.torus p.1).formMatrix, (f.torus p.1).isSignedFrameFor⟩ (f.torus p.1).reflection

end New.Variety

end BallModel

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.TorusModel
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Objects modelled on complex tori and their homomorphisms as rational matrices

This file models the objects of a PEL family `X` (`New.ThetaFamily`) over a valuation ring with
fraction field ℂ on complex tori `V` modulo a lattice given by a polarised period map. It then
describes homomorphisms of modelled objects by matrices `z ∈ GL_n(E)`.

## Main definitions and results

* `New.ThetaObject.TorusModel`: `y.groupScheme` is uniformised by `V` modulo that lattice, with
  theta coordinates.
* `New.ThetaTori.PeriodMap.exists_uniformisation_of_isSeparatingFamily`: a dense map given by theta
  functions is a uniformisation.
* `New.ThetaObject.TorusModel.fullStructure`: a model trivialises all torsion, compatibly with the
  Weil pairing. `New.ThetaObject.TorusModel.exists_unit_on_roots_of_unity` supplies the unit of Ẑ
  through which a ring homomorphism `O → ℂ` acts on roots of unity.
* `New.ThetaObject.TorusModel.exists_isTranslationLift_of_dualLattice` (with its parts
  `New.ThetaObject.TorusModel.card_nsmul_mem_of_mem_dualLattice` and
  `New.ThetaObject.TorusModel.exists_isTranslationLift_of_mem_dualLattice`),
  `New.ThetaObject.TorusModel.multiplier_eq_canonicalMultiplier`: translations by the dual lattice
  lift to `y.lineBundle`, and the multiplier of the theta coordinates is the canonical one.
* `New.ThetaObject.TorusModel.exists_matrix_of_hom`: a linear `ψ` of multiplier `μ ≠ 0` comes from a
  `z`.
* `New.ThetaObject.TorusModel.exists_isIsogenyOfMatrix`,
  `New.ThetaObject.TorusModel.exists_isogeny`: a `z` with `z ℓ z⁻¹ = ℓ'` and `g'⁻¹ z g` an integral
  similitude of multiplier `μ` gives an isogeny (`New.ThetaObject.TorusModel.IsIsogenyOfMatrix`);
  objects with models have the same map from `𝓞 E`
  (`New.ThetaObject.TorusModel.baseHom_eq_baseHom`).

Notions from other files:
* `New.ThetaTori.PeriodMap`: the linear part of a model: a real isomorphism Q from (E ⊗ ℝ)ⁿ onto V,
  a form β with frame g, and a form B on V whose Riemann form pulls back to
  `New.Variety.polarisationForm`.
* `New.Variety.frameCoords`: the map y ↦ g⁻¹y from Eⁿ to n-tuples of finite adeles.
* `New.Variety.realVecAction`: the action of a matrix A over E on (E ⊗ ℝ)ⁿ, through Φ_v(A) at the
  infinite place v.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` and `Lib.Shimura.ThetaModuli.UniversalFamily`
for sources.
-/

/-!
## Theta uniformisation, Weil pairing and canonical multiplier

Complex tori as models of the objects of a PEL family `X` (`New.ThetaFamily`). An object `y` over a
valuation ring `O` with fraction field ℂ (`New.ValuativeArc`) is an `O`-point of the base of `X`. It
carries an abelian scheme `y.groupScheme`, a linear system `y.lineBundle` and level points
`y.levelPoints`. A polarised period map (`New.ThetaTori.PeriodMap`) is an isomorphism
`Q : (E ⊗ ℝ)ⁿ ≃ V` with a form `B`. Its lattice consists of the `Q (toRealVectors z)` for `z ∈ Eⁿ`
with `g⁻¹ z` integral.
-/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Complex _root_.LinearMap _root_.Submodule _root_.NumberField _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.Variety _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.AlgebraicGeometry _root_.Polynomial _root_.AlgebraicGeometry.Polynomial _root_.GRHReadable.AddChar _root_.AddChar _root_.IsIntegrallyClosed

variable {E : Type} [Field E] [CMBase E]
  {D : PEL E} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O] (y : ThetaObject X (Spec ⟨O⟩))
  {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {V : Type} [FinComplexSpace V]
  (Y : PeriodMap D g ℓ V)

/-- The object `y` is modelled on the torus of the polarised period map `Y` onto `V`. The model is a
uniformisation of `y.groupScheme` by `V`. It is compatible with the action of `𝓞 E` and the level
points. Its kernel is the period lattice. Along it, `y.lineBundle` has theta coordinates. -/
structure ThetaObject.TorusModel where
  /-- The map `𝓞 E → O → ℂ` is the embedding `Φ v₀`. -/
  baseHom_eq (c : 𝓞 E) : algebraMap O ℂ (y.baseHom c) = Φ v₀ c.val
  /-- The uniformisation of `y.groupScheme` by `V`. -/
  uniformisation : Uniformisation y.groupScheme V
  /-- The multiplier of the theta coordinates. -/
  χ : V → ℂ
  /-- The theta coordinates, indexed by `D.dualTorsion`. -/
  θ : V → D.dualTorsion → ℂ
  /-- Along the uniformisation, `θ` are coordinates of `y.lineBundle` and theta functions of type
  `(B, χ)`. -/
  hasThetaCoords :
      HasThetaCoords uniformisation.lattice (atGeneric uniformisation.expMap) y.lineBundle
        Y.automorphyForm χ θ
  /-- The composite of `Q` and the uniformisation commutes with the action of `𝓞 E`. -/
  equivariant (c : 𝓞 E) (w : RealVectors E D.Index) :
      uniformisation.expMap (Y.realEquiv (cmEmbedding c.val • w)) = c • uniformisation.expMap
        (Y.realEquiv w)
  /-- The level points are the images of the chosen rational vectors. -/
  level_eq (l : D.levelTorsion) : y.levelPoints l = uniformisation.expMap (Y.torsionLift l)
  /-- The kernel of the uniformisation is the period lattice. -/
  lattice_eq : uniformisation.lattice = Y.periodLattice

end New

namespace New.ThetaObject.TorusModel

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Complex _root_.LinearMap _root_.Submodule _root_.NumberField _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.Variety _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.AlgebraicGeometry _root_.Polynomial _root_.AlgebraicGeometry.Polynomial _root_.GRHReadable.AddChar _root_.AddChar _root_.IsIntegrallyClosed

variable {E : Type} [Field E] [CMBase E]
  {D : PEL E} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O] {y : ThetaObject X (Spec ⟨O⟩)}
  {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {V : Type} [FinComplexSpace V]
  {Y : PeriodMap D g ℓ V} (m : y.TorusModel Y)

/-! ### The full structure of a model -/

/-- The map `π` of a model `m` sends (E ⊗ ℝ)ⁿ to the sections of `y.groupScheme` over `O`. It is the
period map `Q` followed by the uniformisation. -/
noncomputable def π (w : RealVectors E D.Index) :
    MonoidalCategoryStruct.tensorUnit (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme :=
  m.uniformisation.expMap (Y.realEquiv w)

/-! ### The dual lattice and the multiplier of a model -/

end New.ThetaObject.TorusModel

/-!
## Homomorphisms of modelled objects and rational matrices

Objects `x`, `x'` over a valuation ring `O` with fraction field `ℂ` are modelled on the tori of
`(g, ℓ)` and `(g', ℓ')`, with `g`, `g'` adelic frames and `ℓ`, `ℓ'` complex matrices.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.Defs
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hom(S,T), the Weil representation and theta kernel of a pair, and data modulo an ideal

For hermitian spaces `S`, `T` (`New.Space`) of ranks `n`, `n'`, the `n' × n` matrices form a space
`Hom(S, T)`. The pair `(g, h)` acts on it by `x ↦ h x g⁻¹`. The Weil representation `New.Space.ω` of
that space restricts to the pair. Theta kernels are also built from a polynomial at the real places
and a function modulo an ideal at the finite places.

## Main definitions and results

* `New.Space.hom`, `New.G.onHom`: the space `Hom(S, T)` and the map `U(S) × U(T) → U(Hom(S, T))`.
* `New.pairWeil S T a b`: the representation of the pair, twisted by `a (det h) * b (det g)⁻¹`
  (`New.pairChar`), for characters `a, b` of `[U(1)]` (`New.AutChar`).
* `New.pairTheta`: the theta kernel, the theta functional `New.Space.θ` of
  `pairWeil S T a b (g, h) f`.
* `New.Modulus`: a non-zero ideal `𝔪` of `𝓞 E` such that no prime `w` divides it together with the
  complex conjugate of `w`; `New.Modulus.ResidueRing` is the finite ring `𝓞 E ⧸ 𝔪`,
  `New.Modulus.places` the set of primes dividing `𝔪` and `New.Modulus.reduction` a reduction map
  from `New.Ô E`.
* `New.modDatum`: the vector in the data space of `New.Space.hom S T` with real part `v`, with `Ψ`
  at the primes dividing `𝔪` (`New.Space.schrodingerOp`) and the vacuum elsewhere.
* `New.modKernel`: its theta kernel `New.pairTheta`, for `v` the Fock vector of a polynomial;
  `New.stdKernel`: this kernel for the standard characters `New.stdChar` of `S` and `T`.

Notions from other files:
* `New.Space`: a hermitian space over a CM field E with `CMType E` (a chosen embedding at each
  infinite place; it contains `NumberField E` and `IsCMField E`), with a point, given by a matrix J
  over E and x in GL_n(𝔸) with xᴴJx equal to diag(s), for a sign vector s, at the infinite places
  and 1 at the finite places; `𝒮 V` is the data space of such a space V, on which the Weil
  representation acts.
* `New.WeilData`: the fixed choices that the Weil representation needs, among them a splitting
  character `υ` of the ideles of E.
* `New.AutChar`: a continuous circle-valued character of U(1)(𝔸), the norm-one adeles of E, that is
  trivial on the elements coming from E.
* `New.Fock.polyVector`: the vector P(ζ(x)) exp(−|x|²/2) of the Fock space, for a polynomial P in
  the Fock coordinates ζ(x) of a real vector x.
* `New.Space.integrated`: the bilinear map (v, f) ↦ v ⊗ f = ∫ v(y) ϱ(y)f dy over real vectors y, for
  v in the Fock space and f in 𝒮(V), with ϱ the Heisenberg representation on 𝒮(V).

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence`, `Lib.Weil.MixedModel.ZeroTerm` and
`Lib.Adelic.Unitary.WeakApproximation` for sources.
-/

noncomputable section

namespace New

/-!
## The Weil representation and theta kernel of a pair of hermitian spaces

* `New.AutChar.spaceChar`: for a character `a` of `[U(1)]` and a rank `k`, the base change of `a`
  divided by the `k`-th power of the fixed splitting character `υ` of `New.WeilData`.
* `New.rankTwist`: the product of `a` with the `⌊n/2⌋`-th power of `υ` on norm-one ideles, for an
  index type of size `n`.
* `New.stdChar`: the standard character of a space, the power of `υ` on `[U(1)]` by the number
  of negative signs.
-/

section PairDefs

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.WeilData

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s') {m m' R : Type*}
  (a b : AutChar E)

/-! ### The space of homomorphisms -/

/-- A vector on pairs (row, column) as a matrix; inverse to `New.matrixToVec`. -/
def vecToMatrix (y : m' × m → R) : Matrix m' m R := of fun i j ↦ y (i, j)

/-! ### Characters, the action of the pair and the theta kernel -/

end PairDefs

/-!
## Moduli prime to their conjugates and data modulo an ideal

* `New.Modulus.liftFn`: a function of vectors modulo `𝔪` read on finite adelic vectors.
-/

end New

/-!
## Lifts of functions modulo an ideal and the primitive character

For a modulus `𝔪`, a function `Ψ` on `n → 𝔪.ResidueRing` has a lift `𝔪.liftFn Ψ` to finite adelic
vectors.

* `New.Modulus.isSchwartzBruhat_liftFn`: the lift is Schwartz–Bruhat above `𝔪.places`
  (`New.IsSchwartzBruhat`).
-/

/-!
## Kronecker products of rational matrices in the coordinates of Hom(V,T)

`New.Space.hom_point_inv_mul_kronecker` reads a Kronecker product A ⊗ Bᵀ of rational matrices in the
adelic coordinates of Hom(V,T): it is (x_T⁻¹A) ⊗ (Bx_V)ᵀ, x_V and x_T being the points of V and T.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.MixedModel.RealTheta
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.hermitianForm_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Heisenberg.Rep end GRHReadable.New.Heisenberg.Rep
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Real data, the entire theta function, and the real vacuum in the mixed model

A datum f in `New.𝒮` V is a function on adelic vectors, f(x) = θ(ϱ(x)f), where θ is the theta
functional and ϱ the Heisenberg operators. For v in Fock space we write v ⊗ f = ∫ v(y) ϱ(y) f dy
over real vectors y, and compute its inner products and theta value. If all signs are +1 and f is
fixed by the real vacuum projection, then the theta function Θ_f(y) = f(y) exp(|y|²/2) is entire.
The last part computes the real vacuum and the map `T 0` in a mixed Schrödinger model `T`.

## Main definitions and results

* `New.Space.eq_zero_of_apply_realVec_eq_zero`: f is determined by its values on real vectors, by
  strong approximation and quasi-periodicity under rational vectors.
* `New.Space.entireTheta`: the function Θ_f(y) = f(y) exp(|y|²/2).
* `New.Space.entireTheta_eq_integral`, `New.Space.differentiable_entireTheta`: if all signs are +1
  and inserting the Gaussian as real vector (`New.Space.projReal`) fixes f, then Θ_f is an integral
  against the kernel exp(∑ y_p conj w_p), hence entire.
* `New.Space.theta_integrated_polyVector_eq_integral_entireTheta`: if all signs are +1, the theta
  value of v_P ⊗ f for a polynomial vector v_P is ∫ P(conj y) Θ_f(y) exp(−|y|²) dy.
* `New.Space.Splitting.IsAdapted.omega_projReal_of_isMixedLaw`: in a mixed Schrödinger model `T`,
  the value `T x (ω(g) P f)` is a Gaussian in the real point `x`, for `P` the real vacuum projection
  and `g` adapted to the splitting.
* `New.Space.Splitting.IsAdapted.exists_apply_zero_omega_integrated_eq`: `T 0 ∘ ω(g)` acts on the
  real part by a bounded map of Fock spaces. Here `V.integrated v f`, written v ⊗ f, gives `f` the
  real part `v`, and `V.projReal` is the case of the real vacuum.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.realVec`: the additive map from ℂ^{places × n} to 𝔸^n that multiplies the coordinates at τ by
  (2π Im τȷ)^(−1/2) and puts zero at the finite places.
* `New.Fock.realVac`: the function on ℂ^ι sending x to exp(−|x|²/2).
* `New.Space.Splitting.IsMixedLaw`: the law of a mixed Schrödinger model `T x : 𝒮 V → 𝒮 V₀`,
  `x ∈ 𝔸ᵖ`: for `y = l a + ι w + k b`, `T x (ϱ y f)` is `β (2 x + a) b` times `ϱ w (T (x + a) f)`.

## Relation to the literature

Known; see `Lib.Weil.Fock.OscillatorPair` and `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

namespace New.Space

/-! ## Inner products and theta values of real data -/

section RealData

open _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Heisenberg _root_.Rep _root_.GRHReadable.New.Heisenberg.Rep

variable {E n : Type*}
  {s : n → ℤˣ} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  (V : Space E n s) (v w : IsVacuum.Model (realHeisenberg (realSigns E s))) (f f' : 𝒮 V)

/-- For v, w in the Fock space and f, f′ in 𝒮(V), ⟨v ⊗ f, w ⊗ f′⟩ = ⟨v, w⟩ · ⟨Pf, Pf′⟩, where
v ⊗ f = ∫ v(y) ϱ(y) f dy over real vectors y and P is the real vacuum projection. -/
lemma dataInner_integrated :
    V.dataInner (V.integrated v f) (V.integrated w f') =
      fockInner v w * V.dataInner (V.projReal f) (V.projReal f') := by
  -- With the restriction `r` to the finite coordinates, `u ⊗ f` is the product of `u` and `r f`,
  -- and the inner product of two products is the product of the inner products.
  obtain ⟨r, -, hr_integrated⟩ := (adelicSum E s).exists_restriction
  have h_tmul (u : fockSpace (realSigns E s)) (g : 𝒮 V) :
      V.integrated u g = (adelicSum E s).tmul u (r g) :=
    hr_integrated u g
  have h_product (u u' : fockSpace (realSigns E s)) :
      V.dataInner (V.integrated u f) (V.integrated u' f') =
        fockInner u u' * IsVacuum.modelInner (r f) (r f') := by
    rw [h_tmul, h_tmul]
    exact (adelicSum E s).modelInner_tmul u u' (r f) (r f')
  -- `Pf = vac ⊗ f`, and the vacuum is a unit vector.
  have h_vac : fockInner (Fock.vacVector : fockSpace (realSigns E s)) Fock.vacVector = 1 := by
    simp [realVac]
  have h_proj : V.dataInner (V.projReal f) (V.projReal f') = IsVacuum.modelInner (r f) (r f') :=
    (h_product Fock.vacVector Fock.vacVector).trans (by rw [h_vac, one_mul])
  rw [h_product, h_proj]

end RealData

/-!
## The theta function on real vectors

A datum f in `New.𝒮` V is applied to an adelic vector x as f(x) = θ(ϱ(x)f), θ the theta functional
of V. Here this function is restricted to real vectors, `New.realVec` y, with y in complex Fock
coordinates and finite part zero.
-/

end New.Space

/-!
## The real vacuum in a mixed Schrödinger model

A splitting `D` (`New.Space.Splitting`) writes `V` as `l Eᵖ ⊕ ι V₀ ⊕ k Eᵖ` with `l`, `k` isotropic
and dual. Only the infinite places are treated. The last three results concern an element `g` of
`G E s` adapted to some `t` in `GL_p(𝔸)` (`New.Space.Splitting.IsAdapted`): the matrix
`g⁻¹ (l (t⁻¹)ᴴ, k t, ι)` has orthonormal columns at the infinite places and integral finite entries.
-/

namespace New.Space.Splitting

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Exchange _root_.Prod _root_.Complex _root_.Fintype _root_.ComplexOrder _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Heisenberg _root_.Rep _root_.GRHReadable.New.Heisenberg.Rep _root_.GRHReadable.New.Heisenberg.IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E] {n n₀ p : Type _} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p}
  (L : 𝒮 V →L[ℂ] 𝒮 V₀) (A : Matrix n p (𝔸 E)) {T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀}

/-- Let `T` obey the law of a mixed model (`IsMixedLaw`) for the splitting `D`, and let `g` be
adapted to `t` (`IsAdapted`). Then there is a bounded map `L` between the Fock spaces of `V` and
`V₀` with `T 0 (ω(g)(v ⊗ f)) = L v ⊗ T 0 (ω(g) P f)`, where `P` is the projection on the real
vacuum and `⊗` stands for `New.Space.integrated`. -/
lemma IsAdapted.exists_apply_zero_omega_integrated_eq (hT : D.IsMixedLaw T) {g : G E s}
    {t : GL p (𝔸 E)} (hg : D.IsAdapted g t) :
    ∃ L : Model (realHeisenberg (realSigns E s)) →L[ℂ] Model (realHeisenberg (realSigns E s₀)),
      ∀ (v : Model (realHeisenberg (realSigns E s))) (f : 𝒮 V),
      T 0 (V.ω g (V.integrated v f)) = V₀.integrated (L v) (T 0 (V.ω g (V.projReal f))) := by
  -- L is determined by the images K y of the translated vacua ρ(y) vac. Let g `realVec y` have the
  -- parts c, w, b along l, V₀, k. The law gives the character `χ y` and ϱ(w), and
  -- `omega_projReal_of_isMixedLaw` gives a Gaussian in `a y`, the real vector t* c.
  let a (y : InfinitePlace E × n → ℂ) : InfinitePlace E × p → ℂ :=
    realMatrix (t.valᴴ * D.lCoord * g.adeleMatrix) *ᵥ y
  let χ (y : InfinitePlace E × n → ℂ) : ℂ :=
    (adelicHeisenberg E 1).β ((D.lCoord * g.adeleMatrix) *ᵥ realVec y)
      ((D.kCoord * g.adeleMatrix) *ᵥ realVec y)
  let K (y : InfinitePlace E × n → ℂ) : fockSpace (realSigns E s₀) :=
    (χ y * exp (-(star (a y) ⬝ᵥ a y))) •
      realHeisenbergOp (realMatrix (D.iCoord * g.adeleMatrix) *ᵥ y) Fock.vacVector
  have h_vec (M : Matrix p n (𝔸 E)) :
      Continuous fun y : InfinitePlace E × n → ℂ ↦ M *ᵥ realVec y := by fun_prop
  have hχ_cont : Continuous χ := (adelicHeisenberg E 1).cont.comp₂ (h_vec _) (h_vec _)
  have hK_cont : Continuous K := by fun_prop
  have hK_bdd (y : InfinitePlace E × n → ℂ) :
      ‖K y‖ ≤ ‖(Fock.vacVector : fockSpace (realSigns E s₀))‖ := by
    -- `χ y` has modulus one, the Heisenberg operator is isometric and the Gaussian is at most 1.
    have h_gauss_le : Real.exp (-(star (a y) ⬝ᵥ a y).re) ≤ 1 := by
      grw [← norm_sq_le_re_star_dotProduct_self, ← sq_nonneg]
      simp
    simpa [K, χ, norm_smul, norm_exp, norm_eq_one, Rep.norm_map] using
      mul_le_of_le_one_left (norm_nonneg _) h_gauss_le
  -- `exists_lift` gives a bounded `L` with `M ∘ L = N` once `M (K y) = N (ρ(y) vacuum)` for all
  -- `y`.
  obtain ⟨L, hL⟩ := exists_lift (H := realHeisenberg (realSigns E s)) (Y := 𝒮 V₀) hK_cont hK_bdd
  refine ⟨L, fun v f ↦ ?_⟩
  set u : 𝒮 V := V.ω g (V.projReal f)
  have h_translate (y : InfinitePlace E × n → ℂ) :
      V₀.integrated (K y) (T 0 u) =
        T 0 (V.ω g (V.integrated (realHeisenbergOp y Fock.vacVector) f)) := by
    let c : p → 𝔸 E := (D.lCoord * g.adeleMatrix) *ᵥ realVec y
    let w : n₀ → 𝔸 E := (D.iCoord * g.adeleMatrix) *ᵥ realVec y
    have h_gauss : T c u = exp (-(star (a y) ⬝ᵥ a y)) • V₀.projReal (T 0 u) := by
      rw [← hg.omega_projReal_of_isMixedLaw hT (a y) f]
      simp [u, a, c, realVec_realMatrix_mulVec, ← Matrix.mul_assoc, ← conjTranspose_mul]
    calc V₀.integrated (K y) (T 0 u)
        = χ y • V₀.ϱ w (exp (-(star (a y) ⬝ᵥ a y)) • V₀.projReal (T 0 u)) := by
          simp [K, w, realVec_realMatrix_mulVec, integrated_realHeisenbergOp, smul_smul]
      _ = T 0 (V.ϱ (g.adeleMatrix *ᵥ realVec y) u) := by simp [hT, ← h_gauss, χ, c, w]
      _ = T 0 (V.ω g (V.integrated (realHeisenbergOp y Fock.vacVector) f)) := by
          rw [integrated_realHeisenbergOp, omega_rho]
  exact (hL (V₀.integrated.flip (T 0 u)) (T 0 ∘L V.ω g ∘L V.integrated.flip f) h_translate v).symm

end New.Space.Splitting
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.BesselLevelStructure
attribute [-instance] _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Circle end GRHReadable.Circle
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bessel data: level subgroup, Eichler maps and strong approximation for the unipotent group

The file works with filling data `S : New.Filling E 𝔰` and the unitary group `S.G` of the form
`T.splitGram`, where `T` is the middle Gram matrix, at rational points, finite adeles and
archimedean points. The middle space is X₀ ⊕ E z, with X₀ spanned by the basis vectors indexed by
`κ`. Write 𝖴 for the Bessel unipotent group `New.Shape.Form.besselU`. Write H for
`New.Shape.Form.besselH`, the unitary group U(X₀), acting only on the basis vectors indexed by `κ`.
Write `New.Shape.Form.besselS` for the group they generate. Write σ = `New.simpleRootSum` for the
sum of the entries just above the diagonal on the frame. The level is `S.M = p₀ p₁` with
`pᵢ = S.levelPrime i`, and `S.chosenPlaces i` are the chosen places of norm `pᵢ`. K(M) is
`S.principalLevel`. For a class c, h_c = `S.classRep c` is its representative in H. For classes c,
d, `S.translateByClassReps c d γ` is h_c⁻¹ γ h_d, and `S.termsOver c s d` is the set of rational γ
with `S.translateByClassReps c d γ` integral of reduction s.

## Main definitions and results

* `New.Filling.besselFn_adelicToInf_mul_eq_prod_wave_smul`, `New.Filling.besselFn_ratToInf_mul`: how
  the Bessel function `New.Filling.besselFn` transforms under left translation by `𝖴`.
* `New.exists_mem_besselU_eq_eichlerMap`: for a hermitian invertible form, if x is a combination of
  the frame vectors of index below a and v is orthogonal to these vectors, then the Eichler map
  along x and v, with ς = τ h(v, v), lies in the unipotent group `New.Shape.Form.besselU`; the lemma
  also computes its `New.simpleRootSum`.
* `New.besselU_dense`, `New.Filling.exists_besselU_approx`: strong approximation for 𝖴.
* `New.Filling.mem_reducedImage_besselU_iff_exists_termsOver`,
  `New.Filling.prod_wave_eq_star_unipotentChar`: the rational points of 𝖴 that are integral for a
  class map onto the reduction of the integral points of 𝖴(𝔸_f), and on them the character at
  infinity is the conjugate of the finite character at an integral point with the same reduction.
* `New.Filling.exists_besselS_mem_termsOver`: each reduction `s` of an integral element of
  `New.Shape.Form.besselS` is reached from each class c by a rational element of
  `New.Shape.Form.besselS`.

Notions from other files:
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.Filling.selfDualChar`: The additive character x ↦ ψ_f(−x/ϖ) of the finite adeles.
* `New.Filling.IsAdmissible`: The standing hypotheses on the data: among them, `sourceLevel` is the
  preimage of K(M), `reduction` is onto, and some size inequalities hold.
* `S.GFin`: The finite adelic points of the unitary group in the lattice basis.
* `New.Filling.unipotentChar`: The value of the additive character `S.selfDualChar` at M⁻¹ σ(u),
  where σ(u) = `New.simpleRootSum u` sums the entries of u at the simple roots.

## Relation to the literature

See `Lib.DiscreteSeries.Bruhat.FloorGroups` for sources.
-/

noncomputable section

/-!
## Bessel groups at rational, finite adelic and archimedean points

* `New.Filling.termsOver.mul`, `New.Filling.termsOver.inv`: the sets `New.Filling.termsOver` compose
  like a groupoid.
* `New.Filling.prod_wave_simpleRootSum_adelicToInf`, `New.Filling.prod_wave_simpleRootSum_ratToInf`:
  the character of `𝖴` at infinity in terms of the finite character.
-/

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.GRHReadable.Circle _root_.Circle _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.Prod _root_.GRHReadable.New.Floors.FloorGroups

variable {E : Type} [Field E] [CMType E]
  {𝔰 : Shape} {S : Filling E 𝔰} {R R' : Type} [CommRing R] [CommRing R']

attribute [local aesop simp] selfDualChar ideleM splitGram middleGram latticeMiddleGram
  besselLatticeBasis BesselIndex.level

/-! ### Change of ring and of basis in the Bessel groups -/

/-- If `γ` agrees with the identity matrix at the entries `(i, j)` with `r i j`, then so does its
image under a ring homomorphism `f`; `agreeWithOneOn` is the group of such invertible matrices. -/
lemma _root_.GRHReadable.Membership.mem.map_mem_agreeWithOneOn (f : R →+* R')
    {r : 𝔰.BesselIndex → 𝔰.BesselIndex → Prop}
    {hr : ∀ i k j : 𝔰.BesselIndex, r i j → r i k ∨ r k j} {H : Subgroup (GL 𝔰.BesselIndex R)}
    {γ : H} (hγ : γ ∈ (agreeWithOneOn r R hr).subgroupOf H) :
    GeneralLinearGroup.map f γ.val ∈ agreeWithOneOn r R' hr := by
  aesop (add simp [Subgroup.mem_subgroupOf, Matrix.one_apply])

/-- A finite adelic point lies in the unipotent group `besselU` in rational coordinates iff it does
in the lattice basis; `S.toLatticeBasis` is the change to the lattice basis. -/
lemma toLatticeBasis_mem_besselU {x : S.G (𝔸f E)} : S.toLatticeBasis x ∈ besselU ↔ x ∈ besselU := by
  -- `S.toLatticeBasis` is conjugation by `S.latticeBasis`; both `S.latticeBasis` and its inverse
  -- are block triangular.
  obtain ⟨h_tri, h_inv_tri⟩ : S.latticeBasis.val.BlockTriangular BesselIndex.level ∧
      (S.latticeBasis⁻¹).val.BlockTriangular BesselIndex.level := by
    aesop (add simp [BlockTriangular, Matrix.one_apply])
  refine ⟨fun hx ↦ ?_, fun hx ↦ conj_mem_unitriangular h_tri hx.out⟩
  have h_eq : S.latticeBasis⁻¹⁻¹ * (S.toLatticeBasis x).val * S.latticeBasis⁻¹ = x.val := by
    simp [toLatticeBasis, mul_assoc]
  rw [Shape.Form.besselU, Subgroup.mem_subgroupOf, ← h_eq]
  exact conj_mem_unitriangular h_inv_tri hx.out

/-- A rational point lies in the unipotent group `besselU` iff its finite adelic image in the
lattice basis does. -/
@[simp]
lemma ratToFin_mem_besselU_iff {γ : S.G E} : S.ratToFin γ ∈ besselU ↔ γ ∈ besselU := by
  have h_entry (i j : 𝔰.BesselIndex) :
      (S.toLatticeBasis.symm (S.ratToFin γ)).val i j = algebraMap E (𝔸f E) (γ.val i j) := by
    simp [ratToFin, adelicToFin, ratToAdelic, U.map]
  rw [← S.toLatticeBasis.apply_symm_apply (S.ratToFin γ), toLatticeBasis_mem_besselU]
  -- The conditions on the entries are reflected by the injective map `E → 𝔸f E`.
  have h_one (i j : 𝔰.BesselIndex) : (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) i j =
      algebraMap E (𝔸f E) ((1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) i j) := by
    simp [Matrix.one_apply, apply_ite]
  simp only [mem_besselU, h_entry, h_one, (algebraMap E (𝔸f E)).injective.eq_iff]

/-- The inclusion `S.inclHFin` of the finite adelic points of the unitary group of `X₀` lands in
`besselH`, the isometries that fix the basis vectors outside `κ`. -/
lemma inclHFin_mem_besselH (k : U 1) : S.inclHFin k ∈ besselH := by
  simp [besselLatticeBasis, floorGroup, inclHFin, toLatticeBasis, Subgroup.mem_subgroupOf,
    val_toBesselH_apply_coe, fromBlocks_multiply, fromCols_mul_fromBlocks, Matrix.one_apply]

/-- The chosen representative `h_c = S.classRep c` of a class lies in `besselS`, as it lies in
`besselH`. -/
lemma classRep_mem_besselS (c : S.Classes) : S.classRep c ∈ besselS :=
  mem_partialUnitriangularGroup_of_mem_floorGroup (inclHFin_mem_besselH c.out)

/-- If a rational `γ` lies in `besselU`, then so does `h_c⁻¹ γ h_c = S.translateByClassReps c c
γ`. -/
lemma _root_.GRHReadable.Membership.mem.translateByClassReps_mem_besselU {γ : S.G E} (c : S.Classes)
    (hγ : γ ∈ besselU) : S.translateByClassReps c c γ ∈ besselU :=
  -- `besselS` normalises `besselU`.
  (besselS_le_normalizer_besselU (inv_mem (classRep_mem_besselS c)) _).1
    (ratToFin_mem_besselU_iff.2 hγ)

/-! ### The unipotent transformation law -/

/-- Let `u` be an adelic point of the unitary group of the filling data `S`, and let
`σ = simpleRootSum` be the sum of the entries just above the diagonal on the frame e₁, …, e_ϱ, z.
The value of `σ` at `S.adelicToFin u`, the finite part of `u` written in the lattice basis, is the
finite part (the second component) of the adele `σ(u)`. -/
@[local simp]
lemma simpleRootSum_adelicToFin (u : S.G (𝔸 E)) :
    simpleRootSum (S.adelicToFin u) = (simpleRootSum u).2 := by
  -- Conjugation by the lattice basis does not change the entries just above the diagonal.
  have h_entry (a : Fin 𝔰.ϱ) :
      (S.adelicToFin u).val (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) =
        (u.val (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ)).2 := by
    cases a.succ using Fin.lastCases <;>
      simp [adelicToFin, besselLatticeBasis, mul_apply, U.map, toLatticeBasis, Matrix.one_apply]
  simp only [simpleRootSum, snd_sum, h_entry]

/-- The sum of the entries just above the diagonal on the frame commutes with the embedding of
`E` in the adeles. -/
@[simp]
lemma simpleRootSum_ratToAdelic (u : S.G E) :
    simpleRootSum (S.ratToAdelic u) = ↑(simpleRootSum u) :=
  (map_sum (toAdele (E := E)) _ _).symm

@[simp]
lemma norm_selfDualChar {x : 𝔸f E} : ‖S.selfDualChar x‖ = 1 := norm_coe _

/-- If a rational `γ` agrees with the identity matrix at the entries `(i, j)` with `r i j`, then so
does each component of its archimedean image `S.ratToInf γ`. -/
lemma _root_.GRHReadable.Membership.mem.ratToInf_mem_agreeWithOneOn {γ : S.G E}
    {r : 𝔰.BesselIndex → 𝔰.BesselIndex → Prop}
    {hr : ∀ i k j : 𝔰.BesselIndex, r i j → r i k ∨ r k j}
    (hγ : γ ∈ (agreeWithOneOn r E hr).subgroupOf (S.G E)) (v : InfinitePlace E) :
    S.ratToInf γ v ∈ (agreeWithOneOn r ℂ hr).subgroupOf 𝔰.G₁ := by
  aesop (add simp [Subgroup.mem_subgroupOf, Matrix.one_apply])

end New.Filling

/-!
## Unimodularity of the lattice form and Eichler maps in 𝖴

Matrix computations for the form `T.splitGram` of `ϱ` hyperbolic planes and a middle space with Gram
matrix `T`, over a commutative ring with involution.

The basis is `e₁, …, e_ϱ`, a basis of the middle space ending in `z`, and `e*₁, …, e*_ϱ`. The frame
is `f = (e₁, …, e_ϱ, z)`, and `h(x, y)` is `xᴴ J y`.
-/

/-!
## The idele M, the self-dual character and the level subgroup K(M)

The global data `S` are translated into the terms of the abstract local theory over the pair
`Ô E ⊆ 𝔸f E` of integral and all finite adeles.
-/

/-!
## Strong approximation for 𝖴, rational terms of given reduction, and freeness

* `New.Filling.unipotentChar_eq_of_mem_principalLevel`,
  `New.Filling.exists_rat_approx_unipotentChar_eq`: approximation keeps the character
  `S.unipotentChar`.
-/

end
end GRHReadable
end


