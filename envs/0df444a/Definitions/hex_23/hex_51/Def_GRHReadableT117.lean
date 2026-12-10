-- Prove2me | Definitions.hex_23.hex_51.Def_GRHReadableT117
-- name    : GRHReadableT117
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:37:04.666943+00:00
-- url     : https://prove2.me/theorems/23512880-8d29-5d3e-945d-e7a07b7f7bf6
-- title:
--   Definitions bundle GRHReadableT117 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 57 declarations of that development: 4 definitions, 3 inductive types or structures and 50 theorems. The definitions and types are `GRHReadable.New.IsBaseChangeMaps`, `GRHReadable.New.IsMatchingRoots`, `GRHReadable.New.IsSampleTotal`, `GRHReadable.New.IsStepUnramifiedAt`, `GRHReadable.New.IsStepUnramifiedPlace`, `GRHReadable.New.intertwiner`, `GRHReadable.New.offPartComap`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.HeckeEigenforms`, `Lib.ClassField.Grunwald`, `Lib.GaloisRep.BaseChange.CongruenceLevelMatching`, `Lib.GaloisRep.BaseChange.TwistedTraceIdentity`, `Lib.GaloisRep.Main.QuadraticStep`, `Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations`, `Lib.PadicHodge.Characters`, `Lib.PadicHodge.Limit.CrystallineLimit`, `Lib.PadicHodge.Limit.TraceLimit`.
--
--   **Imports.** It imports the bundles `GRHReadableT091`, `GRHReadableT093`, `GRHReadableT098` and `GRHReadableT099` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT139` and `GRHReadableT140`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_d2.hex_a0.Def_GRHReadableT091
import Definitions.hex_83.hex_ea.Def_GRHReadableT093
import Definitions.hex_3e.hex_5d.Def_GRHReadableT098
import Definitions.hex_a9.hex_d0.Def_GRHReadableT099

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.HeckeEigenforms
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraic modular forms: delta forms, unitary translation and spanning by Hecke eigenforms

This file concerns algebraic modular forms. These are functions on a group that transform on the
left by a representation of a group `Γ` embedded in it, and on the right by a character of a level.
`New.levelSpace π K χ` is the space of vectors on which `K` acts through `χ`.

## Main definitions and results

* `New.deltaForm`: the form supported on one double coset, made from a vector. Its values are sums
  over the finite sets `New.transporter` (`New.deltaForm_apply`); `New.classSum_deltaForm` gives the
  class sum of its values under an invariant family of additive maps `W →+ ℂ`.
* `New.freeLevelEquiv`, `New.finrank_levelSpace_smoothFormRep`: at a sufficiently small level, also
  called free (all `New.classAut` trivial), forms are arbitrary families of values, so the dimension
  is the class number times `finrank ℂ W`.
* `New.Space.exists_isUnitary_formTranslation`: right translation `New.Space.formTranslation` on the
  forms `New.Space.forms` of weight `κ` has an invariant positive definite scalar product.
* `New.Space.finite_formTranslation_levelSpace`: the eigenforms of an open level for
  `New.Space.formTranslation` form a finite-dimensional space.
* `New.hasHeckePolyAt_iff`: a form has a Hecke polynomial at a split place exactly when it is
  spherical there and an eigenvector of the Hecke operators there, the polynomial being formed from
  the eigenvalues.
* `New.le_span_isSphericalOff`: a finite-dimensional Hecke-stable space of forms fixed by the
  integral points trivial at `S` is spanned by simultaneous eigenforms.

Notions from other files:
* `New.Space E n ε`: a hermitian space with a point, given by a matrix J over a field E with a CM
  structure (`CMType E`) and x in GL_n(𝔸) with xᴴJx equal to diag(ε) at the infinite places and 1 at
  the finite places; the signs `ε = 1` give the definite spaces.
* `New.Space.forms`: Algebraic modular forms of weight κ on a definite space V: functions f on G_f
  with open right stabiliser and f(γg) = ρ_κ(γ)f(g) for rational γ, ρ_κ = `New.Space.weightRep` for
  a weight κ : `New.Weight E`; values lie in `WeylIndex n κ.1 → ℂ`.
* `New.HasFiniteType Γ K`: `K` is compact and open, `Γ \ G / K` is finite and every group
  `New.classAut Γ K g`, which is `Γ ∩ g K g⁻¹`, is finite.
* `New.classSum Γ K f`: the sum over the classes `c`, with representative `g_c`, of
  `f g_c / #(Γ ∩ g_c K g_c⁻¹)`.

## Relation to the literature

Known result: Finite dimension of spaces of algebraic modular forms and the Hecke eigenforms
spanning them. Related files: `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` and, for congruence
subgroups and level structures, `Lib.Adelic.Unitary.CongruenceLevels`.
-/

/-!
## Algebraic forms of a level: delta forms, values on classes, dimension

Algebraic forms on a group `G` are defined for a homomorphism `e : Γ →* G` (assumed injective from
the delta forms on), a representation `ρ` of `Γ` on a complex vector space `W`, a level `K ≤ G` and
a character `χ` of `K`. They are the vectors of `New.levelSpace` for the representation
`New.smoothFormRep` of `G` by right translation. Each form is a smooth function `φ : G → W`. For an
element `φ` of the subtype `levelSpace (smoothFormRep e ρ) K χ`, `φ.val.val` is the function.
-/

/-! ## Unitarity of right translation and finiteness at open level -/

/-!
## Hecke polynomials and spanning by eigenforms for forms spherical off a finite set

The forms here live on a definite unitary space and have maximal level off a finite set `S`.

`New.Gf` is the finite adelic unitary group, `New.stdLevel` its integral points,
`New.maxCompactAt n w` those supported at `w, w̄`, `New.Gf.trivialOn n S` the elements trivial at
`S`.

* `New.exists_inf_trivialOn_le`: an open subgroup contains the integral points trivial at some
  finite set `S`, which avoids each `w, w̄` for which the subgroup contains `maxCompactAt n w`.
-/

namespace New

open _root_.Submodule _root_.GRHReadable.New.Gf

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- For an open subgroup `H` of the finite adelic unitary group there is a finite set `S` of
places such that (a) neither `w` nor its conjugate is in `S` when `H` contains `maxCompactAt n w`,
the integral points supported at `w, w̄`, and (b) `H` contains all integral points (`stdLevel E n`)
that are trivial at `S`. -/
lemma exists_inf_trivialOn_le {H : Subgroup (Gf E n)} (hH : H.IsOpen) :
    ∃ S : Finset (FinPlace E), (∀ w : FinPlace E, maxCompactAt n w ≤ H → w ∉ S ∧ star w ∉ S) ∧
      stdLevel E n ⊓ trivialOn n S ≤ H := by
  classical
  -- The compact set `stdLevel \ H` is covered by the open sets `{g | g.atPlace w ≠ 1}`; a finite
  -- subcover is a finite `S` with `stdLevel ⊓ trivialOn S ≤ H`. Take a minimal such `S`.
  have hex : ∃ S : Finset (FinPlace E), stdLevel E n ⊓ trivialOn n S ≤ H := by
    have h_cover : (stdLevel E n : Set (Gf E n)) \ H ⊆ ⋃ w : FinPlace E, {g | g.atPlace w ≠ 1} := by
      intro g hg
      have hg_ne : g ≠ 1 := (H.one_mem.ne_of_notMem hg.right).symm
      simpa using mt Gf.ext hg_ne
    obtain ⟨S, hS⟩ := (isCompact_stdLevel.diff hH).elim_finite_subcover _
      (fun w ↦ isOpen_ne_fun (continuous_atPlace w) continuous_const) h_cover
    refine ⟨S, fun g ⟨hg, hoff⟩ ↦ by_contra fun hgH ↦ ?_⟩
    simpa +contextual [mem_trivialOn.1 hoff] using hS ⟨hg, hgH⟩
  obtain ⟨S, hS, hmin⟩ := exists_minimal_of_wellFoundedLT _ hex
  refine ⟨S, fun w hw ↦ ?_, hS⟩
  -- If `maxCompactAt n w ≤ H`, the places `w, w̄` can be dropped from `S`: write `g = a * b` with
  -- `a` supported at `w, w̄` and `b` trivial there; `a ∈ maxCompactAt n w`, and `b` is trivial on
  -- all of `S`.
  have hdrop : stdLevel E n ⊓ trivialOn n (S \ {w, star w} : Finset _) ≤ H := by
    rintro g ⟨hg, hoff⟩
    obtain ⟨a, ha, b, hb, rfl, hab⟩ := exists_supportedOn_mul_trivialOn {w} g
    obtain ⟨ha_int, hb_int⟩ : a ∈ stdLevel E n ∧ b ∈ stdLevel E n := hab hg
    refine mul_mem (hw ⟨ha_int, ha⟩) (hS ⟨hb_int, mem_trivialOn.2 fun u hu ↦ ?_⟩)
    have hoff_u : u ∈ (↑(S \ {w, star w}) : Set (FinPlace E)) → (a * b).atPlace u = 1 :=
      mem_trivialOn.1 hoff u
    grind [mem_trivialOn, mem_supportedOn, atPlace_star_eq_one_iff, star_star]
  have hsub : S ⊆ S \ {w, star w} := hmin hdrop Finset.sdiff_subset
  grind

/-- An open subgroup `K` of the finite adelic group contains `maxCompactAt n v`, the integral
elements supported at `v` and its conjugate, for almost all places `v`. -/
lemma eventually_maxCompactAt_le {K : Subgroup (Gf E n)} (hK : K.IsOpen) :
    ∀ᶠ v : FinPlace E in Filter.cofinite, maxCompactAt n v ≤ K := by
  obtain ⟨S, -, hS⟩ := exists_inf_trivialOn_le hK
  filter_upwards [S.finite_toSet.conjClosure.eventually_cofinite_notMem] with v hv
  -- Elements supported at `v` and its conjugate are trivial at every place of `S`.
  have h_trivial : supportedOn n {v} ≤ trivialOn n (S : Set (FinPlace E)) := by
    rw [← supportedOn_compl]
    exact supportedOn_mono (Set.singleton_subset_iff.2 hv)
  exact le_trans (inf_le_inf_left (stdLevel E n) h_trivial) hS

variable {V : Space E n 1} {κ : Weight E} {S : Finset (FinPlace E)} {f : V.forms κ} {w : FinPlace E}

/-- A form f has Hecke polynomial P at a split place w (`New.HasHeckePolyAt`) if and only if f is in
`sphericalAt` at w (is fixed by the integral points K_w supported at w, w̄) and there are scalars
t_j with T_{w,j} f = t_j f for the Hecke operators T_{w,j} = `heckeSplit (V.formTranslation κ) hw j`
at w acting on forms (they commute with the inclusion of forms in functions) and P = Σ_{j ≤ N}
(−1)^j q_w^{j(j−1)/2} t_j X^{N−j} with N = `Fintype.card n`, which is `heckePoly w.q N t`. -/
lemma hasHeckePolyAt_iff (hw : star w ≠ w) {P : Polynomial ℂ} :
    HasHeckePolyAt f.val w hw P ↔
      f ∈ sphericalAt (V.formTranslation κ) w ∧
        ∃ t : ℕ → ℂ, P = heckePoly w.q (Fintype.card n) t ∧
          ∀ j : ℕ, heckeSplit (V.formTranslation κ) hw j f = t j • f := by
  -- The inclusion of forms in functions commutes with the Hecke operators.
  have h_map (j : ℕ) : heckeSplit (rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ)) hw j f.val =
      (heckeSplit (V.formTranslation κ) hw j f).val :=
    (map_heckeSplit hw j (V.forms κ).subtype fun _ _ ↦ rfl).symm
  simp [HasHeckePolyAt, h_map, Subtype.ext_iff]

/-- For a split place `w` and an open subgroup `H`, the preimage of `H` under the endomorphism of
the finite adelic unitary group that replaces the components at `w` and `w̄` by `1`. -/
noncomputable def offPartComap (hw : star w ≠ w) (H : OpenSubgroup (Gf E n)) :
    OpenSubgroup (Gf E n) :=
  H.comap
    (MonoidHom.mk' (fun g ↦ g * (ofSplitPlace hw (g.atPlace w))⁻¹) (by
      simp [(commute_supportedOn_trivialOn (ofSplitPlace_mem_supportedOn _ _) _).inv_left.eq,
        mul_assoc]))
    (by simp; fun_prop)

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Grunwald
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.New.SUnit end GRHReadable.New.SUnit
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Grunwald's theorem in prime degree and CM steps with prescribed local behaviour

The file studies continuous characters `χ : Γ → ℚ/ℤ` of absolute Galois groups `Γ = Gal(Ω/E)` (`Ω`
the algebraic closure; `New.EmbeddedNumberField E`: a number field with an embedding into `Ω`) of CM
fields `E` that are killed by a prime `p`, and the cyclic extensions of degree `p` they cut out.
Grunwald's theorem in prime degree produces such characters with prescribed local behaviour. If `E`
is stably unramified (here: `New.HasPrimitiveRoot5040 E`, a primitive 5040th root of unity lies in
`E`) and the symmetrised character is nonzero and kills inertia above `p`, the field cut out by the
symmetrised character is a step of degree `p` over `E`. Weil data lift to stably unramified CM
extensions `L` whose CM type restricts to that of `E` and whose relative different is prime to the
places fixed by conjugation. Together these results give a step of prime degree with Weil data and a
prescribed completion at a split place.

## Main definitions and results

* `New.grunwald`: a character of the finite ideles of a totally complex field, killed by `p`, agrees
  with a Galois character killed by `p` at finitely many given places, and on the units at every
  place whose norm is not prime.
* `New.QZChar.symmetrise`, `New.QZChar.abelianLift_symmetrise`: for a CM field, the character
  `g ↦ χ g + χ (gᶜ)`; on the Artin symbol of an idele `a` it is `χ a + χ (star a)`.
* `New.QZChar.stepField`: the fixed field of the kernel of `New.QZChar.symmetrise χ`. Instances show
  that it is CM, that a CM type of `E` extends to it (`New.CMTypeOver`) and that it inherits
  `New.HasPrimitiveRoot5040`.
* `New.isStep_stepField`: it is a step of degree `p` over `E` if `New.HasPrimitiveRoot5040 E` holds,
  `χ` is killed by a prime `p`, and `New.QZChar.symmetrise χ` is not zero and kills inertia above
  `p`.
* `New.nonempty_weilData_of_not_dvd_differentIdeal`: if `L` also satisfies
  `New.HasPrimitiveRoot5040`, then `L` has Weil data; in the construction `j` stays, `υ` is composed
  with the norm, and a new idele absorbs the relative different, which is assumed prime to the
  places fixed by conjugation.
* `New.GaloisRep.exists_isStepOfLocalChar`, `New.GaloisRep.exists_step_of_local_char`: given a split
  place `w` below `A` and a nontrivial tame character `χ` of `E_wˣ` killed by a prime `p`, a step
  `E' / E` of degree `p`, again with Weil data, cut out by the symmetrisation of a Galois character
  `ν` that is trivial at `w` and has symmetrisation `χ` there; the only place of `E'` above `w` is
  split and lies under `A`.

Notions from other files:
* `New.locIdele`: The homomorphism sending x ∈ K_v^× to the finite idele with component x at v and 1
  elsewhere; `New.ideleAt v` takes the component at v.
* `New.CMTypeOver`: a CM type of L that restricts to the given CM type of E; the embedding chosen at
  a place extends the one chosen at the place below.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.

## Relation to the literature

Known result: Grunwald–Wang theorem in prime exponent. It is proved over a totally complex field,
and the character also agrees with the given one on units at all primes of degree above one. It
yields a CM extension of prime degree with prescribed tame completion at a split place. Source:
Artin–Tate, Class Field Theory (1968), ch. X; S. Wang, Grunwald–Wang theorem, an effective version,
arXiv 1401.0389 (2014).

See also `Lib.Weil.MixedModel.ZeroTerm`.
-/

namespace New

/-!
## Grunwald's theorem in prime degree and the symmetrised character

`New.QZChar Γ` is the group of continuous characters `Γ → ℚ/ℤ`, `New.QZChar.abelianLift χ` the
induced map on `Γ^ab` (written multiplicatively), `New.artinMap` the global Artin map on finite
ideles.
-/

section Grunwald

open _root_.NumberField _root_.QuotientGroup _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.QZChar _root_.Valued _root_.GRHReadable.New.QZ _root_.Algebra _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.New.SUnit _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.Fact

variable {E : Type} [Field E] [NumberField E] [Algebra E Ω]

variable [IsCMField E] (χ : QZChar Gal(Ω/E))

/-- The value of `New.QZChar.symmetrise χ` at `g` is `χ g + χ (gᶜ)`. -/
lemma QZChar.symmetrise_val_apply (g : Gal(Ω/E)) :
    (symmetrise χ).val g = χ.val g + χ.val (conjGal g) := rfl

/-- On the Artin symbol of an idele `a`, the symmetrised character `New.QZChar.symmetrise χ` takes
the value of `χ` at `a` times the value of `χ` at the conjugate idele `star a`. -/
lemma QZChar.abelianLift_symmetrise (a : (𝔸f E)ˣ) :
    abelianLift (symmetrise χ) (artinMap Gal(Ω/E) a) =
      abelianLift χ (artinMap Gal(Ω/E) a) * abelianLift χ (artinMap Gal(Ω/E) (star a)) := by
  obtain ⟨g, hg⟩ := mk_surjective (artinMap Gal(Ω/E) a)
  -- the Artin symbol of `star a` is the class of `conjGal g`
  rw [← hg, artinMap_star g hg.symm]
  simp [symmetrise_val_apply, ofAdd_add]

end Grunwald

/-!
## The CM field cut out by the symmetrised character, and when it is a step

`New.HasPrimitiveRoot5040 E`: `E` contains a primitive root of unity of order `5040`.
`New.IsStep E' μ`: among other things `[E' : E]` is prime and `μ (z z̄) = 1` exactly when `z` is a
norm from `E'` times an element of `Eˣ`.
-/

section StepField

open _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Algebra _root_.Ideal.Algebra _root_.NumberField.ComplexEmbedding _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.QZ _root_.FractionalIdeal _root_.RingOfIntegers _root_.NumberField.RingOfIntegers

variable {E : Type} [Field E] [EmbeddedNumberField E]

variable [IsCMField E] (χ : QZChar Gal(Ω/E))

/-- If `New.QZChar.symmetrise χ` kills the inertia groups at the places `A : ClosurePlace` of `Ω`
(valuation subrings) over (`IsPlaceOver`) the prime of `E` below `u`, then `u` does not divide the
different of `New.QZChar.stepField χ` over `E`. -/
lemma QZChar.not_dvd_differentIdeal_stepField {u : FinPlace (stepField χ)}
    (h_inertia : ∀ {A : ClosurePlace},
      IsPlaceOver A (u.below E) → inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ)) :
    ¬u.asIdeal ∣ differentIdeal (𝓞 E) (𝓞 (stepField χ)) := by
  -- Take a place of `Ω` over `u`. Its inertia group lies in the kernel of `symmetrise χ`, which
  -- cuts out `stepField χ`, so the ramification index of `u` is one.
  have h_below : IsPlaceOver (placeOver u) (u.below E) := u.isPlaceOver_placeOver.isPlaceOver_below
  obtain ⟨-, h_unram_of_le, -⟩ :=
    h_below.ramification_in_tower (ker (symmetrise χ)) u.isPlaceOver_placeOver
  have h_one : u.asIdeal.ramificationIdx (𝓞 E) = 1 := h_unram_of_le (h_inertia h_below)
  exact not_dvd_differentIdeal_iff.mpr (ramificationIdx_eq_one_iff.mp h_one)

/-- Suppose that `New.QZChar.stepField χ` has degree `p` over `E` and that `New.QZChar.symmetrise χ`
kills the inertia groups at the places above `p`. Then the trace from the integers of
`New.QZChar.stepField χ` to the integers of `E` is onto. -/
lemma range_intTrace_stepField_eq_top {p : ℕ} (h_rank : Module.finrank E (stepField χ) = p)
    (h_unram : ∀ {A : ClosurePlace} {u : FinPlace E}, IsPlaceOver A u → ↑p ∈ u.asIdeal →
      inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ)) :
    (intTrace (𝓞 E) (𝓞 (stepField χ))).range = ⊤ := by
  -- Otherwise all traces lie in a prime `u` of `E`. It contains `tr 1 = p`, so a prime `P` above
  -- `u` is unramified; yet `P` divides the different.
  by_contra h_ne
  obtain ⟨u, hu : LinearMap.range (intTrace (𝓞 E) (𝓞 (stepField χ))) ≤ u.asIdeal⟩ :=
    (IsDedekindDomain.HeightOneSpectrum.ideal_ne_top_iff_exists (not_isField E) _).mp h_ne
  -- `tr 1 = [stepField χ : E] = p`
  have h_trace_one : intTrace (𝓞 E) (𝓞 (stepField χ)) 1 = (p : 𝓞 E) :=
    ext (by simp [algebraMap_intTrace (L := stepField χ), trace_apply, map_one, h_rank])
  have hp_mem : (p : 𝓞 E) ∈ u.asIdeal := hu ⟨1, h_trace_one⟩
  obtain ⟨P, rfl⟩ := FinPlace.comap_surjective (algebraMap E (stepField χ)) u
  refine not_dvd_differentIdeal_stepField χ (fun h_place ↦ h_unram h_place hp_mem)
    (dvd_iff_le.mpr ?_)
  -- `P` contains the different if the traces of `P⁻¹` are integers
  rw [differentialIdeal_le_iff (K := E) (L := stepField χ) P.ne_bot]
  rintro _ ⟨x, hx, rfl⟩
  -- `tr x` is integral: as `u / u = 1`, it suffices that `tr x * u ⊆ u`
  let u : FractionalIdeal (nonZeroDivisors (𝓞 E)) E := (P.below E).asIdeal
  have hu_ne : u ≠ 0 := coeIdeal_ne_zero.mpr (P.below E).ne_bot
  suffices h_div : trace E (stepField χ) x ∈ u / u by
    rw [div_self hu_ne] at h_div
    exact coe_one.le h_div
  -- for `a ∈ u ⊆ P`, `x * a` is an integer `z`, and `tr z = tr x * a` lies in `u`
  refine (mem_div_iff_of_ne_zero hu_ne).mpr ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨z, -, hz : algebraMap (𝓞 (stepField χ)) (stepField χ) z =
      x * algebraMap (𝓞 (stepField χ)) (stepField χ) (algebraMap (𝓞 E) (𝓞 (stepField χ)) a)⟩ :=
    (mem_inv_iff (coeIdeal_ne_zero.mpr P.ne_bot)).mp hx _ ⟨_, ha, rfl⟩
  refine ⟨_, hu ⟨z, rfl⟩, ?_⟩
  -- `z = x * a`, so `tr z = tr x * a`
  show algebraMap (𝓞 E) E (intTrace (𝓞 E) (𝓞 (stepField χ)) z) =
    trace E (stepField χ) x * algebraMap (𝓞 E) E a
  rw [algebraMap_intTrace (L := stepField χ), hz]
  simp [algebraMap_eq_smul_one]

/-- Let `E` be a CM field containing a primitive 5040th root of unity (`New.HasPrimitiveRoot5040`),
and let `p` be prime. Write `New.QZChar.symmetrise χ` for the character `g ↦ χ g + χ gᶜ`, where `gᶜ`
is the conjugate of `g` by complex conjugation. Suppose that (a) `p • χ = 0`, (b)
`New.QZChar.symmetrise χ` is not zero, and (c) it kills the inertia groups at the places above `p`.
Then the field `New.QZChar.stepField χ`, the fixed field of the kernel of `symmetrise χ`, has degree
`p` over `E`. It is a step (`New.IsStep`: a CM field Galois of prime degree over `E`, with an
integer of trace `1`) for the Hecke character `New.QZChar.ideleChar χ = exp (2πi χ ∘ Art)`. This
character has open kernel, is trivial on `Eˣ`, and is `1` at `z z̄` exactly when `z` is a principal
idele times a norm from the field. -/
lemma isStep_stepField [HasPrimitiveRoot5040 E] {p : ℕ} (hp : Nat.Prime p) (hχ : p • χ = 0)
    (hχ_sym_ne : symmetrise χ ≠ 0)
    (h_unram : ∀ {A : ClosurePlace} {u : FinPlace E}, IsPlaceOver A u → ↑p ∈ u.asIdeal →
      inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ)) :
    IsStep (stepField χ) (ideleChar χ) ∧ Module.finrank E (stepField χ) = p := by
  have h_fact : Fact p.Prime := ⟨hp⟩
  -- The degree is the order of the image of `symmetrise χ`, a nontrivial group inside the
  -- `p`-torsion of `ℚ/ℤ`, which is the image of `ZMod p`.
  have h_rank : Module.finrank E (stepField χ) = p := by
    have hχ_apply (g : Gal(Ω/E)) : p • χ.val g = 0 := by
      simpa using congrFun (congrArg Subtype.val hχ) g
    have h_range : (toHom (symmetrise χ)).range ≤ (ofZMod p).toMultiplicative.range := by
      rintro _ ⟨g, rfl⟩
      exact exists_ofZMod (a := χ.val g + χ.val (conjGal g)) (by simp [hχ_apply])
    have h_dvd : (toHom (symmetrise χ)).ker.index ∣ p :=
      calc (toHom (symmetrise χ)).ker.index
        _ = Nat.card (toHom (symmetrise χ)).range := index_ker _
        _ ∣ Nat.card (ofZMod p).toMultiplicative.range := card_dvd_of_le h_range
        _ ∣ Nat.card (Multiplicative (ZMod p)) := card_range_dvd _
        _ = p := Nat.card_zmod p
    have h_ne_one : (toHom (symmetrise χ)).ker.index ≠ 1 := by
      -- otherwise the kernel is everything, and `symmetrise χ` vanishes
      intro h_one
      refine hχ_sym_ne (Subtype.ext (funext fun g ↦ ?_))
      have hg_ker : g ∈ (toHom (symmetrise χ)).ker := (index_eq_one.mp h_one).ge (mem_top g)
      exact ofAdd_eq_one.mp (MonoidHom.mem_ker.mp hg_ker)
    rw [finrank_fixedFieldOf, (hp.dvd_iff_eq h_ne_one).mp h_dvd]
  -- The trace on integers is onto, since the places above `p` are unramified.
  have h_trace : (intTrace (𝓞 E) (𝓞 (stepField χ))).range = ⊤ :=
    range_intTrace_stepField_eq_top χ h_rank h_unram
  subst h_rank
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · -- the kernel of `ideleChar χ` contains that of `χ ∘ Art`, which is open
    exact isOpen_mono (expUnit.ker.ker_le_comap _)
      (continuous_iff_forall_isOpen_ker_comp.mp continuous_artinMap χ)
  · -- the Artin map kills principal ideles, total positivity being void in the CM field `E`
    simp [artinMap_principalIdele_eq_one_of_isTotallyPositive,
      isTotallyPositive_of_isTotallyComplex]
  · -- `ideleChar χ (z * star z)` is `expUnit` of `symmetrise χ` at the Artin symbol of `z`; this
    -- is `1` exactly on the norm group of `stepField χ` (`abelianLift_artinMap_eq_one_iff`)
    intro z
    have h_sym : ideleChar χ (z * star z) =
        expUnit (abelianLift (symmetrise χ) (artinMap Gal(Ω/E) z)) := by
      simp [← abelianLift_symmetrise]
    rw [h_sym, expUnit_eq_one_iff, abelianLift_artinMap_eq_one_iff (symmetrise χ)]
    simp [isTotallyPositive_of_isTotallyComplex]
  · -- an integer `c` with `intTrace c = 1`
    obtain ⟨c, hc⟩ := (eq_top_iff_one _).mp h_trace
    exact ⟨c, by simp [← algebraMap_intTrace (A := 𝓞 E), hc]⟩

end StepField

end New

/-!
## Lifting Weil data to CM extensions unramified at non-split places

Weil data (`New.WeilData E`) on a CM field `E` consist of an element `j = -j̄` with positive
imaginary part under the CM type `Φ` and with `(1 - j⁻¹) / 2` integral, a finite idele `α` such that
`j α ᾱ` generates the inverse different, and a splitting character `υ` (`New.SplittingChar`) that is
`-1` at the uniformisers of the places fixed by conjugation.
-/

/-! ## A CM step of prime degree with prescribed completion at a split place -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.CongruenceLevelMatching
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Matching unit pairs at congruence levels and at unramified places of a step

This file concerns base change along a step `E' / E` (`New.IsStep`): an extension of prime degree
with a character `μ` of the finite ideles of `E`. It constructs levels at which the unit functions
match in the sense of `New.IsMatchingPair`.

## Main definitions and results

* `New.cocyclesSplit_and_isMatchingPair_of_congruence`: at a principal congruence level over a
  profinite ring with tame action, the cocycles split and the indicator functions of the level form
  a matching pair.
* `New.IsStepUnramifiedAt`: `w` is unramified in `E'`, and `μ ∘ Nm` kills the local units above `w`.
* `New.exists_isTameAtLevel_intAdeleMap`: `σ ≠ 1` is tame (`New.IsTameAtLevel`) on the integral
  adeles of `E'` at every `σ`-fixed level that vanishes at the totally ramified places dividing a
  fixed integer `C`.
* `New.exists_isBaseChangeLevel`: below any open subgroup `H` over `E` there are local levels over
  `E'` whose groups above any set of places are `σ`-stable, have split cocycles, and carry matching
  indicator functions.

Notions from other files:
* `New.IsTameAtLevel`: the conditions on a ring endomorphism `τ` with `τ ^ p = 1` and a level `m`
  under which descent works.
* `New.CocyclesSplit`: every `s` in `K` of twisted norm `1` under `τ` is a coboundary `t * (τ t)⁻¹`
  on the support of `u`, for some `t ∈ K` that is `1` off it.
* `New.IsMatchingPair`: a function `f` and a twisted function `φ` match, one characteristic
  polynomial at a time, through a polynomial root (`New.IsNormRoot`).
* `New.localLevel`: the elements of `New.Gf E n` whose component at each place of a set `S` lies in
  a given local group, by default `GL_n` of the local integers, with no condition outside `S`.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

/-!
## Matching pairs at a congruence level over a profinite ring

The main lemma, `New.cocyclesSplit_and_isMatchingPair_of_congruence`, is the local input to the
comparison of trace formulas in base change at places with a principal congruence level.
-/

/-!
## Unramified places of a step and levels with matching unit pairs

`New.placesAbove E' S` is the set of places above `S` and its conjugates, `New.idem A` the adele
that is `1` at the places of `A` and `0` elsewhere, `New.kerCompNorm E' μ` the kernel of `μ ∘ Nm`,
`New.baseChangeGf` the inclusion of the unitary groups, `New.galoisGf σ` the Galois action, and
`New.IsMatchingPairAbove` the matching condition `New.IsMatchingPair` above `S`.
-/

section BaseChangeLevel

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Valued _root_.Module _root_.Matrix.Module _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Subtype _root_.Set.Subtype

namespace New

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [Algebra E E']

section

variable [NumberField E'] (μ : (𝔸f E)ˣ →* ℂˣ)

/-- The place `u` of `E'` is unramified for the step `E' / E` and the character `μ`: its inertia
group is not all of `Gal(E'/E)`, and `μ` kills the norms of the local units at `u`. -/
structure IsStepUnramifiedPlace (u : FinPlace E') : Prop where
  /-- The inertia group of `u` is not all of `Gal(E'/E)`. -/
  exists_notMem_inertia : ∃ τ : Gal(E'/E), τ ∉ u.asIdeal.inertia Gal(E'/E)
  /-- `μ` is trivial on the norms of the local units at `u`. -/
  apply_localNorm_eq_one (x : (LocField u)ˣ) (hx : v x.val = 1) :
    μ (locIdele (u.below E) (localNorm E u x)) = 1

variable (E') in
/-- The place `w` of `E` is unramified for the step `E' / E` and the character `μ`: so is every
place of `E'` above it. -/
def IsStepUnramifiedAt (w : FinPlace E) : Prop :=
  ∀ u : FinPlace E', u.below E = w → IsStepUnramifiedPlace μ u

end

end New

end BaseChangeLevel
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.TwistedTraceIdentity
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.HasFiniteType end GRHReadable.New.HasFiniteType
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Twisted trace identity for a step E'/E of CM fields of prime degree

The main result is `New.twisted_trace_identity`. For a step `E'/E` (`New.IsStep`) of prime degree,
it compares a `σ`-twisted trace on forms over `E'` with a trace on forms over `E`, on the definite
unitary groups of `New.stdSpace`, for matching pairs of test functions. Both sides are expanded by
`New.Space.isSampleTotal_twisted_trace` as weighted sums over samples of pairs
(`New.IsSampleTotal`).

## Main definitions and results

* `New.IsSampleTotal`: a number `a` is a weighted sum of `F` over finitely many points, and the
  weighted number of moves from these points to each relevant point is `c`.
* `New.IsSampleTotal.mul_eq_mul_of_bijOn`: two such sums `a`, `b` with weights `c`, `d` satisfy
  `b * c = d * a` when a map between the point sets matches values and moves.
* `New.Weight.baseChange`: the weight of `E'` that has at each infinite place the data of `κ` at the
  place below.
* `New.exists_trace_mul_weightRep_eq_of_twistedNorm_eq`: the twisted character of `κ.baseChange` at
  `δ` is the character of `κ` at the norm of `δ`.

Notions from other files:
* `New.Space.forms V κ`: the forms of weight `κ` on a space `V`, smooth functions `ψ` on the finite
  adelic unitary group `Gf E n` (`U (1 : Matrix n n (𝔸f E))`; `U V.J` is the rational one) with
  `ψ (V.embFin γ * g) = ρ γ (ψ g)` for rational `γ`, where `ρ` is `V.weightRep κ.fst κ.snd` and
  `V.embFin` embeds the rational unitary group; `V.formTranslation κ` is right translation on them.
* `levelSpace π L`: the vectors fixed by `π k` for every `k ∈ L`.
* `New.IsOperatorOf π L T φ`: `T` is the Hecke operator of `φ` on the `L`-fixed vectors.
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.
* `New.twistedNorm τ p δ`: the product `δ * τ δ * ⋯ * τ^[p - 1] δ`.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

/-! ## Double counting of moves between weighted samples of pairs -/

section MoveCounting

open _root_.GRHReadable.Set _root_.Set _root_.Finsupp

/-- There are finitely many points `p i` with complex weights `w i` such that
`a = ∑ w i * F (p i)`, and `∑ w i * #(M (p i) y) = c` for every point `y` such that `F x ≠ 0`
whenever there is a move in `M x y`. Here `M x y` is thought of as the set of moves from `x` to
`y`, and `Set.ncard` is `0` on infinite sets. -/
def New.IsSampleTotal {P A : Type*} (M : P → P → Set A) (F : P → ℂ) (c a : ℂ) : Prop :=
  ∃ w : P →₀ ℂ,
    a = lift ℂ ℂ P F w ∧
    ∀ y : P, (∀ x : P, ∀ g ∈ M x y, F x ≠ 0) → lift ℂ ℂ P (fun x ↦ (M x y).ncard) w = c

/-- Double counting of moves. `IsSampleTotal M F c a` says that, for finitely many points `p i` with
complex weights `w i`, `a = ∑ w i * F (p i)` and `∑ w i * #(M (p i) y) = c` for every `y` such that
`F x ≠ 0` whenever `M x y` (the set of moves from `x` to `y`, with `#` equal to `0` if infinite) is
nonempty. Let `a`, `b` be such totals of `F`, `F'` with weights `c`, `d` for the moves `M`, `N`, and
suppose: `F` vanishes off `S`; `F' y = F x` when `x ∈ S` and `y` has a move to `m x`; and for each
`y` with `F' y ≠ 0`, some `z` and `J` map, for every `x`, the moves from `x` to `z` bijectively onto
the moves from `y` to `m x` (onto `∅` if `x ∉ S`). Then `b * c = d * a`. -/
lemma New.IsSampleTotal.mul_eq_mul_of_bijOn {P Q A B : Type*} {c d a b : ℂ} {M : P → P → Set A}
    {N : Q → Q → Set B} {F : P → ℂ} (F' : Q → ℂ) (h_tot : IsSampleTotal M F c a)
    (h_tot' : IsSampleTotal N F' d b) (m : P → Q) (S : Set P)
    (hF_supp : ∀ x : P, F x ≠ 0 → x ∈ S)
    (hF'_eq : ∀ x ∈ S, ∀ y : Q, ∀ g ∈ N y (m x), F' y = F x)
    (h_bij : ∀ y : Q, F' y ≠ 0 →
      ∃ (z : P) (J : A → B), ∀ x : P, BijOn J (M x z) {g ∈ N y (m x) | x ∈ S}) :
    b * c = d * a := by
  -- Count twice the moves from the points `y` of the second sample to the images `m x` of the
  -- first: summing over `x` first gives `b * c`, summing over `y` first gives `d * a`.
  obtain ⟨w, rfl, hw⟩ := h_tot
  obtain ⟨u, rfl, hu⟩ := h_tot'
  simp only [lift_apply, Finsupp.sum, smul_eq_mul] at hw hu ⊢
  -- If `F' y ≠ 0`, the moves from `y` are counted by the moves to the point `z` of `h_bij`.
  have sum_from (y : Q) :
      F' y * c = F' y * ∑ x ∈ w.support, w x * {g ∈ N y (m x) | x ∈ S}.ncard := by
    by_cases hy : F' y = 0
    · simp [hy]
    obtain ⟨z, J, hJ⟩ := h_bij y hy
    -- a move from `x` to `z` gives one from `y` to `m x` with `x ∈ S`, so `F x = F' y ≠ 0`
    have hF_ne_zero : ∀ x : P, ∀ g ∈ M x z, F x ≠ 0 := fun x g hg ↦ by
      obtain ⟨hg_move, hx_mem⟩ := (hJ x).mapsTo hg
      rwa [← hF'_eq x hx_mem y (J g) hg_move]
    simp only [← hw z hF_ne_zero, (hJ _).ncard_eq]
  -- If `F x ≠ 0`, then `F'` is nonzero at every point with a move to `m x`.
  have sum_to (x : P) : d * F x = F x * ∑ y ∈ u.support, u y * (N y (m x)).ncard := by
    by_cases hx : F x = 0
    · simp [hx]
    rw [← hu (m x) fun y g hg ↦ by rwa [hF'_eq x (hF_supp x hx) y g hg], mul_comm]
  -- The terms agree: a move from `y` to `m x`, `x ∈ S`, gives `F' y = F x`, and `F x = 0` off `S`.
  have term_eq (x : P) (y : Q) :
      F' y * {g ∈ N y (m x) | x ∈ S}.ncard = F x * (N y (m x)).ncard := by
    by_cases hx : x ∈ S
    · obtain h_empty | ⟨g, hg⟩ := (N y (m x)).eq_empty_or_nonempty
      · simp [h_empty]
      · simp [hx, hF'_eq x hx y g hg]
    · simp [hx, not_imp_comm.mp (hF_supp x) hx]
  calc
    _ = ∑ y ∈ u.support, u y * (F' y * c) := by simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ y ∈ u.support, ∑ x ∈ w.support,
          w x * u y * (F' y * {g ∈ N y (m x) | x ∈ S}.ncard) := by
      simp only [sum_from, Finset.mul_sum, mul_assoc, mul_left_comm]
    _ = ∑ x ∈ w.support, ∑ y ∈ u.support, w x * u y * (F x * (N y (m x)).ncard) := by
      simp only [term_eq]
      exact Finset.sum_comm
    _ = ∑ x ∈ w.support, w x * (d * F x) := by
      simp only [sum_to, Finset.mul_sum, mul_assoc, mul_left_comm]
    _ = _ := by simp only [Finset.mul_sum, mul_left_comm]

end MoveCounting

/-!
## The twisted trace of a Hecke operator as a sum over a sample

The moves from a pair `(x, γ)` to a pair `(y, δ)` are the rational `g` with `y⁻¹ * j g * x ∈ K`
and `g⁻¹ * δ * τ g = γ`, where `j` is `V.embFin`.
-/

section TwistedTraceSum

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.LinearMap _root_.GRHReadable.New.Variety _root_.DoubleCoset _root_.GRHReadable.New.HasFiniteType _root_.GRHReadable.Finset _root_.Finset

variable {E n : Type} [Field E] [New.CMType E] [Fintype n] [DecidableEq n]
  (V : New.Space E n 1) (κ : New.Weight E)

/-- The twist `ψ ↦ s ∘ ψ ∘ σ⁻¹` maps forms of weight `κ` on `V` to forms. Here `σ` is an
automorphism of the finite adelic group with continuous inverse, `τ` an automorphism of the
rational unitary group with `V.embFin (τ γ) = σ (V.embFin γ)`, and `s` a linear map of the
coefficient space with `s * ρ γ = ρ (τ γ) * s` for `ρ = V.weightRep κ.fst κ.snd`. -/
lemma New.Space.compLeft_comp_funLeft_mem_forms (σ : Gf E n ≃* Gf E n)
    (hσ_cont : Continuous σ.symm) (τ : U V.J ≃* U V.J)
    (hτ : ∀ γ : U V.J, V.embFin (τ γ) = σ (V.embFin γ))
    (s : (WeylIndex n κ.fst → ℂ) →ₗ[ℂ] WeylIndex n κ.fst → ℂ)
    (hs : ∀ γ : U V.J, s * V.weightRep κ.fst κ.snd γ = V.weightRep κ.fst κ.snd (τ γ) * s)
    {ψ : Gf E n → WeylIndex n κ.fst → ℂ} (hψ : ψ ∈ V.forms κ) :
    (s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm) ψ ∈ V.forms κ := by
  obtain ⟨hψ_smooth, hψ_equivariant⟩ := hψ
  refine ⟨?_, ?_⟩
  · -- the twist is fixed by the preimage under `σ⁻¹` of the right stabiliser of `ψ`, which is open
    have h_stab : (rightStabilizer ψ).comap σ.symm.toMonoidHom ≤
        rightStabilizer ((s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm) ψ) := by
      intro k (hk : ∀ g : Gf E n, ψ (g * σ.symm k) = ψ g)
      simp [hk]
    exact Subgroup.isOpen_mono h_stab (hσ_cont.isOpen_preimage _ hψ_smooth)
  · -- equivariance under `τ γ` follows from that of `ψ` under `γ`, by `hτ` and `hs`
    refine τ.toEquiv.forall_congr_right.mp fun γ g ↦ ?_
    simp_all [DFunLike.ext_iff]

/-- The twist `ψ ↦ s ∘ ψ ∘ σ⁻¹` of forms of weight `κ` (a map of `V.forms κ` by `h_forms`) maps
forms fixed by `L` to forms fixed by `L`, when the automorphism `σ` maps `L` onto itself. -/
lemma New.Space.restrict_compLeft_comp_funLeft_mem_levelSpace {L : Subgroup (Gf E n)}
    (σ : Gf E n ≃* Gf E n) (hσ : L.comap σ = L)
    (s : (WeylIndex n κ.fst → ℂ) →ₗ[ℂ] WeylIndex n κ.fst → ℂ)
    (h_forms : ∀ x ∈ V.forms κ,
      (s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm) x ∈ V.forms κ)
    {ψ : V.forms κ} (hψ : ψ ∈ levelSpace (V.formTranslation κ) L) :
    ((s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm).restrict h_forms) ψ ∈
      levelSpace (V.formTranslation κ) L := by
  intro k
  -- `ψ` is fixed by `σ⁻¹ k ∈ L`, and the twist turns right translation by `σ⁻¹ k` into that by `k`
  have h_fixed (g : Gf E n) :
      (ψ : Gf E n → WeylIndex n κ.fst → ℂ) (g * σ.symm k) =
        (ψ : Gf E n → WeylIndex n κ.fst → ℂ) g := by
    simpa using congrFun (congrArg Subtype.val (hψ ⟨σ.symm k, hσ.le (by simp)⟩)) g
  ext g i
  simp [LinearMap.restrict, h_fixed]

open _root_.Classical in
/-- A weighted count of transporters. Let `L ≤ J` be subgroups of `Gf E n` of finite type for the
rational points `V.Γf`, and let `S g h` be finite sets with `#(S g h) = #(classAut V.Γf J g)` if `g`
and `h` lie in one double coset (`Γ g J = Γ h J`), and `0` otherwise. Then for every `x` the sum
over the double cosets `i` in `Γ \ G / L` of `#(S x i.out) / #(classAut V.Γf L i.out)` is the
index `[J : L]`. -/
lemma New.Space.sum_inv_card_classAut_mul_card_eq_relIndex {L J : Subgroup (Gf E n)}
    [HasFiniteType V.Γf L] [HasFiniteType V.Γf J] (hJ : L ≤ J)
    (S : Gf E n → Gf E n → Finset (U V.J))
    (h_card : ∀ g h : Gf E n, #(S g h) =
      if DoubleCoset.mk V.Γf J g = DoubleCoset.mk V.Γf J h then Nat.card (classAut V.Γf J g) else 0)
    (x : Gf E n) :
    ∑ i : DoubleCoset.Quotient V.Γf L,
      (((Nat.card (classAut V.Γf L i.out) : ℚ)⁻¹ : ℚ) : ℂ) * #(S x i.out) = L.relIndex J := by
  -- The sum is the class sum of `#(S x ·)` at level `L`, which is `[J : L]` times that at level
  -- `J`; to the latter only the class of `x` contributes, with value `1`.
  have h_sum : classSum V.Γf L (fun y ↦ (#(S x y) : ℂ)) =
      (L.relIndex J : ℚ) • classSum V.Γf J fun y ↦ (#(S x y) : ℂ) :=
    classSum_eq_relIndex_smul hJ 1 (Subgroup.ext (by simp)) fun y ↦ by
      rw [h_card, h_card, out_eq', mul_one]
  -- `-mem_classAut` and `-MonoidHom.coe_range` keep `classAut` folded, and `↓` moves its order to
  -- the representative of the class of `x` before the sum is split
  have h_one : ∑ i : DoubleCoset.Quotient V.Γf J,
      (((Nat.card (classAut V.Γf J i.out) : ℚ)⁻¹ : ℚ) : ℂ) * #(S x i.out) = 1 := by
    simp [h_card, out_eq', ↓card_classAut_out x, -mem_classAut, -MonoidHom.coe_range]
  simp_rw [classSum, finsum_eq_sum_of_fintype, Rat.smul_def] at h_sum
  rw [h_sum, h_one]
  simp

end TwistedTraceSum

/-!
## Base change of weights and twisted characters at the norm

A weight `κ` (`New.Weight`) is a Young diagram `κ.fst` and a power `κ.snd` of the determinant at
each infinite place, and `New.Space.weightRep` is the representation of the rational unitary
group that it defines.
-/

/-!
## The twisted trace identity for matching pairs

Conventions: `New.galoisGf σ` is the action of `σ` on `New.Gf E' n`, `New.baseChangeGf` the
inclusion of `New.Gf E n` into `New.Gf E' n`, and `New.IsMatchingPair` the matching condition
between a function `f` over `E` and a function `φ` over `E'` (on `New.Gf E' n`, written `U 1`).
-/

section TwistedTraceIdentity

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Module _root_.Matrix.Module _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New _root_.GRHReadable.New.U _root_.GRHReadable.New.Space

attribute [local implicit_reducible] stdSpace

/-- Let `x` and `δ` be finite adelic unitary points over `E'`. The twisted norm (for the action
`galoisGf σ` of `σ`, with `[E' : E]` factors) of the twisted conjugate `x⁻¹ * δ * σ x` is the
conjugate `x⁻¹ * N δ * x` of the twisted norm `N δ` of `δ`. This uses `σ ^ [E' : E] = 1`. -/
lemma New.twistedNorm_inv_mul_mul_galoisGf {E E' n : Type*} [Field E] [CMType E] [Field E']
    [Algebra E E']
    [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} [CMTypeOver E E'] [IsGalois E E'] (x δ : Gf E' n) :
    twistedNorm (galoisGf σ) (finrank E E') (x⁻¹ * δ * galoisGf σ x) =
      x⁻¹ * twistedNorm (galoisGf σ) (finrank E E') δ * x := by
  -- `galoisGf σ` applies `adeleMap σ` to the entries, so its `k`-th iterate applies
  -- `adeleMap σ ^ k`.
  have h_iter (k : ℕ) (y : Gf E' n) :
      ((galoisGf σ)^[k] y).val = y.val.map (adeleMap ↑σ ^ k) := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih => exact ih (galoisGf σ y)
  refine twistedNorm_conj _ _ (Subtype.ext ?_) _
  rw [h_iter, adeleMap_pow_finrank_eq_one]
  rfl

/-- A global completion of a norm root `z` of the characteristic polynomial `P` of a rational
unitary `δ` over `E'`, when `σ` fixes `P`: for some rational `z₀` and adelic `b`,
`x = z₀ * σ b * z` is invertible at `e ν` for every rational `ν` of characteristic polynomial `P`,
and every root quotient `r` of `x` at `e ν` (`r * x(e ν)ᴴ = x(e ν)`) is one of `b` (`e` the
inclusion of rational into adelic points). -/
lemma New.exists_isUnit_aeval_and_isRootQuotient_le {E E' n : Type} [Field E] [CMType E]
    [Field E'] [Algebra E E'] [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} (hσ : σ ≠ 1)
    {μ : (𝔸f E)ˣ →* ℂˣ} [CMTypeOver E E'] [IsStep (E := E) E' μ] {δ : U (1 : Matrix n n E')}
    (h_fixed : σ • (δ : Matrix n n E').charpoly = (δ : Matrix n n E').charpoly)
    {z : (𝔸f E')[X]} (hz : IsNormRoot n (adeleMap σ) (finrank E E') 1 (kerCompNorm E' μ)
      ((δ : Matrix n n E').charpoly.map (algebraMap E' (𝔸f E'))) z) :
    let e : U (1 : Matrix n n E') →* Gf E' n :=
      U.map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
        (map_one (algebraMap E' (𝔸f E')).mapMatrix)
    ∃ (z₀ : E'[X]) (b : (𝔸f E')[X]), ∀ ν : U (1 : Matrix n n E'),
      (ν : Matrix n n E').charpoly = (δ : Matrix n n E').charpoly →
        let x : (𝔸f E')[X] := z₀.map (algebraMap E' (𝔸f E')) * (b.map (adeleMap ↑σ) * z)
        IsUnit (aeval (e ν : Matrix n n (𝔸f E')) x) ∧
          IsRootQuotient (e ν) x ≤ IsRootQuotient (e ν) b := by
  intro e
  have hσ_pow : σ ^ finrank E E' = 1 := by simp [← IsGalois.card_aut_eq_finrank]
  obtain ⟨z₀, b, hb⟩ := exists_global_root Fact.out hσ_pow hσ ⟨δ, rfl⟩ h_fixed hz
  rw [mul_comm z] at hb
  refine ⟨z₀, b, fun ν hν ↦ hb (e ν) ?_⟩
  -- A unitary matrix is normal, so the radical of its characteristic polynomial kills it.
  exact (map_aeval_matrix _ _ _).symm.trans (by simp [← hν])

section MatchingRoots

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [Algebra E E'] [Fintype n] [DecidableEq n]
  [CMTypeOver E E']

/-- Facts about the maps between unitary points over `E` and `E'` in `New.twisted_trace_identity`:
`j` is base change of rational points from `E` to `E'`, `ω` the action of `σ` on rational points
over `E'`, `e` the inclusion of rational into finite adelic points. The maps `j` and `e` are
injective, the three maps are compatible with `σ` and with base change, Galois descent holds for
adelic and for rational points, and a rational cocycle of twisted norm one that splits adelically
splits (Hasse principle). -/
structure New.IsBaseChangeMaps (σ : Gal(E'/E))
    (j : U (1 : Matrix n n E) →* U (1 : Matrix n n E'))
    (ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E')) (e : U (1 : Matrix n n E') →* Gf E' n) :
    Prop where
  j_injective : Injective j
  e_injective : Injective e
  map_apply_eq_galoisGf (δ : U (1 : Matrix n n E')) : e (ω δ) = galoisGf σ (e δ)
  map_apply_eq_baseChangeGf (γ : U (1 : Matrix n n E)) :
    e (j γ) = baseChangeGf ((stdSpace E n).embFin γ)
  map_apply_eq_self (γ : U (1 : Matrix n n E)) : ω (j γ) = j γ
  galoisGf_baseChangeGf (g : Gf E n) : galoisGf σ (baseChangeGf g) = baseChangeGf g
  /-- Galois descent for finite adelic points. -/
  exists_baseChangeGf_eq (g : Gf E' n) : galoisGf σ g = g → ∃ k : Gf E n, baseChangeGf k = g
  /-- Galois descent for rational points. -/
  exists_j_eq (δ : U (1 : Matrix n n E')) : ω δ = δ → ∃ γ : U (1 : Matrix n n E), j γ = δ
  /-- The Hasse principle: a rational cocycle of twisted norm one that splits adelically splits. -/
  exists_ω_eq_inv_mul (s : U (1 : Matrix n n E')) (u : Gf E' n) :
    e s = u * (galoisGf σ u)⁻¹ → twistedNorm ω (finrank E E') s = 1 →
      ∃ g : U (1 : Matrix n n E'), ω g = s⁻¹ * g

/-- Facts about a matching pair `(f, φ)` used by the double counting in
`New.twisted_trace_identity`. `Good ν` marks the rational `ν` over `E'` whose characteristic
polynomial occurs in the matching condition, with a rational root quotient `A ν` and an adelic one
`B ν`. The fields: twisted invariance of `φ` under `K`, goodness at non-zero terms, compatibility
with conjugation, the twisted norm through `A ν` and `B ν`, and matching of values and of `K`. -/
structure New.IsMatchingRoots (σ : Gal(E'/E)) (K : Subgroup (Gf E' n)) (f : Gf E n → ℂ)
    (φ : U (1 : Matrix n n (𝔸f E')) → ℂ) (j : U (1 : Matrix n n E) →* U (1 : Matrix n n E'))
    (ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E')) (e : U (1 : Matrix n n E') →* Gf E' n)
    (Good : U (1 : Matrix n n E') → Prop) (A : U (1 : Matrix n n E') → U (1 : Matrix n n E'))
    (B : U (1 : Matrix n n E') → Gf E' n) : Prop where
  apply_inv_mul_mul_galoisGf (k : Gf E' n) (hk : k ∈ K) (δ : Gf E' n) :
    φ (k⁻¹ * δ * galoisGf σ k) = φ δ
  good_of_apply_ne_zero (x : Gf E n) (γ : U (1 : Matrix n n E)) :
    f (x⁻¹ * (stdSpace E n).embFin γ * x) ≠ 0 → Good (j γ)
  good_twistedNorm (x : Gf E' n) (δ : U (1 : Matrix n n E')) :
    φ (x⁻¹ * e δ * galoisGf σ x) ≠ 0 → Good (twistedNorm ω (finrank E E') δ)
  good_and_conj_of_semiconjBy {ν ν' : U (1 : Matrix n n E')} (g : U (1 : Matrix n n E')) :
    Good ν → SemiconjBy g ν ν' →
    Good ν' ∧ A ν' = g * A ν * g⁻¹ ∧ B ν' = e g * B ν * (e g)⁻¹
  map_twistedNorm_eq {ν δ : U (1 : Matrix n n E')} : Good ν → SemiconjBy δ (ω ν) ν →
    e (twistedNorm ω (finrank E E') δ) =
      e ν * ((B ν)⁻¹ * e (twistedNorm ω (finrank E E') (A ν * δ)) * B ν)
  exists_inv_mul_eq {ν δ : U (1 : Matrix n n E')} : Good ν → SemiconjBy δ (ω ν) ν →
    ∃ r : Gf E' n, r⁻¹ * e δ = (B ν)⁻¹ * e (A ν * δ) * galoisGf σ (B ν) ∧
      ∀ y : Gf E' n,
        (∀ g : Gf E n, baseChangeGf g = y⁻¹ * e ν * y →
          twistedNorm (galoisGf σ) (finrank E E') (y⁻¹ * r * y) = y⁻¹ * e ν * y →
          f g = φ (y⁻¹ * r * y)) ∧
        ∀ δ' : Gf E' n, twistedNorm (galoisGf σ) (finrank E E') δ' = y⁻¹ * e ν * y → φ δ' ≠ 0 →
          (y⁻¹ * r * y)⁻¹ * δ' ∈ K

variable {σ : Gal(E'/E)} {j : U (1 : Matrix n n E) →* U (1 : Matrix n n E')}
  {ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E')} {e : U (1 : Matrix n n E') →* Gf E' n}
  {K : Subgroup (Gf E' n)} {f : Gf E n → ℂ} {φ : U (1 : Matrix n n (𝔸f E')) → ℂ}
  {Good : U (1 : Matrix n n E') → Prop} {A : U (1 : Matrix n n E') → U (1 : Matrix n n E')}
  {B : U (1 : Matrix n n E') → Gf E' n}

/-- If `δ * ω ν = ν * δ` for the action `ω` of `σ` on rational points over `E'`, then the
characteristic polynomial of `ν` is fixed by `σ`. -/
lemma New.smul_charpoly_eq_of_semiconjBy {ν δ : U (1 : Matrix n n E')}
    (hν : SemiconjBy δ (U.mapEnd (map_star_CM σ) ν) ν) :
    σ • (ν : Matrix n n E').charpoly = (ν : Matrix n n E').charpoly := by
  -- `ω ν` is conjugate to `ν` by `δ`, and its matrix is that of `ν` with `σ` on the entries.
  have h_map : ((ν : Matrix n n E').map σ).charpoly = (ν : Matrix n n E').charpoly := by
    simpa [U.map, ← mul_assoc] using
      congrArg (fun g : U (1 : Matrix n n E') ↦ ((δ⁻¹ * g : U 1) : Matrix n n E').charpoly) hν.eq
  rwa [smul_eq_map, ← charpoly_map]

/-- The twisted norm for `galoisGf σ` of a twisted conjugate `x⁻¹ * e δ * σ x` of a rational point
`δ` over `E'` is the conjugate by `x` of `e` applied to the twisted norm of `δ` for `ω`. -/
lemma New.IsBaseChangeMaps.twistedNorm_conj [IsGalois E E']
    (H : New.IsBaseChangeMaps σ j ω e) (x : Gf E' n) (δ : U (1 : Matrix n n E')) :
    twistedNorm (galoisGf σ) (finrank E E') (x⁻¹ * e δ * galoisGf σ x) =
      x⁻¹ * e (twistedNorm ω (finrank E E') δ) * x := by
  rw [map_twistedNorm e H.map_apply_eq_galoisGf, twistedNorm_inv_mul_mul_galoisGf]

/-- A rational point `δ` over `E'` and its twisted norm `ν` for `ω` satisfy `δ * ω ν = ν * δ`. -/
lemma New.IsBaseChangeMaps.semiconjBy_twistedNorm [IsGalois E E']
    (H : New.IsBaseChangeMaps σ j ω e) (δ : U (1 : Matrix n n E')) :
    SemiconjBy δ (ω (twistedNorm ω (finrank E E') δ)) (twistedNorm ω (finrank E E') δ) := by
  apply H.e_injective
  -- Conjugate the twisted norm of `e δ` by `e δ` itself.
  have h_conj : e δ * twistedNorm (galoisGf σ) (finrank E E') ((e δ)⁻¹ * e δ * galoisGf σ (e δ)) =
      e δ * ((e δ)⁻¹ * e (twistedNorm ω (finrank E E') δ) * e δ) := by
    rw [H.twistedNorm_conj]
  simpa [← H.map_apply_eq_galoisGf, ← map_twistedNorm e H.map_apply_eq_galoisGf,
    map_twistedNorm ω (fun _ ↦ rfl), mul_assoc] using h_conj

/-- `(A ν)⁻¹` commutes with a good `ν`: take `g = ν' = ν` in
`IsMatchingRoots.good_and_conj_of_semiconjBy`. -/
lemma New.IsMatchingRoots.commute_inv (R : New.IsMatchingRoots σ K f φ j ω e Good A B)
    {ν : U (1 : Matrix n n E')} (h_good : Good ν) : Commute (A ν)⁻¹ ν := by
  obtain ⟨-, hA, -⟩ := R.good_and_conj_of_semiconjBy ν h_good rfl
  exact Commute.inv_left (mul_eq_of_eq_mul_inv hA)

/-- For a good base change `j γ`, `(A (j γ))⁻¹ * ω (j γ) = j γ * (A (j γ))⁻¹` (`ω` fixes `j γ`). -/
lemma New.IsMatchingRoots.semiconjBy_inv (R : New.IsMatchingRoots σ K f φ j ω e Good A B)
    (H : New.IsBaseChangeMaps σ j ω e) {γ : U (1 : Matrix n n E)} (h_good : Good (j γ)) :
    SemiconjBy (A (j γ))⁻¹ (ω (j γ)) (j γ) := by
  rw [H.map_apply_eq_self]
  exact R.commute_inv h_good

/-- `B ν` commutes with `e ν` for a good `ν`: take `g = ν' = ν` in
`IsMatchingRoots.good_and_conj_of_semiconjBy`. -/
lemma New.IsMatchingRoots.commute_map (R : New.IsMatchingRoots σ K f φ j ω e Good A B)
    {ν : U (1 : Matrix n n E')} (h_good : Good ν) : Commute (B ν) (e ν) := by
  obtain ⟨-, -, hB⟩ := R.good_and_conj_of_semiconjBy ν h_good rfl
  exact mul_eq_of_eq_mul_inv hB

/-- For a good base change `j γ`, the twisted norm of `(A (j γ))⁻¹` is `j γ`. -/
lemma New.IsMatchingRoots.twistedNorm_inv (R : New.IsMatchingRoots σ K f φ j ω e Good A B)
    (H : New.IsBaseChangeMaps σ j ω e) {γ : U (1 : Matrix n n E)} (h_good : Good (j γ)) :
    twistedNorm ω (finrank E E') (A (j γ))⁻¹ = j γ := by
  apply H.e_injective
  rw [R.map_twistedNorm_eq h_good (R.semiconjBy_inv H h_good)]
  simp [twistedNorm]

/-- For a good base change `j γ` and `x` over `E`, the value of `f` at `x⁻¹ * γ * x` is the value of
`φ` at the twisted conjugate of `e (A (j γ))⁻¹` by `y = (B (j γ))⁻¹ * baseChangeGf x`. -/
lemma New.IsMatchingRoots.apply_inv_mul_embFin_mul_eq [IsGalois E E']
    (R : New.IsMatchingRoots σ K f φ j ω e Good A B) (H : New.IsBaseChangeMaps σ j ω e)
    (x : Gf E n) (γ : U (1 : Matrix n n E)) (h_good : Good (j γ)) :
    f (x⁻¹ * (stdSpace E n).embFin γ * x) =
      φ (((B (j γ))⁻¹ * baseChangeGf x)⁻¹ * e (A (j γ))⁻¹ *
        galoisGf σ ((B (j γ))⁻¹ * baseChangeGf x)) := by
  -- Take `δ = (A (j γ))⁻¹` in `exists_inv_mul_eq`; its twisted norm is `j γ`.
  have h_semi : SemiconjBy (A (j γ))⁻¹ (ω (j γ)) (j γ) := R.semiconjBy_inv H h_good
  obtain ⟨r, hrδ, h_match⟩ := R.exists_inv_mul_eq h_good h_semi
  have h_comm_B : Commute (B (j γ)) (e (j γ)) := R.commute_map h_good
  set y : Gf E' n := (B (j γ))⁻¹ * baseChangeGf x
  have hr_eq : r = e (A (j γ))⁻¹ * (galoisGf σ (B (j γ)))⁻¹ * B (j γ) := by
    simpa [eq_inv_mul_iff_mul_eq, eq_mul_inv_iff_mul_eq, mul_assoc] using congrArg Inv.inv hrδ
  have h_eq : y⁻¹ * r * y = y⁻¹ * e (A (j γ))⁻¹ * galoisGf σ y := by
    simp [y, hr_eq, H.galoisGf_baseChangeGf, mul_assoc]
  have h_norm : twistedNorm (galoisGf σ) (finrank E E') (y⁻¹ * r * y) = y⁻¹ * e (j γ) * y := by
    rw [h_eq, H.twistedNorm_conj, R.twistedNorm_inv H h_good]
  have h_bc : baseChangeGf (x⁻¹ * (stdSpace E n).embFin γ * x) = y⁻¹ * e (j γ) * y := by
    simp [y, ← H.map_apply_eq_baseChangeGf, h_comm_B.left_comm, mul_assoc]
  obtain ⟨h_value, -⟩ := h_match y
  rw [h_value _ h_bc h_norm, h_eq]

end MatchingRoots

end TwistedTraceIdentity
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.QuadraticStep
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
namespace GRHReadable.New.decompGroup end GRHReadable.New.decompGroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Split places over ℚ(√−d) and quadratic steps with prescribed splitting

Let `K = ℚ(√-d)` (`New.QuadField` d, d ≡ 3 mod 4). For a CM field `E` containing `K`, we study the
places of `E` above split places of `K` prime to `d` (`New.GaloisRep.IsSplitPrimeToDisc`). For
stably unramified `E`, above each such place of `K` one can be chosen so that neither it nor its
conjugate equals one of two given places. We also construct a quadratic step `E'` over any stably
unramified CM field `E` (`New.HasPrimitiveRoot5040`: `E` contains a primitive 5040th root of unity).
The field `E'` contains `ℚ(√-D)` and has prescribed behaviour at the places over a given integer
`n`.

## Main definitions and results

* `New.GaloisRep.IsSplitPrimeToDisc.isSplit_of_below`: such a place differs from its complex
  conjugate.
* `New.GaloisRep.IsSplitPrimeToDisc.exists_place_above_ne`: if E satisfies
  `New.HasPrimitiveRoot5040`, each such place of K has a place of E above it such that neither it
  nor its conjugate equals one of two given places.
* `New.GaloisRep.exists_isQuadraticStep`, `New.GaloisRep.exists_isStep_hasQuadSubfield`: the step
  `E' = stepField χ`, for a character `χ` of `Gal(Ω/E)`, with the idele character of `χ`
  (`New.GaloisRep.IsQuadraticStep`).

Notions from other files:
* `New.GaloisRep.IsSplitPrimeToDisc`: The prime u of ℚ(√−d) contains an element x = (1 + √−d)/2 − b,
  b ∈ ℤ, that is coprime to its conjugate x̄.
* `New.IsStep`: A step `E'/E`: `E` is stably unramified, and `E'` is a CM field Galois over `E` of
  prime degree.
* `New.QZChar`: Continuous characters of a group with values in `New.QZ` = ℚ/ℤ; `QZ.mk r` is the
  class of `r : ℚ`, so `QZ.mk 2⁻¹` is `1 / 2`.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank` for sources.
-/

namespace New.GaloisRep

/-!
## Places above split primes of ℚ(√−d)

`star w` is the complex conjugate of a place `w`, `New.FinPlace.q w` its norm and
`New.FinPlace.below w` the place below it; `w.IsSplit` says that `star w ≠ w`.
-/

/-!
## Existence of a quadratic step

`New.QZChar.stepField χ` is the field cut out by the character `symmetrise χ : g ↦ χ g + χ gᶜ`,
where `gᶜ` is the conjugate of `g` by complex conjugation `cmConj` on `Ω`, an algebraic closure of ℚ
into which `E` is embedded (`EmbeddedNumberField E`).
-/

section QuadraticStep

open _root_.NumberField _root_.IsDedekindDomain _root_.NumberField.HeightOneSpectrum _root_.IsDedekindDomain.HeightOneSpectrum _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Nat _root_.Nat _root_.ZMod _root_.GRHReadable.New.decompGroup _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.Cohomology _root_.GRHReadable.New.QuadField _root_.algebraMap

open scoped _root_.Classical in
/-- The quadratic character of `E(b)`, where `b ≠ 0` and `b ^ 2 ∈ E`: its value at `g` is `0` if
`g b = b` and `1 / 2` otherwise. -/
lemma exists_qzChar_of_sq_eq {E : Type} [Field E] [EmbeddedNumberField E] {b : Ω} {x : E}
    (hb : b ^ 2 = algebraMap E Ω x) (hb0 : b ≠ 0) :
    ∃ χ : QZChar Gal(Ω/E),
      2 • χ = 0 ∧ ∀ g : Gal(Ω/E), χ.val g = if g b = b then 0 else QZ.mk 2⁻¹ := by
  have h_half_add : QZ.mk 2⁻¹ + QZ.mk 2⁻¹ = 0 := by
    simpa [two_smul] using (addOrderOf_eq_prime_iff.mp (QZ.addOrderOf_mk_inv two_pos)).left
  -- `g ↦ g b` takes only the values `b` and `-b`, and `g b = -b` multiplies like a sign.
  have h_cocycle (g h : Gal(Ω/E)) :
      (if (g * h) b = b then 0 else QZ.mk 2⁻¹) =
        (if g b = b then 0 else QZ.mk 2⁻¹) + if h b = b then 0 else QZ.mk 2⁻¹ := by
    cases apply_sqrt_eq_or_eq_neg g hb <;> cases apply_sqrt_eq_or_eq_neg h hb <;>
      simp [*, neg_eq_self]
  let χ : QZChar Gal(Ω/E) :=
    ⟨fun g ↦ if g b = b then 0 else .mk 2⁻¹,
      ((isLocallyConstant_smul b).comp fun c ↦ if c = b then 0 else QZ.mk 2⁻¹).continuous,
      fun g h ↦ by simpa using h_cocycle g h⟩
  refine ⟨χ, ?_, fun g ↦ rfl⟩
  ext
  simp [χ, ite_add_ite, h_half_add, two_smul]

/-- Local test: let `A` be a place of `Ω` over the place `w` of `E`. If `c ^ 2 = x` and
`1 - x * u ^ 2` lies in a power of `w` that does not contain `4`, then the decomposition group at
`A` fixes `c`. -/
lemma apply_sqrt_eq_self_of_mem_pow {E : Type*} [Field E] [EmbeddedNumberField E] {A : ClosurePlace}
    {w : FinPlace E} (hA : IsPlaceOver A w) {k : ℕ} (hk : 4 ∉ w.asIdeal ^ k) {g : Gal(Ω/E)}
    (hg : g ∈ decompGroup Gal(Ω/E) A) {c : Ω} {x u : 𝓞 E} (hc : c ^ 2 = algebraMap E Ω x)
    (hu : 1 - x * u ^ 2 ∈ w.asIdeal ^ k) :
    g c = c := by
  refine (apply_sqrt_eq_or_eq_neg g hc).resolve_right fun h_neg ↦ ?_
  -- Otherwise `g` exchanges `a = 1 + c * u` and `a' = 1 - c * u`, so these have the same valuation.
  let a : Ω := 1 + c * algebraMap E Ω u
  let a' : Ω := 1 - c * algebraMap E Ω u
  have h_swap : g • a = a' := by simp [a, a', h_neg, sub_eq_add_neg]
  have h_val : A.valuation a' = A.valuation a := by rw [← h_swap]; exact val_smul hg a
  have h_two : A.valuation (a' + a) ≤ A.valuation a := A.valuation.map_add_le h_val.le le_rfl
  -- Since `(a' + a) ^ 2 = 4` and `a * a' = 1 - x * u ^ 2`, this forces `4 ∈ w ^ k`.
  have h_sum : algebraMap E Ω (4 : 𝓞 E) = (a' + a) * (a' + a) := by norm_num [a, a', map_ofNat]
  have h_prod : algebraMap E Ω (1 - x * u ^ 2 : 𝓞 E) = a * a' := by
    simp [a, a', ← hc]
    ring
  have h_four : A.valuation (algebraMap E Ω (4 : 𝓞 E)) ≤
      A.valuation (algebraMap E Ω (1 - x * u ^ 2 : 𝓞 E)) := by
    simpa only [h_sum, h_prod, _root_.map_mul, h_val] using mul_le_mul' h_two h_two
  rw [← intValuation_le_pow_iff_mem, ← valuation_of_algebraMap (K := E)] at hk hu
  exact hk (((hA.isEquiv ..).mp h_four).trans hu)

/-- Let `b ^ 2 = α * t`, and let `A` be a place of `Ω` over the place `w` of `E`, where `4 ∉ w ^ k`.
Suppose that `1 - α * t * u ^ 2 ∈ w ^ k` for some `u`, or that `star w = w`, `α * t ∉ w` and
`2 ∉ w`. Then the inertia group at `A` fixes `b`: by `apply_sqrt_eq_self_of_mem_pow` in the first
case, and because `b ^ 2` and `2` are units at `A` in the second. -/
lemma apply_eq_of_mem_inertiaGroup_of_sq_eq {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] {A : ClosurePlace} {w : FinPlace E} (hA : IsPlaceOver A w) {k : ℕ}
    (hk : 4 ∉ w.asIdeal ^ k) {α t : 𝓞 E} {b : Ω} (hb : b ^ 2 = algebraMap E Ω ↑(α * t))
    (h_local : (∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k) ∨
      star w = w ∧ α * t ∉ w.asIdeal ∧ 2 ∉ w.asIdeal)
    {g : Gal(Ω/E)} (hg : g ∈ inertiaGroup Gal(Ω/E) A) :
    g b = b := by
  rcases h_local with ⟨u, hu⟩ | ⟨-, hαt, h2⟩
  · exact apply_sqrt_eq_self_of_mem_pow hA hk (inertiaGroup_le_decompGroup hg) hb hu
  · have h2_val : A.valuation (2 : Ω) = 1 := hA.valuation_natCast_eq_one_iff.mpr h2
    have hαt_val : A.valuation (algebraMap E Ω ↑(α * t)) = 1 :=
      hA.valuationVia_eq_one_iff.mpr ((valuation_eq_one_iff_notMem ..).mpr hαt)
    have h_fix : g • algebraMap E Ω ↑(α * t) = algebraMap E Ω ↑(α * t) := by simp
    exact inertia_fixes_root_of_unit hg h2_val hb hαt_val h_fix

/-- Let `b ^ 2 = α * t`, and let `A` be a place of `Ω` over the place `w` of `E`, where `4 ∉ w ^ k`.
Suppose that `1 - α * t * u ^ 2 ∈ w ^ k` for some `u`, or that `star w = w`, `α * t ∉ w` and
`2 ∉ w`. If `w` is split (`star w ≠ w`), which excludes the second case, then the decomposition
group at `A` fixes `b`. -/
lemma apply_eq_of_mem_decompGroup_of_sq_eq {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] {A : ClosurePlace} {w : FinPlace E} (hA : IsPlaceOver A w) {k : ℕ}
    (hk : 4 ∉ w.asIdeal ^ k) {α t : 𝓞 E} {b : Ω} (hb : b ^ 2 = algebraMap E Ω ↑(α * t))
    (h_local : (∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k) ∨
      star w = w ∧ α * t ∉ w.asIdeal ∧ 2 ∉ w.asIdeal)
    (h_split : w.IsSplit) {g : Gal(Ω/E)} (hg : g ∈ decompGroup Gal(Ω/E) A) :
    g b = b := by
  obtain ⟨u, hu⟩ : ∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k :=
    h_local.resolve_right fun ⟨h_star_eq, _⟩ ↦ h_split h_star_eq
  exact apply_sqrt_eq_self_of_mem_pow hA hk hg hb hu

open scoped _root_.Classical in
/-- Let `χ` be the quadratic character of `E(b)` (`hχ`), where `b ≠ 0`, `b ^ 2 = x` and
`cmConj b ^ 2 = star x`, and let `c ≠ 0` in `E`. Then `symmetrise χ` vanishes at `g` exactly when
`g` fixes `c * b * cmConj b`: both say that `g` has the same sign on `b` and on `cmConj b`. -/
lemma symmetrise_apply_eq_zero_iff {E : Type} [Field E] [EmbeddedNumberField E] [IsCMField E]
    {χ : QZChar Gal(Ω/E)} {b : Ω} {x : 𝓞 E}
    (hχ : ∀ g : Gal(Ω/E), χ.val g = if g b = b then 0 else QZ.mk 2⁻¹)
    (hb : b ^ 2 = algebraMap E Ω ↑x) (hb_conj : cmConj b ^ 2 = algebraMap E Ω (star ↑x))
    (hb0 : b ≠ 0) {c : E} (hc : c ≠ 0) (g : Gal(Ω/E)) :
    (symmetrise χ).val g = 0 ↔
      g (algebraMap E Ω c * b * cmConj b) = algebraMap E Ω c * b * cmConj b := by
  obtain ⟨h_half_add, h_half_ne⟩ : QZ.mk 2⁻¹ + QZ.mk 2⁻¹ = 0 ∧ QZ.mk 2⁻¹ ≠ 0 := by
    simpa [two_smul] using addOrderOf_eq_prime_iff.mp (QZ.addOrderOf_mk_inv two_pos)
  cases apply_sqrt_eq_or_eq_neg g hb <;> cases apply_sqrt_eq_or_eq_neg g hb_conj <;>
    simp [*, conjGal, QZChar.comap, neg_eq_self]

open scoped _root_.Classical in
/-- Let `E` be a CM field and `χ` the character of `Gal(Ω/E)` that is `0` at the `g` with `g b = b`
and `1 / 2` elsewhere. Let `symmetrise χ` be `g ↦ χ g + χ gᶜ`, where `gᶜ` is the conjugate of `g` by
complex conjugation `cmConj` on `Ω`, an algebraic closure of ℚ into which `E` is embedded
(`EmbeddedNumberField E`). Let `P` be a finite place with `n ∉ P`, let `σ` lie in the inertia group
at `placeOver P` (a chosen place of `Ω` over `P`) with `symmetrise χ σ ≠ 0`, and let the subgroup
`H` contain the inertia groups at all places of `Ω` above finite places of `E` prime to `n` of norm
`q` at most that of `P`; then every `g` has some `h ∈ H` with `g * h` in the kernels of both
`symmetrise χ` and `χ`. -/
lemma exists_mul_mem_ker_symmetrise_inf_ker {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] {χ : QZChar Gal(Ω/E)} {b : Ω}
    (hχ : ∀ g : Gal(Ω/E), χ.val g = if g b = b then 0 else QZ.mk 2⁻¹) {n : ℕ} {P : FinPlace E}
    (hnP : ↑n ∉ P.asIdeal) {σ : decompGroup Gal(Ω/E) (placeOver P)}
    (hσ_inertia : σ ∈ inertiaGroup (decompGroup Gal(Ω/E) (placeOver P)) (placeOver P))
    (hσ_sym : (symmetrise χ).val σ ≠ 0) {H : Subgroup Gal(Ω/E)}
    (hH : inertiaAbove {x : FinPlace E | ↑n ∉ x.asIdeal ∧ x.q ≤ P.q} ⊆ H) (g : Gal(Ω/E)) :
    ∃ h ∈ H, g * h ∈ ker (symmetrise χ) ⊓ ker χ := by
  -- `H` contains `σ` (inertia over `P`) and `conjGal σ` (inertia over `star P`).
  have hσH : (σ : Gal(Ω/E)) ∈ H := hH ⟨P, by simp [hnP], _, P.isPlaceOver_placeOver, hσ_inertia⟩
  have hσH' : conjGal (σ : Gal(Ω/E)) ∈ H :=
    hH ⟨star P, by simp [hnP], _, P.isPlaceOver_placeOver.conjPlace_star,
      hσ_inertia.conjPlace_conjGal⟩
  obtain ⟨h_half_add, h_half_ne⟩ : QZ.mk 2⁻¹ + QZ.mk 2⁻¹ = 0 ∧ QZ.mk 2⁻¹ ≠ 0 := by
    simpa [two_smul] using addOrderOf_eq_prime_iff.mp (QZ.addOrderOf_mk_inv two_pos)
  -- membership in `QZChar` is continuity and the cocycle identity, here for the trivial action
  obtain ⟨-, h_mul⟩ := χ.property
  -- The subgroup in the goal is the kernel of `g ↦ (χ g, χ (conjGal g))`, with values in
  -- `{0, 1 / 2} ^ 2`. By `hσ_sym` the images of `σ` and `conjGal σ` are `(1 / 2, 0)` and
  -- `(0, 1 / 2)` in some order, so some `σ ^ a * conjGal σ ^ c` cancels the image of `g`.
  have h_mem (g' : Gal(Ω/E)) :
      g' ∈ ker (symmetrise χ) ⊓ ker χ ↔ χ.val g' = 0 ∧ χ.val (conjGal g') = 0 := by
    change χ.val g' + χ.val (conjGal g') = 0 ∧ χ.val g' = 0 ↔ _
    grind
  obtain ⟨a, c, hac⟩ : ∃ a c : Fin 2,
      g * ((σ : Gal(Ω/E)) ^ (a : ℕ) * conjGal (σ : Gal(Ω/E)) ^ (c : ℕ)) ∈
        ker (symmetrise χ) ⊓ ker χ := by
    revert hσ_sym
    -- The goal becomes a disjunction over the four choices of `a` and `c`; it is a case check over
    -- the values `0` and `1 / 2` of `χ` at `g`, `conjGal g`, `σ` and `conjGal σ`.
    simp [-Subgroup.mem_inf, h_mem, h_mul, QZChar.comap, hχ]
    split_ifs <;> simp [*]
  exact ⟨_, mul_mem (pow_mem hσH a) (pow_mem hσH' c), hac⟩

/-- For `E` a CM field containing a primitive 5040th root of unity (`HasPrimitiveRoot5040 E`) and
`n ≠ 0`, there are a `ℚ/ℤ`-valued character `χ` of `Gal(Ω/E)` and `D ≡ 3 (mod 4)` with the following
properties. The field `stepField χ`, the fixed field of the kernel of `g ↦ χ g + χ gᶜ` (`gᶜ` is the
conjugate of `g` by complex conjugation), contains `ℚ(√-D)`. Moreover `χ` and `D` form a quadratic
step over `E` for `n` (`New.GaloisRep.IsQuadraticStep`): `stepField χ` is a step over `E` with
prescribed splitting and ramification at the places over `n`. -/
lemma exists_isQuadraticStep (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] (n : ℕ) (hn : n ≠ 0) :
    ∃ (χ : QZChar Gal(Ω/E)) (D : ℕ) (_ : HasQuadSubfield D (stepField χ)),
      IsQuadraticStep E n χ D := by
  classical
  -- `χ` is the quadratic character of `E(b)`, `b ^ 2 = α * t`, where `α * star α = D` and `t` is
  -- real; then `stepField χ = E(√-D)`. The congruence `D ≡ -1` and the choice of `t` give the
  -- conditions over `n`; ramification of `√-D` at a place `P` prime to `n` gives the generation by
  -- inertia.
  obtain ⟨i, hi_sq, -⟩ := HasPrimitiveRoot5040.exists_mul_self_eq_neg_one (E := E)
  have hi : i ≠ 0 := by grind
  -- With `k` the norm of `4`, no `w ^ k` contains `4`: its norm is at least `2 ^ k > k`.
  let k : ℕ := (span {(4 : 𝓞 E)}).absNorm
  have hk (w : FinPlace E) : 4 ∉ w.asIdeal ^ k := four_notMem_pow_absNorm_span_four w
  -- The modulus makes `D ≡ 3 (mod 4)`, `n ∣ (D + 1) / 4` and `D ≡ -1 (mod w ^ k)` for `w ∣ 2 * n`.
  obtain ⟨D, α, P, ⟨M, hM⟩, hα, hnP, hP⟩ : ∃ (D : ℕ) (α : 𝓞 E) (P : FinPlace E),
      4 * n * (2 * n) ^ k ∣ D + 1 ∧ α * star α = D ∧ ↑n ∉ P.asIdeal ∧
      P.valuation E ↑(-D : 𝓞 E) = WithZero.exp (-1) :=
    exists_norm_uniformiser E (by positivity) ((dvd_mul_right 4 n).mul_right _) hn
  have hD4 : Fact (D % 4 = 3) := ⟨by grind⟩
  have hD (w : FinPlace E) (hw : 2 ∈ w.asIdeal ∨ ↑n ∈ w.asIdeal) : ↑(D + 1) ∈ w.asIdeal ^ k := by
    simp [hM, pow_mem_pow (w.isPrime.mul_mem_iff_mem_or_mem.mpr hw), mul_mem_left, mul_mem_right]
  obtain ⟨t, ht, ht_real, ht_local⟩ :=
    exists_real_twist hn (by simp [k]) hα fun w hw ↦ hD w (.inr hw)
  -- `(b * cmConj b) ^ 2 = D * t ^ 2`, so `y` below is a square root of `-D`.
  obtain ⟨b, hb⟩ := Variety.IsAbsIntegrallyClosed.exists_pow_eq 2 (algebraMap E Ω ↑(α * t))
  have hb_conj : cmConj b ^ 2 = algebraMap E Ω (star ↑(α * t)) := by
    rw [← map_pow, hb, cmConj_algebraMap]
  let y : Ω := algebraMap E Ω (i / t) * b * cmConj b
  have hy : y ^ 2 = algebraMap E Ω (-D : 𝓞 E) :=
    sq_eq_neg_natCast_of_sq_eq_mul hi_sq ht ht_real hα hb hb_conj
  have hy0 : y ≠ 0 := by
    simpa using hy.trans_ne (show algebraMap E Ω (-D : 𝓞 E) ≠ 0 by simp [NeZero.ne])
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hy0)
  -- The character: `χ g` is `0` or `1 / 2` according as `g b = b` or `g b = -b`.
  obtain ⟨χ, hχ_two, hχ⟩ := exists_qzChar_of_sq_eq hb hb0
  have hχ_ker {g : Gal(Ω/E)} (hg : g b = b) : g ∈ ker χ := (hχ g).trans (ite_eq_left hg)
  -- `symmetrise χ` vanishes at `g` iff `g` has the same sign on `b` and on `cmConj b`, iff `g`
  -- fixes `y`.
  have h_sym (g : Gal(Ω/E)) : (symmetrise χ).val g = 0 ↔ g y = y :=
    symmetrise_apply_eq_zero_iff hχ hb hb_conj hb0 (by simp [hi, ht]) g
  -- The local test with `1 - (-D) * 1 ^ 2 = D + 1`: decomposition groups over `2 * n` fix `y`.
  have h_dec {A : ClosurePlace} {w : FinPlace E} (hA : IsPlaceOver A w)
      (hw : 2 ∈ w.asIdeal ∨ ↑n ∈ w.asIdeal) : decompGroup Gal(Ω/E) A ≤ ker (symmetrise χ) := by
    exact fun g hg ↦ (h_sym g).mpr <|
      apply_sqrt_eq_self_of_mem_pow hA (hk w) hg hy (u := 1) (by simpa [add_comm] using hD w hw)
  -- As `-D` is a uniformiser at `P`, some `σ` in the inertia group over `P` sends `y` to `-y`.
  obtain ⟨σ, hσ_inertia, hσ⟩ := exists_mem_inertiaGroup_smul_eq_neg (by simp [NeZero.ne]) hP hy
  have hσ_sym : (symmetrise χ).val σ ≠ 0 :=
    mt (h_sym σ).mp (hσ.trans_ne (by simpa [neg_eq_self] using hy0))
  -- The step comes from `isStep_stepField`: `2 • χ = 0`, and `symmetrise χ` is nonzero and
  -- unramified above `2`.
  have h_sym_ne : symmetrise χ ≠ 0 := fun h_zero ↦ hσ_sym (by simp [h_zero])
  obtain ⟨h_step, -⟩ := isStep_stepField χ prime_two hχ_two h_sym_ne fun hA hw g hg ↦
      h_dec hA (.inl hw) (inertiaGroup_le_decompGroup hg)
  -- `y` lies in `stepField χ`, which therefore contains `ℚ(√-D)`.
  let y' : stepField χ := ⟨y, fun g ↦ (h_sym _).mp g.prop⟩
  have hy'_sq : y' ^ 2 = -(D : stepField χ) := Subtype.ext (by simp [y', hy])
  let : Algebra (QuadField D) (stepField χ) := (embOfSqrt D (y := y') hy'_sq).toAlgebra
  let h_quad : HasQuadSubfield D (stepField χ) := {}
  refine ⟨χ, D, h_quad,
    { isStep := h_step
      exists_mul_mem_of_inertiaAbove_subset := ⟨P.q, fun H hH g ↦ ?_⟩
      isSplitPrimeToDisc_below := ?_
      decompGroup_le_ker_symmetrise := fun hA hw ↦ h_dec hA (.inr hw)
      inertiaGroup_le_ker_inf := fun {A w} hA hw g hg ↦
        ⟨h_dec hA (.inr hw) (inertiaGroup_le_decompGroup hg), hχ_ker ?_⟩
      decompGroup_le_ker_inf_of_isSplit := fun {A w} hA hw h_split g hg ↦
        ⟨h_dec hA (.inr hw) hg, hχ_ker ?_⟩ }⟩
  · -- `H` contains `σ` and `conjGal σ`, inertia over `P` and over `star P`.
    exact exists_mul_mem_ker_symmetrise_inf_ker hχ hnP hσ_inertia hσ_sym hH g
  · -- A place over `n` contains `(D + 1) / 4`.
    simp +contextual [IsSplitPrimeToDisc.of_mem, hM, mul_assoc, mul_mem_right]
  · -- Inertia at `w ∣ n` fixes `b`.
    exact apply_eq_of_mem_inertiaGroup_of_sq_eq hA (hk w) hb (ht_local w hw) hg
  · -- At a split `w` the local test applies to the whole decomposition group.
    exact apply_eq_of_mem_decompGroup_of_sq_eq hA (hk w) hb (ht_local w hw) h_split hg

/-- For `E` a CM field with `HasPrimitiveRoot5040 E` and `n ≠ 0` there are a character `χ` of
`G_E = Gal(Ω/E)` and `D ≡ 3 (mod 4)` such that `E' = stepField χ` contains `ℚ(√-D)` and has the
properties (a)–(d) below, where `U` is the kernel of `symmetrise χ` and `N = U ⊓ ker χ`;
`inertiaAbove S` holds the inertia groups at the places of `Ω` above places in `S`. These are the
fields of `New.GaloisRep.IsQuadraticStep`, written out. -/
lemma exists_isStep_hasQuadSubfield (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] (n : ℕ) (hn : n ≠ 0) :
    ∃ χ : QZChar Gal(Ω/E),
      let E' : IntermediateField E Ω := stepField χ
      let U : Subgroup Gal(Ω/E) := ker (symmetrise χ)
      let N : Subgroup Gal(Ω/E) := U ⊓ ker χ
      ∃ (D : ℕ) (_ : HasQuadSubfield D E'),
        -- (a) `E'` is a step over `E`
        IsStep E' (ideleChar χ) ∧
        -- (b) inertia away from `n` generates `Gal(Ω/E)` modulo `N`
        (∃ m : ℕ, ∀ H : Subgroup Gal(Ω/E),
          inertiaAbove {x : FinPlace E | ↑n ∉ x.asIdeal ∧ x.q ≤ m} ⊆ H →
          ∀ g : Gal(Ω/E), ∃ h ∈ H, g * h ∈ N) ∧
        -- (c) the places of `E'` over `n` lie over split places of `QuadField D`
        (∀ u : FinPlace E', ↑n ∈ u.asIdeal → IsSplitPrimeToDisc (u.below (QuadField D))) ∧
        -- (d) decomposition and inertia groups at the places of `E` over `n`
        ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w → ↑n ∈ w.asIdeal →
          decompGroup Gal(Ω/E) A ≤ U ∧
          inertiaGroup Gal(Ω/E) A ≤ N ∧
          (w.IsSplit → decompGroup Gal(Ω/E) A ≤ N) := by
  obtain ⟨χ, D, h_sub, h_step⟩ := exists_isQuadraticStep E n hn
  exact ⟨χ, D, h_sub, h_step.isStep, h_step.exists_mul_mem_of_inertiaAbove_subset,
    h_step.isSplitPrimeToDisc_below, fun hA hw ↦ ⟨h_step.decompGroup_le_ker_symmetrise hA hw,
      h_step.inertiaGroup_le_ker_inf hA hw, h_step.decompGroup_le_ker_inf_of_isSplit hA hw⟩⟩

end QuadraticStep

end New.GaloisRep
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

lemma sum_piMatrixUnit : ∑ i : Fin m, ∑ a : Fin (d i), (piMatrixUnit i a a : PiMatrix k d) = 1 := by
  -- in the block `i` only the terms of index `i` are left, and they add up to the identity matrix
  funext i
  simp_all [sum_eq_single i, sum_single_one]

variable {p : Matrix n n k} (f : PiMatrix k d →ₐ[k] Matrix N N k)
  (f' : PiMatrix k d →ₐ[k] Matrix n n k) [Ring B] [Group H] [Algebra k B] [Module.Finite k B]
  (ρ : G →* B)

attribute [local ext] ext_linearMap

/-! ### Intertwiners between algebra maps -/

/-- Given algebra maps f, f' from the product of the M_{d_i}(k) to matrix algebras and matrices U_i,
this is the matrix Σ_i Σ_a f(E^i_{a0}) U_i f'(E^i_{0a}). -/
def intertwiner (U : Fin m → Matrix N n k) : Matrix N n k :=
  ∑ i : Fin m, ∑ a : Fin (d i), f (piMatrixUnit i a) * U i * f' (piMatrixUnit i 0 a)

/-- Multiplying `intertwiner f f' U` on the right by the image under `f'` of the matrix unit
E^i_{ab} gives f(E^i_{a0}) U_i f'(E^i_{0b}). -/
lemma intertwiner_mul_map_piMatrixUnit (U : Fin m → Matrix N n k) (i : Fin m) (a b : Fin (d i)) :
    intertwiner f f' U * f' (piMatrixUnit i a b) =
      f (piMatrixUnit i a) * U i * f' (piMatrixUnit i 0 b) := by
  -- Products of matrix units vanish unless block and index match, so one term of the sum is left.
  simp +contextual [intertwiner, ← map_mul, eq_comm, sum_eq_single i,
    sum_eq_single a, Matrix.mul_assoc, Matrix.sum_mul, ← single_mul_left]

/-- Multiplying `intertwiner f f' U` on the left by the image under `f` of the matrix unit
E^i_{ab} gives the same matrix f(E^i_{a0}) U_i f'(E^i_{0b}). -/
lemma map_piMatrixUnit_mul_intertwiner (U : Fin m → Matrix N n k) (i : Fin m) (a b : Fin (d i)) :
    f (piMatrixUnit i a b) * intertwiner f f' U =
      f (piMatrixUnit i a) * U i * f' (piMatrixUnit i 0 b) := by
  -- Products of matrix units vanish unless block and index match, so one term of the sum is left.
  simp +contextual [intertwiner, ← map_mul, ← (f _).mul_assoc (f _), eq_comm, sum_eq_single i,
    sum_eq_single b, Matrix.mul_assoc, ← single_mul_left, Matrix.mul_sum]

/-- `intertwiner f f' U` intertwines the two actions of the product of matrix algebras. -/
lemma mul_intertwiner (U : Fin m → Matrix N n k) (z : PiMatrix k d) :
    f z * intertwiner f f' U = intertwiner f f' U * f' z := by
  -- Both sides are linear in `z`: expand `z` in the matrix units.
  rw [← (Pi.basis fun i ↦ stdBasis k (Fin (d i)) (Fin (d i))).sum_repr z]
  simp [sum_prod_type, stdBasis_eq_single, intertwiner_mul_map_piMatrixUnit,
    map_piMatrixUnit_mul_intertwiner, sum_sigma, Matrix.sum_mul, Matrix.mul_sum]

/-- Let `f` and `f'` be matrix representations of a product of matrix algebras. The rank of
`f (piMatrixUnit i)` is the multiplicity of the block `i` in `f`. If each block occurs in `f'` at
most as often as in `f`, then there is an intertwiner `P` from `f'` to `f` with a left inverse. -/
lemma exists_piMatrix_retract
    (h_rank : ∀ i : Fin m, (f' (piMatrixUnit i)).rank ≤ (f (piMatrixUnit i)).rank) :
    ∃ (P : Matrix N n k) (Q : Matrix n N k), Q * P = 1 ∧ ∀ z : PiMatrix k d,
      f z * P = P * f' z := by
  -- The inequality of ranks gives matrices `U i`, `U' i` that cut `f' (piMatrixUnit i)` out of
  -- `f (piMatrixUnit i)`. The sums `intertwiner` made of them are `P` and `Q`.
  have exists_retract (i : Fin m) : ∃ (U : Matrix N n k) (U' : Matrix n N k),
      U' * f (piMatrixUnit i) * U = f' (piMatrixUnit i) := exists_mul_mul_eq_of_rank_le (h_rank i)
  choose U U' retract using exists_retract
  have unit_mul (i : Fin m) (a : Fin (d i)) : (piMatrixUnit i a * piMatrixUnit i *
      piMatrixUnit i 0 a : PiMatrix k d) = piMatrixUnit i a a := by simp [← single_mul_left]
  refine ⟨intertwiner f f' U, intertwiner f' f U', ?_, mul_intertwiner f f' U⟩
  calc intertwiner f' f U' * intertwiner f f' U
    _ = ∑ i : Fin m, ∑ a : Fin (d i),
        f' (piMatrixUnit i a) * (U' i * f (piMatrixUnit i) * U i) * f' (piMatrixUnit i 0 a) := by
      simp [intertwiner.eq_1 f', map_piMatrixUnit_mul_intertwiner, Matrix.mul_assoc, Matrix.sum_mul]
    _ = ∑ i : Fin m, ∑ a : Fin (d i), f' (piMatrixUnit i a a) := by
      simp only [retract, ← map_mul, unit_mul]
    _ = 1 := by simp only [← map_sum, sum_piMatrixUnit, map_one]

variable [IsAlgClosed k]

/-! ### The Wedderburn decomposition and its consequences -/

/-- Clifford's theorem for the trace form. Let `k` be algebraically closed of characteristic zero.
If the trace form of `r : G →* GL n k` is non-degenerate and `f : H →* G` has normal range, then
the trace form of `r ∘ f` is non-degenerate. -/
lemma IsTraceNondeg.comp [CharZero k]
    (h : IsTraceNondeg r) (f : H →* G) (h_normal : f.range.Normal) :
    IsTraceNondeg (r.comp f) := by
  -- the span of `r (f H)` is the image of a product of matrix algebras
  obtain ⟨b, d, hd, s, F, -, s_span, hF⟩ := exists_wedderburn _ f h.hasSemiprimeSpan h_normal
  exact of_span_piMatrix F s_span hF

/-- Brauer–Nesbitt in the form used here: over an algebraically closed field `k` of characteristic
`0`, let `r` have non-degenerate trace form, `ρ : G →* B` into a finite-dimensional algebra have
semiprime span, and `φ : B →ₐ[k] Matrix n n k`. If `r` and `φ ∘ ρ` have equal traces, then
`r g * P = P * φ (ρ g)` for one invertible `P`. -/
lemma IsTraceNondeg.exists_conj_of_trace_eq [CharZero k]
    (hr : IsTraceNondeg r) (φ : B →ₐ[k] Matrix n n k)
    (hρ : HasSemiprimeSpan k ρ) (h_trace : ∀ g : G, (r g).val.trace = (φ (ρ g)).trace) :
    ∃ P : GL n k, ∀ g : G, (r g).val * P = P * φ (ρ g) := by
  -- Apply `exists_wedderburn` to the pair `(r, ρ)`. It writes `r = F₁ ∘ s` and `φ ∘ ρ = F₂ ∘ s` for
  -- algebra maps `F₁`, `F₂` of equal trace, and `exists_piMatrix_retract` intertwines these.
  let pair : G →* Matrix n n k × B := ((coeHom (Matrix n n k)).comp r).prod ρ
  have pair_semiprime : HasSemiprimeSpan k pair := by
    rintro ⟨x, y⟩ h_mem h_zero
    obtain ⟨x_mem, y_mem⟩ :
        x ∈ span k (range ((coeHom (Matrix n n k)).comp r)) ∧ y ∈ span k (range ρ) :=
      span_prod_le _ _ (span_mono (range_pair_subset ..) h_mem)
    exact Prod.ext (hr.hasSemiprimeSpan x x_mem fun g ↦ congrArg Prod.fst (h_zero g))
      (hρ y y_mem fun g ↦ congrArg Prod.snd (h_zero g))
  obtain ⟨b, d, _, s, F, -, s_span, hF⟩ :=
    exists_wedderburn pair (.id G) pair_semiprime ⟨by simp⟩
  let F₁ : PiMatrix k d →ₐ[k] Matrix n n k := (AlgHom.fst k (Matrix n n k) B).comp F
  let F₂ : PiMatrix k d →ₐ[k] Matrix n n k := φ.comp ((AlgHom.snd k (Matrix n n k) B).comp F)
  have F₁_s (g : G) : F₁ (s g) = r g := congrArg Prod.fst (hF g)
  have F₂_s (g : G) : F₂ (s g) = φ (ρ g) := congrArg (fun z ↦ φ z.2) (hF g)
  -- The traces agree on the spanning family `s`, hence everywhere; an idempotent has its rank as
  -- trace.
  have trace_eq (y : PiMatrix k d) : (F₁ y).trace = (F₂ y).trace := by
    have h_lin :
        traceLinearMap n k k ∘ₗ F₁.toLinearMap = traceLinearMap n k k ∘ₗ F₂.toLinearMap :=
      LinearMap.ext_on_range s_span fun g ↦ by simp [F₁_s, F₂_s, h_trace]
    simpa using LinearMap.congr_fun h_lin y
  have rank_eq (i : Fin b) : (F₂ (piMatrixUnit i)).rank = (F₁ (piMatrixUnit i)).rank := by
    refine Nat.cast_injective (R := k) ?_
    rw [← trace_eq_rank_of_isIdempotentElem (isIdempotentElem_map_piMatrixUnit F₁ i),
      ← trace_eq_rank_of_isIdempotentElem (isIdempotentElem_map_piMatrixUnit F₂ i), trace_eq]
  obtain ⟨P, Q, QP, hP⟩ := exists_piMatrix_retract F₁ F₂ fun i ↦ (rank_eq i).le
  exact ⟨⟨P, Q, mul_eq_one_comm.1 QP, QP⟩, fun g ↦ by rw [← F₁_s, ← F₂_s, hP]⟩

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
-- module Solutions.GRHReadable.Lib.PadicHodge.Characters
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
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

section LocalTwist

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Period _root_.Multiset

namespace New.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] {E m : Type} [Field E] [Algebra E Ω] [Fintype m] [DecidableEq m]
  {r r' : GalRep ℓ E m} {A : ClosurePlace} {μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}

/-- If `Q (c X)` kills `s` for `r` and `X - c` kills `s` for the character `μ`, then `Q` kills `s`
for the twist `r' = μ • r`. Here `P` kills `s` if `P (r s) = 0` away from `ℓ` and, above `ℓ`, if it
kills `linearFrob` of `s` on the potentially crystalline restriction of `r`. -/
lemma PolyKillsAt.twist {s : Gal(Ω/E)} {Q : (PadicAlgCl ℓ)[X]} {c : PadicAlgCl ℓ}
    (hr : PolyKillsAt r A s (Q.comp (C c * X)))
    (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val)
    (hμ : PolyKillsAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A s (X - C c)) :
    PolyKillsAt r' A s Q := by
  refine ⟨fun hℓ ↦ ?_, fun {L} hs k hk ↦ ?_⟩
  · -- Away from `ℓ`: `μ s = c`, so `r' s = c • r s`.
    have hμ_val : (μ s).val = c := by simpa [funext_iff, algebraMap, sub_eq_zero] using hμ.1 hℓ
    simpa [h_twist, hμ_val, aeval_comp, Algebra.smul_def] using hr.1 hℓ
  · -- Above `ℓ`, `linearFrob` is `c` on the character and respects `twistPairing`, so `linearFrob`
    -- of `r'` is `c` times that of `r`.
    set r₁ : GalRep ℓ E (Fin 1) := (GeneralLinearGroup.scalar (Fin 1)).comp μ
    obtain ⟨pcr_r, kill_r⟩ := hr.2 (hs := hs) hk
    obtain ⟨pcr_μ, kill_μ⟩ := hμ.2 (hs := hs) hk
    have pcr : IsPotentiallyCrystalline (decompRep r' A) := isAdmissible_twist pcr_r h_twist pcr_μ
    let t : decompGroup Gal(Ω/E) A := ⟨s, hs⟩
    have frob_μ : linearFrob (decompRep r₁ A) t k = coeffEnd (PadicAlgCl ℓ) _ c := by
      simpa [sub_eq_zero] using kill_μ
    let B := Lift.baseChangePairing (A := Bmax) (twistPairing ℓ m)
    have B_coef (a : PadicAlgCl ℓ) (x : TensorProduct ℤ_[ℓ] Bmax (m → PadicAlgCl ℓ)) :
        B (coeffEnd (PadicAlgCl ℓ) _ a (1 ⊗ₜ 1)) x = coeffEnd (PadicAlgCl ℓ) _ a x := by
      -- `coeffEnd` is by definition the base change of multiplication by scalars.
      change _ = LinearMap.baseChange Bmax (Algebra.lsmul ℤ_[ℓ] ℤ_[ℓ] (m → PadicAlgCl ℓ) a) x
      simp [B, twistPairing, Lift.baseChangePairing]
    have B_frob : B.compl₁₂ (linearFrob (decompRep r₁ A) t k) (linearFrob (decompRep r A) t k) =
        B.compr₂ (linearFrob (decompRep r' A) t k) :=
      linearFrob_baseChangePairing pcr_r hk pcr_μ _ (twistPairing_decompRep h_twist) pcr
    have frob_twist : linearFrob (decompRep r' A) t k =
        coeffEnd (PadicAlgCl ℓ) _ c * linearFrob (decompRep r A) t k := by
      refine LinearMap.ext fun x ↦ ?_
      have B_one : B (1 ⊗ₜ 1) x = x := by simpa using B_coef 1 x
      -- Evaluate `B_frob` at `(1 ⊗ 1, x)`.
      simpa [frob_μ, B_one, ← B_coef] using (LinearMap.congr_fun₂ B_frob (1 ⊗ₜ 1) x).symm
    -- `linearFrob` commutes with the coefficients, so the factor `c` moves into the polynomial.
    exact ⟨pcr, by rwa [frob_twist, ← eval₂_comp_C_mul_X (commute_coeffEnd_linearFrob pcr_r hk)]⟩

variable [PadicIso ℓ]

/-- Let `r' = μ • r` be the twist of `r` by a character `μ`, read as a representation by `1 × 1`
matrices. At the place `A`: (a), (b) if `r` and `μ` are of finite type (trivial on inertia near 1 if
ℓ is a unit at A, else potentially crystalline), or unramified (crystalline above `ℓ`), so is `r'`;
(c) if the jumps of `r` stand in the relation `R` to a family `J` of multisets (for each integer v,
`R` holds between the multiplicity of v in `J` and its multiplicity as a jump), and `μ` has the
single jump `u τ` at each `τ`, then the jumps of `r'` stand in the relation `R` to `J` shifted by
`u`; (d) if `Q (c X)` kills `s` for `r` and `X - c` kills `s` for `μ`, then `Q` kills `s` for `r'`.
The clauses are `IsFiniteTypeAt.twist`, `IsGoodAt.twist`, `JumpsRelAt.twist` and
`PolyKillsAt.twist`.

The compatibility of Weil–Deligne representations and Hodge–Tate weights with tensor products, in
the case of twists by a character. -/
lemma localConditions_twist (A : ClosurePlace)
    (h_twist : ∀ g : Gal(Ω/E), (r' g).val = (μ g).val • (r g).val) :
    (IsFiniteTypeAt r A → IsFiniteTypeAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A →
      IsFiniteTypeAt r' A) ∧
    (IsGoodAt r A → IsGoodAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A → IsGoodAt r' A) ∧
    (∀ {R : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ} {u : (E →+* ℂ) → ℤ},
      JumpsRelAt r A R J →
      HasJumpsAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A (fun τ : E →+* ℂ ↦ {u τ}) →
      JumpsRelAt r' A R fun τ : E →+* ℂ ↦ (J τ).map fun v : ℤ ↦ v + u τ) ∧
    ∀ {s : Gal(Ω/E)} {Q : (PadicAlgCl ℓ)[X]} {c : PadicAlgCl ℓ},
      PolyKillsAt r A s (Q.comp (C c * X)) →
      PolyKillsAt ((GeneralLinearGroup.scalar (Fin 1)).comp μ) A s (X - C c) →
      PolyKillsAt r' A s Q :=
  ⟨fun hr hμ ↦ hr.twist h_twist hμ, fun hr hμ ↦ hr.twist h_twist hμ,
    fun hr hμ ↦ hr.twist h_twist hμ, fun hr hμ ↦ hr.twist h_twist hμ⟩

end New.GaloisRep

end LocalTwist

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

namespace New.Period

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Filter _root_.GRHReadable.Function _root_.Function _root_.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Module _root_.Multiplicative _root_.GRHReadable.Ideal _root_.Ideal _root_.Topology _root_.IsScalarTower _root_.GRHReadable.Subgroup _root_.Subgroup _root_.LinearMap _root_.IsAdicComplete _root_.GRHReadable.New.Selmer _root_.PadicComplex

variable {p : ℕ} [ThePrime p] {Γ T : Type*} [Group Γ] [CommRing T]
  [Algebra ℤ_[p] T] [𝒥 : OverGp Γ p] {ν : Γ →* (PadicAlgCl p)ˣ}

attribute [local instance] SMulCommClass.symm

variable [Algebra (PadicAlgCl p) T] [IsScalarTower ℤ_[p] (PadicAlgCl p) T]

omit [Algebra ℤ_[p] T] [IsScalarTower ℤ_[p] (PadicAlgCl p) T] in
/-- Let `ρ` act on the `ℚ̄_p`-algebra `T` by the scalars `ν g`, and let `y` be a unit of
`A_inf ⊗ O` that `toGp g` multiplies by `ν g⁻¹` for `g` near `1`. Then `ρ` has the jumps of the
trivial representation on `T`. -/
lemma jump_eq_jump_one_of_period {ρ : Γ →* End (PadicAlgCl p) T}
    (hρ : ∀ (g : Γ) (x : T), ρ g x = (ν g).val • x) {O : CoeffRing p}
    {y : Ainf ⊗[ℤ_[p]] O.val} (hy : IsUnit y)
    (h_near : ∀ᶠ g : Γ in nearOne Γ,
      ∃ o : O.val, toGp g • y = 1 ⊗ₜ o * y ∧ o.val = (ν g⁻¹).val) :
    jump ρ = jump (1 : Γ →* End (PadicAlgCl p) T) := by
  -- The image of `y` under `θ ⊗ γ` is a period of weight `0` for `ν⁻¹`, and a twist by a
  -- character with such a period keeps the jumps (`jump_twist_of_period`).
  ext γ u
  let Θ : Ainf ⊗[ℤ_[p]] O.val →ₐ[ℤ_[p]] ℂ_[p] :=
    productMap ((thetaBPlus.restrictScalars _).comp (toAlgHom _ Ainf _)) (γ.comp O.val.val)
  obtain ⟨S, hS⟩ := y.exists_finset
  obtain ⟨s, hs⟩ := exists_gp_eq_algHom γ
  -- `g` near `1` fixes the conjugates by `s` of the coefficients of `y`, so `Θ` commutes with
  -- `g` on `y`
  have h_coef : ∀ᶠ g : Γ in nearOne Γ, ∀ i ∈ S, toGp g (s i.2) = s i.2 :=
    S.eventually_all.2 fun i _ ↦ eventually_nearOne_apply_eq Γ (s i.2)
  have h_period : ∀ᶠ g : Γ in nearOne Γ,
      γ (ν g⁻¹).val * Θ y = (χ g ^ (-0 : ℤ)).val • toGp g • Θ y := by
    filter_upwards [h_near, h_coef] with g ⟨o, h_line, ho⟩ h_fix
    simpa +contextual [Θ, hS, hs, ho, h_fix, Finset.smul_sum, smul_tmul'] using
      (congrArg Θ h_line).symm
  simpa using (jump_twist_of_period _ (hy.map Θ).ne_zero h_period (by simp [hρ])).symm

end New.Period

/-!
## Local conditions for characters and for avatars with vanishing type

The local conditions `New.GaloisRep.IsFiniteTypeAt`, `New.GaloisRep.IsGoodAt`,
`New.GaloisRep.HasJumpsAt` and `New.GaloisRep.PolyKillsAt` for characters, at a valuation subring A
of Ω over a place w of E.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Limit.CrystallineLimit
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period.nsmulRange end GRHReadable.New.Period.nsmulRange
namespace GRHReadable.Set end GRHReadable.Set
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

section CrystallineLimit

namespace New.Period

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Matrix _root_.Matrix _root_.MonoidAlgebra _root_.Submodule _root_.MonoidAlgebra.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.Algebra _root_.TensorProduct.Algebra _root_.Module _root_.Matrix.Module _root_.GRHReadable.New.Lift _root_.GRHReadable.New.Period.nsmulRange _root_.NeZero _root_.ContinuousMap _root_.GRHReadable.Set _root_.Set _root_.Metric _root_.IsLocalRing _root_.Module.IsLocalRing _root_.PadicInt _root_.WittVector

variable {p : ℕ} [ThePrime p]
  {G Δ κ I : Type} [Group G] [Group Δ] [OverGp Δ p] [TopologicalSpace G] [CompactSpace G]
  {ι : I → Type} [∀ η, Finite (ι η)]
  (w : Δ →* ℤ_[p][G]) (σ : PadicRep G p) {R : PadicRep G p}

/-- Let `R` be a continuous matrix representation of the compact group `G` whose trace form is
non-degenerate. Let `T` be a finite free `ℤ_p`-algebra, a quotient `q` of `ℤ_p[G]` whose kernel
contains that of `groupRingHom R`, and let `u` map `T` to matrices with `u ∘ q = groupRingHom R`.
Traces define the `p`-adic topology on `T`: for every `k` there is `ε > 0` such that `t ∈ p ^ k T`
as soon as the traces of all `u t * R g` have norm at most `ε`. -/
lemma exists_pos_mem_pow_of_norm_trace_le (hR : Continuous R.rep) (hR_nondeg : IsTraceNondeg R.rep)
    {T : Type*} [Ring T] [Algebra ℤ_[p] T] [Free ℤ_[p] T] [Module.Finite ℤ_[p] T]
    {q : ℤ_[p][G] →ₐ[ℤ_[p]] T} {u : T →ₐ[ℤ_[p]] Matrix R.Index R.Index (PadicAlgCl p)}
    (hq : (⇑q).Surjective) (hu : ∀ y : ℤ_[p][G], u (q y) = groupRingHom R y)
    (hq_ker : ∀ y : ℤ_[p][G], groupRingHom R y = 0 → q y = 0) (k : ℕ) :
    ∃ ε > (0 : ℝ), ∀ t : T, (∀ g : G, ‖(u t * R.rep g).trace‖ ≤ ε) → t ∈ nsmulRange (p ^ k) T := by
  -- In coordinates `F`, `t ↦ (g ↦ trace (u t * R g))` is a continuous map `Φ` from a compact space
  -- to `C(G, Q̄_p)`, hence closed, and only `0` is sent to `0`.
  let F : T ≃ₗ[ℤ_[p]] Fin (finrank ℤ_[p] T) → ℤ_[p] := (finBasis ℤ_[p] T).equivFun
  have h_cont : Continuous fun x : (Fin (finrank ℤ_[p] T) → ℤ_[p]) × G ↦
      (u (F.symm x.fst) * R.rep x.snd).trace :=
    ((u.toLinearMap ∘ₗ F.symm.toLinearMap).continuous_on_pi.fst'.mul
      (Units.continuous_val.comp hR).snd').matrix_trace
  let Φ : C(Fin (finrank ℤ_[p] T) → ℤ_[p], C(G, PadicAlgCl p)) := curry ⟨_, h_cont⟩
  have hΦ (t : T) (g : G) : Φ (F t) g = (u t * R.rep g).trace :=
    congrArg (fun s ↦ (u s * R.rep g).trace) (F.symm_apply_apply t)
  have hfibre (t : T) (ht : Φ (F t) = 0) : t = 0 := by
    obtain ⟨z, rfl⟩ := hq t
    have h_trace_zero (g : G) : (groupRingHom R z * R.rep g).trace = 0 := by
      simp [← hu, ← hΦ, ht]
    refine hq_ker _ (hR_nondeg _ (span_subset_span ℤ_[p] _ _ ?_) h_trace_zero)
    simp [Finsupp.mem_span_range_iff_exists_finsupp, lift_apply]
  -- So the open set of points whose coordinates all lie in `p ^ k ℤ_p` is a neighbourhood of the
  -- fibre, and it contains the preimage of a ball.
  have hnear : ∀ᶠ φ : C(G, PadicAlgCl p) in nhds 0,
      ∀ x ∈ Φ ⁻¹' {φ}, ∀ i ∈ Set.univ, x i ∈ maximalIdeal ℤ_[p] ^ k := by
    refine Φ.continuous.isClosedMap.eventually_nhds_fiber 0 (F.surjective.forall.mpr fun t ht ↦ ?_)
    refine (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_maximalIdeal_pow _ k).mem_nhds ?_
    simp [hfibre t ht]
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnear
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have h_ball : Φ (F t) ∈ closedBall 0 ε := by simpa [hΦ, norm_le_of_nonempty] using ht
  have hcoord (i : Fin (finrank ℤ_[p] T)) : F t i ∈ Ideal.span {(p : ℤ_[p])} ^ k := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    exact hball h_ball (F t) rfl i (Set.mem_univ i)
  rw [← (finBasis ℤ_[p] T).sum_equivFun t]
  exact mem_span_pow_smul_top_iff.mp (sum_mem fun i _ ↦ smul_mem_smul (hcoord i) Submodule.mem_top)

/-- Let `c` be a chart (a Λ-algebra map Λ[[X]] → `A_inf`, Λ = `WittFq c.f`, sending X to z = [ϖ^♭])
for `Δ`: every g in Gal(Q̄_p/Q_p) fixing Λ pointwise and fixing θ(z) lies in the image of `Δ`. Let
`A = Amax` and `W = WittFq c.f`, with an algebra map `W → A` that agrees with `W → Ainf` after both
are mapped to `Bmax` (`halg`), and let `T` be flat over `ℤ_p` with a representation `ρ` of `Δ`.
Finitely many elements of `A ⊗ T` fixed by `Δ` that are linearly independent over `W` stay so over
`A`. -/
lemma linearIndependent_of_mem_fixedPeriods {c : Chart} (hc : c.IsChartOf (Γ := Δ) OverGp.toGp)
    [Algebra (WittFq c.f) Amax]
    (halg : ∀ a : WittFq c.f, algebraMap Amax Bmax (algebraMap (WittFq c.f) Amax a) =
      algebraMap Ainf Bmax (algebraMap (WittFq c.f) Ainf a))
    {T : Type} [AddCommGroup T] [Module ℤ_[p] T] [Flat ℤ_[p] T] {ρ : Representation ℤ_[p] Δ T}
    {n : Type} [Fintype n] {y : n → Amax ⊗[ℤ_[p]] T} (hy : ∀ i : n, y i ∈ fixedPeriods ρ Amax ⊤)
    (hy_indep : LinearIndependent (WittFq c.f) y) :
    LinearIndependent Amax y := by
  -- It suffices to show independence over `B = Bmax` of the images in `B ⊗ T`.
  suffices hB : LinearIndependent Bmax (periodTensorMap Amax Bmax LinearMap.id ∘ y) by
    -- `Amax → Bmax` is injective, so independence over `Bmax` restricts to `Amax`.
    have h_inj_smul : Function.Injective fun r : Amax ↦ r • (1 : Bmax) := by
      simpa [Algebra.smul_def] using! injective_BPlus_Bmax.comp injective_Amax_BPlus
    exact .of_comp (periodTensorMap Amax Bmax .id) (hB.restrict_scalars h_inj_smul)
  -- The identity of `T` commutes with `ρ`, so the images of the `y i` stay fixed.
  have hfix (i : n) : (periodTensorMap Amax Bmax LinearMap.id ∘ y) i ∈ fixedPeriods ρ Bmax ⊤ :=
    fixedPeriods.periodTensorMap_mem (by simp) (hy i)
  let φ : (n →₀ Bmax) →ₗ[Bmax] Bmax ⊗[ℤ_[p]] T :=
    Finsupp.linearCombination Bmax (periodTensorMap Amax Bmax .id ∘ y)
  -- The relations are saturated: if a nonzero multiple of a vector is a relation, so is the vector.
  have h_sat : ∀ b ≠ (0 : Bmax), ∀ v : n →₀ Bmax, b • v ∈ ker φ → v ∈ ker φ := by
    simp +contextual
  -- The relations over `B` form a saturated stable submodule, so invariant relations span it:
  -- it is enough that these vanish.
  refine ker_eq_bot.mp (bot_unique
    (le_of_fixed_mem_of_saturated (Γ := Δ) le_top h_sat (fun a ha g ↦ ?_) fun a ha hinv ↦ ?_))
  · -- The relations are stable under `Δ`, as the `y i` are fixed.
    show toGp g • a ∈ ker φ
    rw [mem_ker, ← eventually_tensorAction_eq hfix a g, mem_ker.mp ha, map_zero]
  -- The coefficients of an invariant relation lie in `W[1/p]`.
  have hcoef (t : n) : ∃ (m : ℕ) (b : WittFq c.f),
      p ^ m * a t = algebraMap Amax Bmax (algebraMap (WittFq c.f) Amax b) := by
    have h_fixed_t (g : Δ) : (1 : Bmax) * toGp g • a t = toGp g • (1 : Bmax) * a t := by
      simpa using DFunLike.congr_fun (hinv g) t
    simpa [halg] using exists_pow_mul_eq_wittFq_mul_of_isChartOf hc one_ne_zero h_fixed_t
  choose m b hb using hcoef
  -- Clearing denominators gives a relation over `W`, which is trivial.
  have hrel : ∑ t : n, (p ^ (univ.sup m - m t) • b t) • y t = 0 := by
    -- the image of this sum in `B ⊗ T` is `p ^ M • φ a = 0`, with `M` the largest exponent
    have h_image : periodTensorMap Amax Bmax .id
        (∑ t : n, (p ^ (univ.sup m - m t) • b t) • y t) = p ^ univ.sup m • φ a := by
      simp [φ, ← algebraMap_smul (R := Amax) Bmax, ← hb, le_sup, smul_sum,
        ← algebraMap_smul (R := WittFq c.f) Amax, ← smul_assoc, ← pow_add, Finsupp.sum_fintype,
        ← mul_assoc, Finsupp.linearCombination]
    exact periodTensorMap_injective (by rw [h_image, mem_ker.mp ha, smul_zero, map_zero])
  have hb₀ (t : n) : b t = 0 := by
    simpa [WittVector.p_nonzero] using Fintype.linearIndependent_iff.mp hy_indep _ hrel t
  ext t
  have hp : (p : Bmax) ≠ 0 := (NeZero.of_faithfulSMul ℚ_[p] Bmax p).out
  simpa [hp, hb₀] using hb t

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `A = Amax`, and let `W = WittFq c.f` be the coefficient ring of a chart `c` for `Δ`, with
an algebra map `W → A` that agrees with `W → Ainf` after both are mapped to `Bmax` (`halg`). Let
`T` be finite free over `ℤ_p` with a representation `ρ` of `Δ`. A `W`-submodule `D` of invariant
elements of `A ⊗ T` is finite free, and `A ⊗_W D → A ⊗ T` is injective. -/
lemma finite_free_of_fixed_periods {c : Chart} (hc : c.IsChartOf (Γ := Δ) OverGp.toGp)
    [Algebra (WittFq c.f) Amax]
    (halg : ∀ a : WittFq c.f, algebraMap Amax Bmax (algebraMap (WittFq c.f) Amax a) =
      algebraMap Ainf Bmax (algebraMap (WittFq c.f) Ainf a)) {T : Type} [AddCommGroup T]
    [Module ℤ_[p] T] [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] {ρ : Representation ℤ_[p] Δ T}
    {D : Submodule (WittFq c.f) (Amax ⊗[ℤ_[p]] T)} (hD : ∀ y ∈ D, y ∈ fixedPeriods ρ Amax ⊤) :
    (⇑(D.subtype.liftBaseChange Amax)).Injective ∧
      Free (WittFq c.f) D ∧ Module.Finite (WittFq c.f) D := by
  have : HasUniqueDiv (Amax ⊗[ℤ_[p]] T) := .of_isTorsionFree Amax _
  have hindep {n : Type} [Fintype n] {y : n → D} (hy : LinearIndependent (WittFq c.f) y) :
      LinearIndependent Amax fun i : n ↦ (y i).val :=
    linearIndependent_of_mem_fixedPeriods hc halg (fun i ↦ hD _ (y i).prop)
      (hy.map' _ D.ker_subtype)
  -- `D` is `p`-adically separated and `p`-torsion free, of rank at most the rank of `A ⊗ T`.
  have hsep : IsHausdorff (Ideal.span {(p : WittFq c.f)}) D :=
    isHausdorff_of_injective_pi _
      (.restrictScalars _ (finBasis Amax _).equivFun.toLinearMap ∘ₗ D.subtype)
      ((finBasis Amax _).equivFun.injective.comp D.injective_subtype)
  have hrank : Module.rank (WittFq c.f) D ≤ finrank Amax (Amax ⊗[ℤ_[p]] T) :=
    rank_le fun s hs ↦ by simpa using (hindep hs).fintype_card_le_finrank
  -- So it is finite free by `free_finite_of_rank_le` (a criterion over a ring complete for a
  -- maximal ideal with two generators), with the ideal `(p)` written as `(0, p)`.
  have : (Ideal.span {(p : WittFq c.f)}).IsMaximal :=
    (isMaximal_iff _).mpr (irreducible p).maximalIdeal_eq.symm
  obtain ⟨hfree, hfinite⟩ : Free (WittFq c.f) D ∧ Module.Finite (WittFq c.f) D :=
    free_finite_of_rank_le span_insert_zero.symm hsep (by simp [ne, Nat.cast_smul_eq_nsmul]) _ hrank
      (by simp)
  -- A basis of `D` stays independent over `A`.
  refine ⟨injective_of_linearIndependent ((finBasis ..).baseChange _).span_eq ?_, hfree, hfinite⟩
  simpa [Function.comp_def] using hindep (finBasis ..).linearIndependent

/-- Passage to the limit. Let `A = Amax` be an algebra over a `p`-adically complete ring `Λ` with
`(p)` maximal. Let `Q : M → N` and `Q' k : M → N' k` be `A`-linear, with `Q` zero modulo `p ^ k` on
the kernel of `Q' k`, and let `D ⊆ N`, `D' k ⊆ N' k` be `Λ`-submodules (`N` finite free over `A`,
`D` finite free over `Λ` and `p`-saturated, `A ⊗_Λ D' k → N' k` injective) such that the preimages
`Q' k ⁻¹' D' k` decrease and `D` holds the limits of their images. If `x` lies in the `A`-span of
every preimage, then `Q x` lies in the `A`-span of `D`. -/
lemma mem_span_of_forall_mem_span_preimage {Λ : Type} [CommRing Λ] [Algebra Λ Amax]
    [(Ideal.span {(p : Λ)}).IsMaximal] [IsAdicComplete (Ideal.span {(p : Λ)}) Λ] {M N : Type}
    {N' : ℕ → Type} [AddCommGroup M] [Module Amax M] [Module Λ M] [IsScalarTower Λ Amax M]
    [AddCommGroup N] [Module Amax N] [Module Λ N] [IsScalarTower Λ Amax N] [Free Amax N]
    [Module.Finite Amax N] [∀ k : ℕ, AddCommGroup (N' k)] [∀ k : ℕ, Module Amax (N' k)]
    [∀ k : ℕ, Module Λ (N' k)] [∀ k : ℕ, IsScalarTower Λ Amax (N' k)] {Q : M →ₗ[Amax] N}
    {Q' : ∀ k : ℕ, M →ₗ[Amax] N' k} {D : Submodule Λ N} [Free Λ D] [Module.Finite Λ D]
    {D' : ∀ k : ℕ, Submodule Λ (N' k)}
    (hker : ∀ (k : ℕ) (v : M), Q' k v = 0 → Q v ∈ nsmulRange (p ^ k) N)
    (hinj : ∀ k : ℕ, (⇑((D' k).subtype.liftBaseChange Amax)).Injective)
    (hanti : ∀ (k m : ℕ) (v : M), k ≤ m → Q' m v ∈ D' m → Q' k v ∈ D' k)
    (hclosed : ∀ z : N, (∀ k : ℕ, ∃ v : M, Q' k v ∈ D' k ∧ Q v - z ∈ nsmulRange (p ^ k) N) → z ∈ D)
    (hsat : ∀ (k : ℕ) (v : N), p ^ k • v ∈ D → v ∈ D) {x : M}
    (hx : ∀ k : ℕ, x ∈ span Amax (Q' k ⁻¹' D' k)) : Q x ∈ span Amax (D : Set N) := by
  classical
  -- Write `x = ∑ i, b k i • y k i` with `Q' k (y k i) ∈ D' k`. `U s k` is this sum with each
  -- `b k i` replaced by its `s`-th coordinate in a topological basis `c` of `A` over `Λ`.
  choose n b y hy using fun k ↦ mem_span_set'.mp (hx k)
  obtain ⟨c⟩ : Nonempty (AdicBasis (Ideal.span {(p : Λ)}) Amax) := Amax.nonempty_adicBasis Λ rfl
  let U (s : c.Index) (k : ℕ) : M := ∑ i, c.coord s (b k i) • (y k i).val
  have hU (s : c.Index) (k : ℕ) : Q' k (U s k) ∈ D' k := by
    simpa [U] using sum_mem fun i _ ↦ (D' k).smul_mem (c.coord s (b k i)) (y k i).prop
  -- For `k ≤ m` both sums give elements of `A ⊗_Λ D' k` with image `Q' k x`; by injectivity they
  -- agree, and so do their coordinates.
  have hU_compat (s : c.Index) {k m : ℕ} (hkm : k ≤ m) : Q' k (U s k - U s m) = 0 := by
    let v (m : ℕ) (hkm : k ≤ m) : Amax ⊗[Λ] D' k :=
      ∑ i, b m i ⊗ₜ[Λ] (⟨_, hanti k m _ hkm (y m i).prop⟩ : D' k)
    have hv : v k le_rfl = v m hkm := hinj k (by simpa [v, ← hy m] using congrArg (Q' k) (hy k))
    -- Apply the `s`-th coordinate to both sides of `hv`.
    simpa [U, v, sub_eq_zero] using
      congrArg (fun t ↦ (lift (lsmul Λ (D' k) ∘ₗ c.coord s) t).val) hv
  -- So `Q (U s k)` converges to some `z s`, which lies in `D`.
  choose z hz using fun s ↦ exists_forall_sub_mem_nsmulRange_of_sub_mem (s := fun k ↦ Q (U s k))
    fun hkm ↦ by simpa using hker _ _ (hU_compat s hkm)
  lift z to c.Index → D using fun s ↦ hclosed _ fun k ↦ ⟨U s k, hU s k, hz s k⟩
  -- Outside `S k` the coordinates of the `b k i` are divisible by `p ^ k`, hence so is `z s`, also
  -- in `D` because `D` is saturated.
  obtain ⟨S, hS_mono, hS, hcoord⟩ := exists_monotone_coord_support c b
  have hz_small (k : ℕ) (s : c.Index) (hs : s ∉ S k) : z s ∈ nsmulRange (p ^ k) D := by
    have hU_small : U s k ∈ nsmulRange (p ^ k) M :=
      sum_mem fun i _ ↦ mem_span_pow_smul_top_iff.mp (smul_mem_smul (hcoord k i s hs) mem_top)
    obtain ⟨v, hv : p ^ k • v = (z s : N)⟩ : (z s).val ∈ nsmulRange (p ^ k) N := by
      simpa using sub_mem (nsmulRange.map_mem Q hU_small) (hz s k)
    exact ⟨⟨v, hsat k v (by simp [hv])⟩, Subtype.ext hv⟩
  -- So the partial sums of `∑ s, c.b s ⊗ z s` form a Cauchy sequence: the terms added between
  -- `S k` and `S m` lie in `p ^ k (A ⊗_Λ D)`.
  have h_cauchy {k m : ℕ} (hkm : k ≤ m) : ∑ s ∈ S k, c.b s ⊗ₜ[Λ] z s - ∑ s ∈ S m, c.b s ⊗ₜ[Λ] z s ∈
      nsmulRange (p ^ k) (Amax ⊗[Λ] ↥D) := by
    rw [sub_mem_comm_iff, ← sum_sdiff_eq_sub (hS_mono hkm)]
    exact sum_mem fun s hs ↦
      nsmulRange.map_mem (mk Λ Amax _ _) (hz_small k s (Finset.mem_sdiff.mp hs).right)
  -- It converges to some `ω` in `A ⊗_Λ D`.
  obtain ⟨ω, hω⟩ : ∃ ω, ∀ k, ∑ s ∈ S k, c.b s ⊗ₜ[Λ] z s - ω ∈ nsmulRange (p ^ k) (Amax ⊗[Λ] ↥D) :=
    exists_forall_sub_mem_nsmulRange_of_sub_mem h_cauchy
  -- Modulo `p ^ k` the image of `ω` is `∑ s ∈ S k, c.b s • z s ≡ ∑ s ∈ S k, c.b s • Q (U s k)`,
  -- which is `∑ i, (∑ s ∈ S k, c.coord s (b k i) • c.b s) • Q (y k i) ≡ Q x`.
  suffices hω_eq : Q x = D.subtype.liftBaseChange Amax ω by
    simpa using (D.subtype.range_liftBaseChange Amax).le ⟨ω, hω_eq.symm⟩
  refine eq_of_sub_eq_zero (eq_zero_of_forall_mem_nsmulRange fun k ↦ ?_)
  have hb_close : ∑ i, (b k i - ∑ s ∈ S k, c.coord s (b k i) • c.b s) • Q (y k i) ∈
      nsmulRange (p ^ k) N :=
    sum_mem fun i _ ↦
      nsmulRange.map_mem (toSpanSingleton _ _ (Q (y k i))) (mem_span_pow_smul_top_iff.mp (hS k i))
  have hz_close : ∑ s ∈ S k, c.b s • (Q (U s k) - z s) ∈ nsmulRange (p ^ k) N :=
    sum_mem fun s _ ↦ nsmulRange.map_mem (lsmul _ _ (c.b s)) (hz s k)
  have hω_close :
      D.subtype.liftBaseChange Amax (∑ s ∈ S k, c.b s ⊗ₜ[Λ] z s - ω) ∈ nsmulRange (p ^ k) N :=
    nsmulRange.map_mem _ (hω k)
  -- The sum of these three differences telescopes to `Q x` minus the image of `ω`.
  simpa [U, ← hy k, sub_smul, sum_smul, smul_sum, smul_sub, univ.sum_comm, smul_comm (c.b _)] using
    add_mem (add_mem hb_close hz_close) hω_close

omit [TopologicalSpace G] [CompactSpace G] [∀ η : I, Finite (ι η)] in
/-- The kernel step of `isCrystalline_of_trace_limit`, for `R: PadicRep G p` (any group `G`) and
families `X η` (`η: I`) indexed by `ι η`; `groupRingHom` extends a representation linearly to
`ℤ_p[G]`. Let `u (q y)` extend `R` (`hu`), let traces of `R` bound `p`-divisibility in `T`
(`htrace`), let the trace of `R` be small on the common kernel of each family `X (η k)` (`hη`), and
let each surjection `π k` have as kernel the common kernel of the `X (η l)`, `l ≤ k` (`hπ_ker`).
Then over `Amax` an element killed by `π k` is sent by `q` into `p ^ k (Amax ⊗ T)` and killed by
every `π l`, `l ≤ k`. -/
lemma baseChange_mem_nsmulRange_and_eq_zero_of_eq_zero {T : AlgCat ℤ_[p]}
    {q : ℤ_[p][G] →ₐ[ℤ_[p]] T} {u : T →ₐ[ℤ_[p]] Matrix R.Index R.Index (PadicAlgCl p)}
    (hu : ∀ y : ℤ_[p][G], u (q y) = groupRingHom R y) {ε : ℕ → ℝ}
    (htrace : ∀ (k : ℕ) (t : T),
      (∀ g : G, ‖(u t * R.rep g).trace‖ ≤ ε k) → t ∈ nsmulRange (p ^ k) T)
    {X : ∀ η : I, ι η → PadicRep G p} {η : ℕ → I}
    (hη : ∀ (k : ℕ) (y : ℤ_[p][G]),
      (∀ x : ι (η k), groupRingHom (X (η k) x) y = 0) → ‖(groupRingHom R y).trace‖ ≤ ε k)
    {T' : ℕ → AlgCat ℤ_[p]} {π : ∀ k : ℕ, ℤ_[p][G] →ₐ[ℤ_[p]] T' k}
    (hπ : ∀ k : ℕ, Function.Surjective (π k))
    (hπ_ker : ∀ (k : ℕ) (y : ℤ_[p][G]), π k y = 0 ↔
      ∀ s : Σ l : Set.Iic k, ι (η l.val), groupRingHom (X (η s.fst.val) s.snd) y = 0)
    {k : ℕ} {v : Amax ⊗[ℤ_[p]] ℤ_[p][G]} (hv : (π k).toLinearMap.baseChange Amax v = 0) :
    q.toLinearMap.baseChange Amax v ∈ nsmulRange (p ^ k) (Amax ⊗[ℤ_[p]] T) ∧
      ∀ l ≤ k, (π l).toLinearMap.baseChange Amax v = 0 := by
  -- First for `z` in `ℤ_p[G]`: the traces of `R` on `z` are small, and `z` lies in the kernel of
  -- `π l` for every `l ≤ k`.
  have hker_π (z : ℤ_[p][G]) (hz : π k z = 0) :
      q z ∈ nsmulRange (p ^ k) T ∧ ∀ l ≤ k, π l z = 0 := by
    have hX₀ (l : ℕ) (hl : l ≤ k) (x : ι (η l)) : groupRingHom (X (η l) x) z = 0 :=
      (hπ_ker k z).mp hz ⟨⟨l, hl⟩, x⟩
    refine ⟨htrace k _ fun g ↦ ?_, fun l hl ↦ (hπ_ker l z).mpr fun s ↦ ?_⟩
    · simpa [hu] using hη k (z * .single g 1) (by simp [hX₀ k le_rfl])
    · exact hX₀ _ (s.fst.prop.trans hl) _
  -- Then after base change: `v` is a sum of elements `a ⊗ z` with `π k z = 0`.
  obtain ⟨v, rfl⟩ : v ∈ Set.range (lTensor Amax (ker (π k).toLinearMap).subtype) :=
    (lTensor_exact Amax (exact_subtype_ker_map (π k).toLinearMap) (hπ k) v).mp hv
  clear hv
  induction v with
  | tmul a z =>
    exact (hker_π z z.prop).imp (nsmulRange.map_mem (mk ℤ_[p] Amax T a)) (by simp +contextual)
  | add x y hx hy =>
    exact ⟨by simpa using add_mem hx.1 hy.1, fun l hl ↦ by simp [hx.2 l hl, hy.2 l hl]⟩

end New.Period

end CrystallineLimit
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Limit.TraceLimit
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
namespace GRHReadable.New.Period.hodgeTateMaps end GRHReadable.New.Period.hodgeTateMaps
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hodge–Tate jumps with bounded denominators and local conditions at limits of traces

The multiplicities of Hodge–Tate jumps can be read from traces with uniformly bounded denominators,
which lets jumps pass to `p`-adic limits of representations. These bounded denominators are used to
prove `New.GaloisRep.local_clauses_of_trace_limit`.

## Overview of this theory

One period ring `B = New.Period.Bmax` defines crystalline and potentially crystalline
representations `T` of a group `Γ` mapping to `G_p = Gal(ℚ̄_p/ℚ_p)`, such as `G_K` with `K/ℚ_p`
finite. This ring is Colmez's `B_max`, not Fontaine's `B_cris`, and their comparison is not
formalised. `B` also gives a linear Frobenius and the crystalline cocycles `Z_f(T)`. The Hodge–Tate
jumps of `T` form a multiset of integers, defined via `ℂ_p ⊗ T`.

* `New.Period.ax_mem_closure_fixedField`, `New.Period.tate_eq_zero_of_cyclotomicGp_twist`: for a
  subgroup `J` of `G_p`, `ℂ_p^J` lies in the closure of `ℚ̄_p^J`. An element of `ℂ_p(i)`, `i ≠ 0`,
  fixed by an open subgroup is `0`.
* `New.Period.IsAdmissible.of_jointly_injective`: being crystalline, or potentially crystalline,
  passes to subrepresentations of finite direct sums.
* `New.Period.crysCocycles.finrank_eq`: let `T` be a potentially crystalline `ℤ_p`-lattice with
  jumps `J`. Then `Z_f(T)` is finitely generated of rank `rk T + n · #(negative jumps)`, where `n`
  is the index of the image of `Γ` in `G_p`.
* `New.GaloisRep.local_clauses_of_trace_limit`: let `r` be a continuous Galois representation with
  non-degenerate trace form. Let its trace be a uniform limit of linear combinations of traces of
  continuous representations unramified or crystalline at a place `A`. Require finitely many
  approximations, or the same jumps for all terms. Then `r` is unramified or crystalline at `A`. Its
  jumps follow if their multiplicities are compatible with the limit. A polynomial killing an
  element `s` at `A` passes to `r`, given bounded degrees and convergence weighted by each
  coefficient.

The development proves only the parts of the standard theory that it uses: of the Ax–Sen–Tate
theorem only Ax's weaker form, and of Tate's theorem only the statement on `H⁰`. The notions below
take the place of Fontaine's admissible representations, of the Weil–Deligne representation and of
the Bloch–Kato rank formula. For local–global compatibility of automorphic Galois representations,
only the passage to limits is proved, with `r` given. Crystalline means that the invariants span
`B ⊗ T`.

In place of the Weil–Deligne representation stands `New.Period.linearFrob`. For `s ∈ Γ` and `m ∈ ℕ`,
it is a chosen `B`-linear endomorphism of `B ⊗ T`. It agrees with `φ^m s ⊗ s` on `D_pcris(T)` when
one exists, where `φ` is the Frobenius of `B`. In place of `H¹_f` stands the rank of `Z_f(T)`.

Organisation of `Lib.PadicHodge`. (1) `PeriodRings`: Ax's theorem, `A_inf`, Fontaine's map `θ`,
`B`, the period `t` of `ℤ_p(1)`, `B_dR`. (2) `TateSen`: Tate's theorem, invariants of `B_dR`.
(3) `Crystalline`: `Basic` (definitions, twists), `HodgeTateJumps`, `Regularity` (regularity of
`B`, using `Kisin`). (4) `BlochKato`: the rank, by the fundamental exact sequence; duality is in
`Lib.ClassField.LocalDuality.CrystallineDuality`. (5) `Limit`: the trace-limit theorem.

## Main definitions and results

* `New.Period.exists_uniform_trace_sum_eq_jump`: the multiplicity of one jump is `t` times a sum of
  traces with coefficients of norm at most `1`, where `t` is the same for every crystalline lattice
  with jumps in `[0, n]` and depends only on `Γ`, `n` and the jump.

Notions from other files:
* `New.GaloisRep.HasJumpsAt`: For each local datum at `A` with embedding `e` and each `g` in
  `Gal(ℚ̄_ℓ/ℚ_ℓ)`, the Hodge–Tate jumps of `r` at `g`, with multiplicity, are `J` at the embedding
  `ι_ℓ⁻¹ ∘ g⁻¹ ∘ e` of `E` in `ℂ`.
* `New.Period.IsKilledBy`: the form of `PolyKillsAt` above ℓ. For a Weil pair (s, k), with s acting
  on residues as x ↦ x^(1/ℓ^k), it says that the representation T is potentially crystalline. It
  also says that P kills the operator β = `linearFrob` on `Bmax ℓ` ⊗ T, which acts as φ^k s on the
  elements fixed by all g near 1.
* `New.Period.IsPotentiallyCrystalline`: the elements of B⊗T fixed by all g with j(g) near 1 span
  B⊗T over B.

## Relation to the literature

Known result: Limits of crystalline representations with bounded weights are crystalline. Here the
hypothesis is a uniform limit of traces with unbounded coefficients and ranks, and crystallinity is
Liu's theorem applied to the image of the group ring. The file also proves limit formulas for the
multiplicities of jumps and for killing polynomials. Source: T. Liu, Torsion p-adic Galois
representations and a conjecture of Fontaine, Ann. Sci. ENS 40 (2007) 633–674; L. Berger, Limites de
représentations cristallines, Compositio Math. 140 (2004) 1473–1498; for the passage from traces to
the image of the group ring, P. Wake, C. Wang-Erickson, Deformation conditions for
pseudorepresentations, Forum Math. Sigma 7 (2019).
-/

/-!
## Bounded denominators of Hodge–Tate projectors for jumps in [0, n]

Here the instance `𝒥 : OverGp Γ p` gives a map from `Γ` to the absolute Galois group of `ℚ_p`.
`New.Period.IsCrystallineUpTo n ρ` says that `ρ` is crystalline with all jumps in `[0, n]`.
`New.Period.jump` is the multiplicity of a jump.
-/

section HodgeTateProjectors

open _root_.Module _root_.GRHReadable.Matrix _root_.Matrix _root_.IsScalarTower _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Function _root_.Function _root_.Algebra _root_.IsScalarTower.Algebra _root_.Submodule.Quotient _root_.GRHReadable.New.Period.BdRPlus _root_.algebraMap

/-- Bounded denominators in `BdRPlus`. Let `R` be a coefficient ring (the integers of a finite
Galois extension of `ℚ_p` in `ℚ̄_p`) and let `e ∈ Amax` be nonzero in `BdR`. Then some
`κ ∈ BdRPlus` with `θ κ ≠ 0`, where `θ = thetaBdR : BdRPlus → ℂ_p`, has `‖θ (κ * z)‖ ≤ 1` for
every `z` such that `e • z` is the image of some `y` under the map `Amax ⊗ R → BdRPlus`. -/
lemma New.Period.exists_norm_thetaBdR_mul_le {p : ℕ} [ThePrime p] (R : CoeffRing p) {e : Amax}
    (he_ne_zero : algebraMap Amax BdR e ≠ 0) :
    ∃ κ : BdRPlus,
      thetaBdR κ ≠ 0 ∧
      ∀ {z : BdRPlus} {y : TensorProduct ℤ_[p] Amax R},
        (toAlgHom ℤ_[p] R BdRPlus).liftEquiv ℤ_[p] Amax R BdRPlus y = e • z →
          ‖thetaBdR (κ * z)‖ ≤ 1 := by
  -- Write `e = ξ ^ m * δ` with `δ` a unit of `BdRPlus` and `ξ = xi`.
  obtain ⟨m, δ, hδ⟩ : ∃ m : ℕ, Associated ((xi : BdRPlus) ^ m) (algebraMap Amax BdRPlus e) :=
    exists_associated_xi_pow
      (ne_zero_of_map ((algebraMap_apply Amax BdRPlus BdR e).symm.trans_ne he_ne_zero))
  set O : TensorProduct ℤ_[p] Amax R →ₐ[Amax] BdRPlus :=
    (toAlgHom ℤ_[p] R BdRPlus).liftEquiv ℤ_[p] Amax R BdRPlus
  -- `N` is `A + ξ ^ (m + 1) B`, for `A` the image of `Amax` in `B = BdRPlus`.
  let N : Submodule Amax BdRPlus :=
    (((toAlgHom Amax BPlus BdRPlus).toLinearMap ∘ₗ Algebra.linearMap Amax BPlus).coprod
      (.mulLeft Amax (xi ^ (m + 1) • 1))).range
  -- A power of `p` moves each `O y` into `N`; by finite generation one power `p ^ c` serves all.
  obtain ⟨c, hc⟩ :
      IsNilpotent (p : End Amax (TensorProduct ℤ_[p] Amax R ⧸ N.comap O.toLinearMap)) := by
    refine End.isNilpotent_iff_of_finite.mpr (Quot.ind fun y ↦ ?_)
    obtain ⟨l, a, v, h⟩ := exists_Ainf_approx (O y) (m + 1)
    exact ⟨l, mod_cast (mk_eq_zero _).mpr ⟨(a, v), by simp [← h, smul_def, ← algebraMap_apply]⟩⟩
  have hκ : thetaBdR ((p : BdRPlus) ^ (2 * m) * ((δ : BdRPlus) * (p : BdRPlus) ^ c)) ≠ 0 := by
    simp [← isUnit_iff, NeZero.ne]
  refine ⟨(p : BdRPlus) ^ (2 * m) * ((δ : BdRPlus) * (p : BdRPlus) ^ c), hκ, fun {z y} h ↦ ?_⟩
  -- So `p ^ c * e * z = a + ξ ^ (m + 1) * v`, and `ξ ^ m` divides `a` since `e = ξ ^ m * δ`.
  -- `p ^ c` kills the class of `y` modulo the preimage of `N`.
  have h_pow_y : ((p ^ c : ℕ) : End Amax (_ ⧸ N.comap O.toLinearMap)) ⟦y⟧ = 0 := by
    rw [p.cast_pow c, hc, LinearMap.zero_apply]
  obtain ⟨a, v, ha⟩ : ∃ (a : Amax) (v : BdRPlus),
      ((a : BPlus) : BdRPlus) = (xi : BdRPlus) ^ m * (δ * (p ^ c * z) - xi * v) := by
    simpa [N, h, smul_def, ← hδ, pow_succ, mul_assoc, mul_left_comm (_ ^ c), ← mul_sub,
      ← eq_sub_iff_add_eq] using (mk_eq_zero _).mp h_pow_y
  obtain ⟨a', ha'⟩ : (xi : BPlus) ^ m ∣ (a : BPlus) := xi_pow_dvd_iff.mp ⟨_, ha⟩
  -- The quotient `a'` lies in `BPlus`, and `p ^ (2 * m) * a'` comes from some `a'' ∈ Amax`, because
  -- `ξ` divides `mu` (`amaxImage.p_pow_mul_mem_of_dvd_mu`).
  obtain ⟨a'', ha''⟩ : p ^ (2 * m) * a' ∈ amaxImage :=
    amaxImage.p_pow_mul_mem_of_dvd_mu ⟨_, xi_mul_tau.symm⟩ ⟨a, by simpa [smul_def]⟩
  -- Cancel `ξ ^ m` and apply `θ`, which kills `ξ`: the element in question is `θ a''`.
  have h_theta : thetaBdR ((p : BdRPlus) ^ (2 * m) * ((δ : BdRPlus) * (p : BdRPlus) ^ c) * z) =
      (thetaAmax a'' : ℂ_[p]) := by
    clear he_ne_zero hc hκ
    simp_all [← thetaBPlus_algebraMap_Amax, ← thetaBdR_algebraMap_BPlus, ← algebraMap_apply,
      prime_xi.ne_zero, mul_assoc]
  rw [h_theta, ← mem_valRingCp]
  exact (thetaAmax a'').prop

/-- Trace formula for the multiplicity of a jump. Let `W · diag (t ^ k)` be a Hodge frame of `T`,
basis `ε` (`IsHodgeFrame` for `⊤`: fixed by the twisted action of `Γ`, `W` a unit over `BdRPlus`),
and `z = W · P · W⁻¹ · x`, where `P = jumpProjector w k` keeps the coordinates of weight `w`. For
`r` potentially crystalline and `ℤ_p`-linear `u` with `u (g y) = r g * u y`, `u x = 1`, the sum over
`s` of `thetaBdR (z s) * γ (trace (u (ε s)))` is the multiplicity of the jump `w` of `r` at `γ`. -/
lemma New.Period.sum_thetaBdR_mul_trace_eq_jump_of_isHodgeFrame {p : ℕ} [ThePrime p]
    {Γ : Type} [Group Γ] [OverGp Γ p] {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι]
    [DecidableEq ι] (ε : Basis ι ℤ_[p] T) {ρ : Representation ℤ_[p] Γ T} (x : T) (w : ℤ)
    {U : Matrix ι ι BdR} {Y : SpecialLinearGroup ι (PadicAlgCl p)} {W : (Matrix ι ι BdRPlus)ˣ}
    {k : ι → ℤ} (hF : IsHodgeFrame (⊤ : Filter Γ) (fun g : Γ ↦ (ρ g).toMatrix ε ε) U Y W k)
    {z : ι → BdRPlus} (hz : z = ↑W *ᵥ jumpProjector w k *ᵥ ↑W⁻¹ *ᵥ (↑) ∘ ε.repr x)
    (γ : PadicAlgCl p →ₐ[ℤ_[p]] ℂ_[p]) (r : PadicRep Γ p)
    (u : T →ₗ[ℤ_[p]] Matrix r.Index r.Index (PadicAlgCl p))
    (hu : ∀ (g : Γ) (y : T), u (ρ g y) = (r.rep g).val * u y) (hx : u x = 1)
    (h_pcr : IsPotentiallyCrystalline (matrixRep r.rep)) :
    ∑ s : ι, thetaBdR (z s) * γ (u (ε s)).trace = jump (matrixRep r.rep) γ w := by
  -- Hodge–Tate bases: `b` from a frame `P` of `r`, and `β` from the rows of `(θ W)⁻¹` for `T`.
  -- The matrix `F y = P⁻¹ (γ (u y))` satisfies `∑ s, θ (z s) • F (ε s) = jumpProjector w k₁ * F x`,
  -- a projector onto the jump `w` of `r`; taking traces gives the multiplicity.
  have : Module.Finite ℤ_[p] T := Finite.of_basis ε
  obtain ⟨P, k₁, -, h_jumps, b, hb, hbP⟩ :=
    h_pcr.exists_isHodgeTateFrame (Pi.basisFun (PadicAlgCl p) r.Index) γ
  -- `β l` has weight `k l`, and its values on `ε` are the row `l` of `(θ W)⁻¹`.
  obtain ⟨β, hβ, hβW⟩ := (hasJumps_of_rows (ρ := ρ) (γ := ofId ℤ_[p] ℂ_[p]) ε
    (W.map thetaBdR.toRingHom.mapMatrix.toMonoidHom)⁻¹ k
    -- (`by exact` waits for the expected type; elaborated at once this times out)
    (by exact .of_forall fun g ↦ inv_mul_apply_of_isHodgeTateFrame
          (isHodgeTateFrame_of_hodgeMatrix (hF.eventually_mul_smul_eq g)))).right
  let F (y : T) : Matrix r.Index r.Index ℂ_[p] :=
    (↑P⁻¹ : Matrix r.Index r.Index ℂ_[p]) * (u y).map γ
  suffices h_proj : ∑ s, thetaBdR (z s) • F (ε s) = jumpProjector w k₁ * F x by
    -- Multiply by `P` and take traces; `u x = 1` leaves the trace of the projector.
    have h_trace : ((P : Matrix r.Index r.Index ℂ_[p]) * ∑ s, thetaBdR (z s) • F (ε s)).trace =
        ((P : Matrix r.Index r.Index ℂ_[p]) * (jumpProjector w k₁ * F x)).trace := by
      rw [h_proj]
    simpa [F, Finset.mul_sum, mul_assoc, Matrix.trace_mul_comm (P : Matrix r.Index r.Index ℂ_[p]),
      jumpProjector, hx, h_jumps w, Multiset.count_map, AddMonoidHom.map_trace, ← Finset.filter_val,
      Finset.card_val] using h_trace
  ext i c
  -- The entry `(i, c)` of `F` is a map `φ` of weight `k₁ i` on `T`, hence a combination of the
  -- `β l` with `k l = k₁ i` with algebraic coefficients (`hodgeTateMaps.mem_span_same_weight`).
  have h_entry (y : T) : F y i c = b i (u y *ᵥ Pi.single c 1) := by
    simp [pi_eq_sum_univ' (col _ c), F, ← hbP, ↓mul_apply, mul_comm]
  -- `φ` pulls `b i` back along the equivariant map `y ↦ u y *ᵥ Pi.single c 1`.
  let φ : hodgeTateMaps ρ (ofId ℤ_[p] ℂ_[p]) (k₁ i) :=
    hodgeTateMaps.pull (φ := algebraMap ℤ_[p] (PadicAlgCl p)) ⟨applyVec u (Pi.single c 1), by simp⟩
      (by simp [hu, -mulVec_single]) ⟨b i, hb i⟩
  -- The coordinates of `W⁻¹ z` are those of `W⁻¹ x` of weight `w`.
  have h_coord : (↑W⁻¹ : Matrix ι ι BdRPlus) *ᵥ z =
      jumpProjector w k *ᵥ (↑W⁻¹ : Matrix ι ι BdRPlus) *ᵥ (↑) ∘ ε.repr x :=
    (congrArg _ hz).trans (inv_smul_smul W _)
  -- Both sides of the claim are linear in the map, so it passes from these `β l` to their span.
  have h_span (ψ : T →ₛₗ[(ofId ℤ_[p] ℂ_[p] : ℤ_[p] →+* ℂ_[p])] ℂ_[p])
      (hψ : ψ ∈ Submodule.span (PadicAlgCl p) (β '' {l | k l = k₁ i})) :
      ∑ s, thetaBdR (z s) * ψ (ε s) = (if w = k₁ i then 1 else 0) * ψ x := by
    induction hψ using Submodule.span_induction with
    | mem _ h =>
      -- For `β l` the claim is `θ` of coordinate `l` of `h_coord`.
      obtain ⟨l, hl : k l = k₁ i, rfl⟩ := h
      have h_coord_l : thetaBdR (((↑W⁻¹ : Matrix ι ι BdRPlus) *ᵥ z) l) =
          thetaBdR ((jumpProjector w k *ᵥ (↑W⁻¹ : Matrix ι ι BdRPlus) *ᵥ (↑) ∘ ε.repr x) l) := by
        rw [h_coord]
      rw [← ε.sum_repr x, map_sum]
      simpa [-toRingHom_ofId, hβW, hl, jumpProjector, mulVec, dotProduct, smul_def, diagonal,
        apply_ite, ite_apply, mul_comm] using h_coord_l
    | zero => simp only [LinearMap.zero_apply, mul_zero, Finset.sum_const_zero]
    | add ψ₁ ψ₂ _ _ h₁ h₂ =>
      simp only [LinearMap.add_apply, mul_add, Finset.sum_add_distrib, h₁, h₂]
    | smul a ψ' _ h =>
      simp only [LinearMap.smul_apply, mul_smul_comm, ← Finset.smul_sum, h]
  simp only [Matrix.sum_apply, Matrix.smul_apply, h_entry, smul_eq_mul, diagonal_mul, jumpProjector]
  exact h_span φ (hodgeTateMaps.mem_span_same_weight hβ φ.prop (β.mem_span _))

/-- Integrality of the projection onto one jump. Let `U * Y = W · diag (t ^ k)` be a Hodge frame
(`IsHodgeFrame`) with `det Y = 1` and `U * U' = e • 1`, and let `y` over `Amax ⊗ R` map to `Y`
under `O`. Then `e` times the projection `W · P · W⁻¹ · x` onto the coordinates of weight `w`
(`P = jumpProjector w k`) is the image under `O` of `M x`, with `M = U · y · P · adj y · U'`. -/
lemma New.Period.map_mulVec_apply_eq_smul_of_isHodgeFrame {p : ℕ} [ThePrime p] {Γ : Type}
    [Group Γ] [OverGp Γ p] {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι]
    [DecidableEq ι] (ε : Basis ι ℤ_[p] T) {ρ : Representation ℤ_[p] Γ T} (x : T) (w : ℤ)
    {R : CoeffRing p} (O : TensorProduct ℤ_[p] Amax R →ₐ[Amax] BdRPlus) {e : Amax}
    {U U' : Matrix ι ι Amax} (hUU' : U * U' = e • 1) {Y : Matrix ι ι (PadicAlgCl p)}
    (hY_det : Y.det = 1) {W : (Matrix ι ι BdRPlus)ˣ} {k : ι → ℤ}
    (hF : IsHodgeFrame (⊤ : Filter Γ) (fun g : Γ ↦ (ρ g).toMatrix ε ε)
      ((algebraMap Amax BdR).mapMatrix U) ⟨Y, hY_det⟩ W k)
    {y : Matrix ι ι (TensorProduct ℤ_[p] Amax R)}
    (hy : O.mapMatrix y = (algebraMap (PadicAlgCl p) BdRPlus).mapMatrix Y) (s : ι) :
    O (((U.map (↑) * y * jumpProjector w k * y.adjugate * U'.map (↑)) *ᵥ (↑) ∘ ε.repr x) s) =
      e • (↑W *ᵥ jumpProjector w k *ᵥ ↑W⁻¹ *ᵥ (↑) ∘ ε.repr x) s := by
  set M : Matrix ι ι (TensorProduct ℤ_[p] Amax R) :=
    U.map (↑) * y * jumpProjector w k * y.adjugate * U'.map (↑)
  -- Diagonal matrices commute, so `U * Y` conjugates the projector as `W` does.
  have h_conj : SemiconjBy (U.map (↑) * (algebraMap (PadicAlgCl p) BdRPlus).mapMatrix Y)
      ((jumpProjector w k).map O)
      ((W : Matrix ι ι BdRPlus) * jumpProjector w k * (↑W⁻¹ : Matrix ι ι BdRPlus)) := by
    refine map_injective (IsFractionRing.injective _ BdR) ?_
    -- The frame equation `U * Y = W * diag (t ^ k)`, written with the maps that appear below.
    have hUY : U.map (algebraMap BdRPlus BdR ∘ ((↑) : Amax → BdRPlus)) *
        Y.map (algebraMap BdRPlus BdR ∘ algebraMap (PadicAlgCl p) BdRPlus) = hodgeMatrix W k :=
      hF.mul_map_eq
    -- `simp` distributes the map over the products, which leaves `U * Y` in the form of `hUY`.
    simp
    rw [hUY, hodgeMatrix, ← mul_assoc]
    simp [jumpProjector, mul_assoc]
  -- `O` commutes with the product `M *ᵥ x`.
  rw [show O _ = (O.mapMatrix M *ᵥ O ∘ (↑) ∘ ε.repr x) s from O.toRingHom.map_mulVec M _ s]
  -- Hence `O M = e • W P W⁻¹`, because `Y.det = 1` and `U * U' = e • 1`. The flags
  -- `-mapMatrix_apply` and `-TensorProduct.algebraMap_apply` keep `O.mapMatrix` and `algebraMap`
  -- folded so that `hy` and `h_conj` apply; without them `simp` unfolds both first.
  simp [↓map_mul, O.map_adjugate, comp_def, ← map_det, hy, hY_det, hUU', M, h_conj.eq,
    mul_assoc, mul_adjugate, -mapMatrix_apply, ← U.map_mul, map_smul',
    -TensorProduct.algebraMap_apply, smul_mulVec]

end HodgeTateProjectors

/-!
## Goodness, jumps and killing polynomials at limits of traces

The conditions are `New.GaloisRep.IsGoodAt` (unramified off ℓ, crystalline above ℓ),
`New.GaloisRep.JumpsRelAt` (a relation on the multiplicities of the Hodge–Tate jumps) and
`New.GaloisRep.PolyKillsAt` (a polynomial kills a given element). Off ℓ these are linear relations
in the group ring, which pass to the limit because the trace form is non-degenerate
(`New.IsTraceNondeg`). Above ℓ one first bounds all jumps, so that the periods have bounded
denominators, and then reduces to such relations.
-/

section LocalLimit

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Module _root_.Matrix.Module _root_.Metric _root_.IsUltrametricDist _root_.Submodule _root_.MonoidAlgebra.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.hodgeTateMaps _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Function _root_.Function _root_.LinearMap _root_.GRHReadable.New.Period.Amax _root_.Filter

namespace New.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] {E m I : Type} [Field E] [EmbeddedNumberField E] [Fintype m]
  [DecidableEq m] {ι : I → Type} [∀ η : I, Fintype (ι η)]

namespace IsTraceLimit

variable [PadicIso ℓ] {r : GalRep ℓ E m} {A : ClosurePlace} {F : Filter I}
  {a : (η : I) → ι η → PadicAlgCl ℓ} {ρ : (η : I) → ι η → PadicRep Gal(Ω/E) ℓ}

variable [NeBot F]

omit [PadicIso ℓ] in
/-- Untwisting the powers of a Weil element. Let the twist of `σ` by `χ ^ (-d)` be crystalline with
jumps in `[0, 2 d]`, `σ` crystalline at `A`, `(s, k)` a Weil pair, and `Y N ∈ Amax ⊗ T` represent
(`hY`) the linear Frobenius of `s ^ N` (degree `N k`) of the twist on `ℓ ^ (k d (n - N)) δ ⊗ 1`. For
`deg Q < n`, `periodTensorMap` sends `∑ N, lTensor Amax (Q.coeff N • applyVec u v) (Y N)` to
`(δ • (ℓ ^ (k d)) ^ n) • Q(β) (1 ⊗ v)`, `β = linearFrob (decompRep σ.rep A) ⟨s, hs⟩ k`. -/
lemma periodTensorMap_sum_lTensor_eq [L : PadicPlaceEmbedding E A ℓ] {s : Gal(Ω/E)}
    (hs : s ∈ decompGroup Gal(Ω/E) A) {k d n : ℕ} (hw : IsWeilPair (L.toGp ⟨s, hs⟩) k)
    {σ : PadicRep Gal(Ω/E) ℓ}
    (h_twist : IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) σ))
    (h_crys : IsCrystalline (decompRep σ.rep A)) {T : Type} [Ring T] [Algebra ℤ_[ℓ] T]
    (u : T →ₐ[ℤ_[ℓ]] Matrix σ.Index σ.Index (PadicAlgCl ℓ)) (δ : Amax)
    (Y : ℕ → Amax ⊗[ℤ_[ℓ]] T) (v : σ.Index → PadicAlgCl ℓ)
    (hY : ∀ N : ℕ, periodTensorMap Amax Bmax (applyVec u.toLinearMap v) (Y N) =
      linearFrob (viaGroupRing (tateTwistHom A d) σ) (⟨s, hs⟩ ^ N) (N * k)
        (periodTensorMap Amax Bmax (applyVec u.toLinearMap v)
          ((ℓ ^ (k * d)) ^ (n - N) • δ ⊗ₜ[ℤ_[ℓ]] 1)))
    {Q : (PadicAlgCl ℓ)[X]} (hQ : Q.natDegree < n) :
    periodTensorMap Amax Bmax id (∑ N ∈ range n, lTensor Amax (Q.coeff N • applyVec u v) (Y N)) =
      (δ • (ℓ ^ (k * d) : Bmax) ^ n) • Q.eval₂ (coeffEnd (PadicAlgCl ℓ) (σ.Index → PadicAlgCl ℓ))
        (linearFrob (decompRep σ.rep A) ⟨s, hs⟩ k) (1 ⊗ₜ v) := by
  -- Untwisting gives a factor ℓ ^ (k d N), which completes the exponent n - N to n.
  have h_pow (N : ℕ) : linearFrob (viaGroupRing (tateTwistHom A d) σ) (⟨s, hs⟩ ^ N) (N * k) =
      ((ℓ ^ (k * d) : Bmax) • linearFrob (decompRep σ.rep A) ⟨s, hs⟩ k) ^ N := by
    rw [linearFrob_pow h_twist.left.isPotentiallyCrystalline hw,
      linearFrob_twist_cyclotomicGp h_crys.isPotentiallyCrystalline hw d viaGroupRing_tateTwistHom]
  choose G hG using fun N ↦ (Y N).exists_finset
  -- apply `Q.coeff N` to `hY N`, untwist by `h_pow`, and sum over `N < n`
  have h_sum : ∑ N ∈ range n, coeffEnd (PadicAlgCl ℓ) (σ.Index → PadicAlgCl ℓ) (Q.coeff N)
        (periodTensorMap Amax Bmax (applyVec u.toLinearMap v) (Y N)) =
      ∑ N ∈ range n, coeffEnd (PadicAlgCl ℓ) (σ.Index → PadicAlgCl ℓ) (Q.coeff N)
        ((((ℓ ^ (k * d) : Bmax) • linearFrob (decompRep σ.rep A) ⟨s, hs⟩ k) ^ N)
          ((ℓ ^ (k * d)) ^ (n - N) •
            periodTensorMap Amax Bmax (applyVec u.toLinearMap v) (δ ⊗ₜ[ℤ_[ℓ]] 1))) :=
    Finset.sum_congr rfl fun N _ ↦ by rw [hY N, h_pow N, map_nsmul]
  -- `pow_add` with `mem_range_le` (`N ≤ n`) merges `ℓ ^ (k d N)` and `ℓ ^ (k d (n - N))`
  simpa +contextual [eval₂_eq_sum_range' _ hQ, smul_sum, periodTensorMap, hG, smul_comm _ δ,
    tmul_eq_smul_one_tmul δ, ← Nat.cast_smul_eq_nsmul Bmax, smul_smul, ← pow_add,
    mem_range_le, _root_.smul_pow] using h_sum

omit [PadicIso ℓ] in
/-- Integral representatives. In the setting of `periodTensorMap_sum_lTensor_eq`, let `u ∘ q` be the
action of the group ring on `σ` (`hu`), and let `q (y f N)` be the element that the linear form `f`
reads off `Y N` (`hy`). Write `V` for the space `σ.Index → ℚ̄_ℓ` of `σ`. Then one `M ∈ Amax ⊗ V`
has image `(δ • (ℓ ^ (k d)) ^ n) • Q(β) (1 ⊗ v)` in `Bmax ⊗ V`, and every `f` reads `M` as
`(∑ N < n, Q.coeff N • y f N) *ᵥ v` on `σ`. -/
lemma exists_periodTensorMap_eq_and_lift_eq [L : PadicPlaceEmbedding E A ℓ] {s : Gal(Ω/E)}
    (hs : s ∈ decompGroup Gal(Ω/E) A) {k d n : ℕ} (hw : IsWeilPair (L.toGp ⟨s, hs⟩) k)
    {σ : PadicRep Gal(Ω/E) ℓ}
    (h_twist : IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) σ))
    (h_crys : IsCrystalline (decompRep σ.rep A)) {T : Type} [Ring T] [Algebra ℤ_[ℓ] T]
    (q : ℤ_[ℓ][Gal(Ω/E)] →ₐ[ℤ_[ℓ]] T) (u : T →ₐ[ℤ_[ℓ]] Matrix σ.Index σ.Index (PadicAlgCl ℓ))
    (hu : ∀ z : ℤ_[ℓ][Gal(Ω/E)], u (q z) = groupRingHom σ z) (δ : Amax) (Y : ℕ → Amax ⊗[ℤ_[ℓ]] T)
    (hY : ∀ (N : ℕ) (v : σ.Index → PadicAlgCl ℓ),
      periodTensorMap Amax Bmax (applyVec u.toLinearMap v) (Y N) =
        linearFrob (viaGroupRing (tateTwistHom A d) σ) (⟨s, hs⟩ ^ N) (N * k)
          (periodTensorMap Amax Bmax (applyVec u.toLinearMap v)
            ((ℓ ^ (k * d)) ^ (n - N) • δ ⊗ₜ[ℤ_[ℓ]] 1)))
    (y : (Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) → ℕ → ℤ_[ℓ][Gal(Ω/E)])
    (hy : ∀ (f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (N : ℕ), q (y f N) = lift (lsmul ℤ_[ℓ] T ∘ₗ f) (Y N))
    {Q : (PadicAlgCl ℓ)[X]} (hQ : Q.natDegree < n) (v : σ.Index → PadicAlgCl ℓ) :
    ∃ M : Amax ⊗[ℤ_[ℓ]] (σ.Index → PadicAlgCl ℓ),
      periodTensorMap Amax Bmax id M =
        (δ • (ℓ ^ (k * d) : Bmax) ^ n) • Q.eval₂ (coeffEnd (PadicAlgCl ℓ) (σ.Index → PadicAlgCl ℓ))
          (linearFrob (decompRep σ.rep A) ⟨s, hs⟩ k) (1 ⊗ₜ v) ∧
      ∀ f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ], lift (lsmul ℤ_[ℓ] (σ.Index → PadicAlgCl ℓ) ∘ₗ f) M =
        (∑ N ∈ range n, Q.coeff N • groupRingHom σ (y f N)) *ᵥ v := by
  refine ⟨∑ N ∈ range n, lTensor Amax (Q.coeff N • applyVec u v) (Y N), ?_, fun f ↦ ?_⟩
  · exact periodTensorMap_sum_lTensor_eq hs hw h_twist h_crys u δ Y v (fun N ↦ hY N v) hQ
  · choose G hG using fun N ↦ (Y N).exists_finset
    simp [← hu, hy, hG, sum_mulVec, smul_mulVec, smul_sum, smul_comm (Q.coeff _)]

end IsTraceLimit

end New.GaloisRep

end LocalLimit
end GRHReadable
end


