-- Prove2me | Definitions.hex_e6.hex_ed.Def_LPCA_VertexPrimeStructure_Inclusions_Defs
-- name    : LPCA_VertexPrimeStructure_Inclusions_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-13T16:26:57.091222+00:00
-- url     : https://prove2.me/theorems/e6ed497b-2e13-58e8-8cd7-265dda8b3287
-- title:
--   Theorem 2.5 — vertex decomposition on homogeneous classes
-- statement:
--   # Theorem 2.5: the vertex decomposition and its values on homogeneous classes
--
--   Let $\Delta$ be a simplicial complex on a finite vertex set $V$, $\Bbbk$ a field, $i\in V$, $S'=\Bbbk[x_j:j\neq i]$ and $\mathfrak m'=(x_j:j\neq i)$. The local cohomology $H^q_{\mathfrak p_i}(\Bbbk[\Delta])$, $\mathfrak p_i=(x_j:j\ne i)$, is the direct sum of the cohomologies of the homogeneous parts of the Čech complex on the variables $x_j$, $j\neq i$. A multidegree is written $(c;b)$ with $c\in\mathbb Z$ the $x_i$-exponent and $b\in\mathbb Z^{V\setminus\{i\}}$.
--
--   This file assembles these homogeneous pieces into a $\Bbbk$-linear isomorphism
--   $$\Psi:\ H^q_{\mathfrak p_i}(\Bbbk[\Delta])\ \xrightarrow{\ \cong\ }\ H^q_{\mathfrak m'}\bigl(\Bbbk[\operatorname{del}_\Delta(i)]\bigr)\ \times\ \bigoplus_{n\ge 0} H^q_{\mathfrak m'}\bigl(\Bbbk[\operatorname{link}_\Delta(i)]\bigr),$$
--   where the deletion and link are regarded as complexes on $V\setminus\{i\}$. Degrees with $c<0$ contribute nothing; the part of $x_i$-degree $0$ goes to the deletion factor and the part of $x_i$-degree $n+1$ to the $n$-th link copy. Explicitly, for a homogeneous Čech class $\xi$ of degree $(0;b)$, respectively $(n+1;b)$,
--   $$\Psi(\xi)=\bigl(\zeta_b(\xi),\,0\bigr),\qquad\text{respectively}\qquad \Psi(\xi)=\bigl(0,\ \iota_n\,\lambda_{n,b}(\xi)\bigr),$$
--   where $\zeta_b$ and $\lambda_{n,b}$ are the published identifications of the homogeneous Čech cohomology of $\Bbbk[\Delta]$ in degree $(0;b)$, respectively $(n+1;b)$, with the degree-$b$ Čech cohomology of the deletion, respectively the link (Lemma 2.3), each followed by the inclusion of that degree into the full local cohomology, and $\iota_n$ is the inclusion of the $n$-th copy.
--
--   The definitions also record the intermediate assembly on the direct sum of homogeneous Čech cohomologies and its values on generators.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Section 2, Theorem 2.5 (Structure of vertex-prime local cohomology) and its proof: taking cohomology in Lemma 2.3 (chain splitting by x_i-degree), the x_i-degree 0 summand is the Čech complex of del_Δ(i), each x_i-degree c ≥ 1 summand is x_i^c times the Čech complex of link_Δ(i), and c ≤ -1 vanishes. Assembly of these homogeneous identifications into the k-linear decomposition H^q_{p_i}(k[Δ]) ≅ H^q_{m'}(k[del_Δ(i)]) × ⊕_{n≥0} H^q_{m'}(k[link_Δ(i)]), with its values on homogeneous classes. Builds on the published LPCA vertex bundles VertexDegreeAssembly_SixTwo, VertexExponentInclusions_SixTwo, VertexAssemblyRetraction_SixTwo and VertexSupportAssembly_SixTwo.

import Mathlib
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.LocalCohomology
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Equiv.Prod
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic
import Definitions.hex_3d.hex_dd.Def_LPCA
import Definitions.hex_14.hex_fb.Def_LPCA_Proofs_BassLyubeznik_SignedCore_Common_Defs
import Definitions.hex_8c.hex_ea.Def_LPCA_Proofs_BassLyubeznik_SignedCore_dd_sum_Defs
import Definitions.hex_40.hex_e0.Def_LPCA_Proofs_BassLyubeznik_SignedCore_eps_insert_Defs
import Definitions.hex_cb.hex_d3.Def_LPCA_Proofs_BassLyubeznik_SignedCore_eps_mul_self_Defs
import Definitions.hex_bd.hex_d2.Def_LPCA_Proofs_BassLyubeznik_SignedCore_exists_insert_of_inc_ne_zero_Defs
import Definitions.hex_97.hex_ea.Def_LPCA_Proofs_BassLyubeznik_SignedCore_hc_inc_sum_Defs
import Definitions.hex_60.hex_23.Def_LPCA_Proofs_BassLyubeznik_SignedCore_inc_eq_zero_Defs
import Definitions.hex_90.hex_fe.Def_LPCA_Proofs_BassLyubeznik_SignedCore_inc_inc_sum_Defs
import Definitions.hex_86.hex_e4.Def_LPCA_Proofs_BassLyubeznik_SignedCore_inc_insert_Defs
import Definitions.hex_a5.hex_50.Def_LPCA_Proofs_BassLyubeznik_SignedCore_inc_sdiff_Defs
import Definitions.hex_62.hex_49.Def_LPCA_Proofs_BassLyubeznik_SignedCore_nu_erase_self_Defs
import Definitions.hex_3e.hex_4c.Def_LPCA_Proofs_BassLyubeznik_SignedCore_nu_insert_of_gt_Defs
import Definitions.hex_3c.hex_a2.Def_LPCA_Proofs_BassLyubeznik_SignedCore_nu_insert_of_lt_Defs
import Definitions.hex_68.hex_73.Def_LPCA_Proofs_BassLyubeznik_SignedCore_nu_sdiff_add_Defs
import Definitions.hex_01.hex_e3.Def_LPCA_Solutions_LPCA_AmbientCechComplex_Defs
import Definitions.hex_aa.hex_92.Def_LPCA_Solutions_LPCA_AmbientFieldScalars_Defs
import Definitions.hex_2d.hex_bc.Def_LPCA_Solutions_LPCA_AmbientLocalizationTelescope_Defs
import Definitions.hex_2b.hex_d8.Def_LPCA_Solutions_LPCA_AmbientLocalizations_Defs
import Definitions.hex_19.hex_9f.Def_LPCA_Solutions_LPCA_CechComplex_Defs
import Definitions.hex_0e.hex_17.Def_LPCA_Solutions_LPCA_CechComplex_MinusOne20261025_Defs
import Definitions.hex_a0.hex_ae.Def_LPCA_Solutions_LPCA_CechComplex_SixTwo20261211_Defs
import Definitions.hex_fb.hex_d4.Def_LPCA_Solutions_LPCA_CechDifferential_Defs
import Definitions.hex_ce.hex_0c.Def_LPCA_Solutions_LPCA_CechDifferential_MinusOne20261025_Defs
import Definitions.hex_36.hex_8c.Def_LPCA_Solutions_LPCA_CechGradedInclusions_Defs
import Definitions.hex_9e.hex_3c.Def_LPCA_Solutions_LPCA_CechGradingColimit_Defs
import Definitions.hex_28.hex_44.Def_LPCA_Solutions_LPCA_CechNaturality_Defs
import Definitions.hex_5e.hex_9b.Def_LPCA_Solutions_LPCA_CechSquareZero_Defs
import Definitions.hex_c2.hex_45.Def_LPCA_Solutions_LPCA_CechTermGrading_Defs
import Definitions.hex_8b.hex_6d.Def_LPCA_Solutions_LPCA_CechTerms_Defs
import Definitions.hex_0a.hex_cd.Def_LPCA_Solutions_LPCA_CechTerms_MinusOne20261025_Defs
import Definitions.hex_d9.hex_97.Def_LPCA_Solutions_LPCA_CechTerms_SixOne20261024_Defs
import Definitions.hex_bd.hex_fd.Def_LPCA_Solutions_LPCA_CechVariableMaps_SixOne20261024_Defs
import Definitions.hex_e2.hex_9f.Def_LPCA_Solutions_LPCA_CechVariableMaps_SixTwo20261211_Defs
import Definitions.hex_71.hex_56.Def_LPCA_Solutions_LPCA_CechVariableNaturality_Defs
import Definitions.hex_bc.hex_ae.Def_LPCA_Solutions_LPCA_CechVariableNaturality_SixOne20261024_Defs
import Definitions.hex_0f.hex_74.Def_LPCA_Solutions_LPCA_CechVariableNaturality_SixTwo20261211_Defs
import Definitions.hex_8f.hex_65.Def_LPCA_Solutions_LPCA_CohomologyGradingInclusions_Defs
import Definitions.hex_bb.hex_73.Def_LPCA_Solutions_LPCA_ComplementCech_Defs
import Definitions.hex_b1.hex_1b.Def_LPCA_Solutions_LPCA_ComplementCech_SixOne20261024_Defs
import Definitions.hex_e9.hex_da.Def_LPCA_Solutions_LPCA_ComplementLocalizations_SixOne20261024_Defs
import Definitions.hex_96.hex_c2.Def_LPCA_Solutions_LPCA_ComplementNaturality_SixOne20261024_Defs
import Definitions.hex_6c.hex_7c.Def_LPCA_Solutions_LPCA_ComplementRings_Defs
import Definitions.hex_db.hex_29.Def_LPCA_Solutions_LPCA_ComplementRings_SixOne20261024_Defs
import Definitions.hex_0f.hex_84.Def_LPCA_Solutions_LPCA_CoordinateKoszulAugmentation_Defs
import Definitions.hex_dd.hex_d1.Def_LPCA_Solutions_LPCA_CoordinateKoszulExt_Defs
import Definitions.hex_2a.hex_9b.Def_LPCA_Solutions_LPCA_CoordinateKoszulHom_Defs
import Definitions.hex_f3.hex_5a.Def_LPCA_Solutions_LPCA_CoordinateKoszulResolution_Defs
import Definitions.hex_d7.hex_59.Def_LPCA_Solutions_LPCA_CoordinateKoszulTransitions_Defs
import Definitions.hex_df.hex_07.Def_LPCA_Solutions_LPCA_CoordinateKoszul_Defs
import Definitions.hex_51.hex_e6.Def_LPCA_Solutions_LPCA_CoordinatePowerCofinality_Defs
import Definitions.hex_ff.hex_3f.Def_LPCA_Solutions_LPCA_DirectSumGeneratorEquations_SixOne20261024_Defs
import Definitions.hex_80.hex_91.Def_LPCA_Solutions_LPCA_DirectSumGeneratorEquations_SixTwo20261211_Defs
import Definitions.hex_ac.hex_18.Def_LPCA_Solutions_LPCA_DirectSumRestriction_SixOne20261024_Defs
import Definitions.hex_0a.hex_04.Def_LPCA_Solutions_LPCA_ExactColimitHomologyLegs_Defs
import Definitions.hex_03.hex_71.Def_LPCA_Solutions_LPCA_ExactColimitHomology_Defs
import Definitions.hex_be.hex_94.Def_LPCA_Solutions_LPCA_FilteredColimitHomology_Defs
import Definitions.hex_5d.hex_b4.Def_LPCA_Solutions_LPCA_FinitePiColimit_Defs
import Definitions.hex_bb.hex_ac.Def_LPCA_Solutions_LPCA_FinitePiGrading_Defs
import Definitions.hex_ef.hex_19.Def_LPCA_Solutions_LPCA_GradedLocalizationMaps_Defs
import Definitions.hex_0f.hex_a5.Def_LPCA_Solutions_LPCA_HomLocalizationColumns_Defs
import Definitions.hex_5f.hex_16.Def_LPCA_Solutions_LPCA_HomLocalizationDifferential_Defs
import Definitions.hex_01.hex_cc.Def_LPCA_Solutions_LPCA_KoszulAugmentationNaturality_Defs
import Definitions.hex_c2.hex_ba.Def_LPCA_Solutions_LPCA_KoszulExactness_Defs
import Definitions.hex_3e.hex_af.Def_LPCA_Solutions_LPCA_KoszulGrading_Defs
import Definitions.hex_37.hex_c1.Def_LPCA_Solutions_LPCA_KoszulHomDiagram_Defs
import Definitions.hex_76.hex_ea.Def_LPCA_Solutions_LPCA_KoszulHomTransitions_Defs
import Definitions.hex_a4.hex_d7.Def_LPCA_Solutions_LPCA_KoszulMultidegree_Defs
import Definitions.hex_93.hex_b6.Def_LPCA_Solutions_LPCA_LaurentFaceEvaluation_Defs
import Definitions.hex_2d.hex_d0.Def_LPCA_Solutions_LPCA_LegacyExtNaturality_Defs
import Definitions.hex_d1.hex_f2.Def_LPCA_Solutions_LPCA_LocalCohomologyCechComparison_Defs
import Definitions.hex_40.hex_82.Def_LPCA_Solutions_LPCA_LocalCohomologyGrading_Defs
import Definitions.hex_40.hex_48.Def_LPCA_Solutions_LPCA_LocalCohomologyKoszulComparison_Defs
import Definitions.hex_ae.hex_30.Def_LPCA_Solutions_LPCA_LocalizationConsequences_Defs
import Definitions.hex_e0.hex_7d.Def_LPCA_Solutions_LPCA_LocalizationMaps_Defs
import Definitions.hex_a0.hex_1d.Def_LPCA_Solutions_LPCA_LocalizationTelescope_Defs
import Definitions.hex_16.hex_49.Def_LPCA_Solutions_LPCA_LocalizedBasis_Defs
import Definitions.hex_74.hex_50.Def_LPCA_Solutions_LPCA_LocalizedDegreeSeparation_Defs
import Definitions.hex_97.hex_26.Def_LPCA_Solutions_LPCA_LocalizedDimension_Defs
import Definitions.hex_c0.hex_48.Def_LPCA_Solutions_LPCA_LocalizedGradingSpan_Defs
import Definitions.hex_8d.hex_bc.Def_LPCA_Solutions_LPCA_LocalizedGrading_Defs
import Definitions.hex_64.hex_fe.Def_LPCA_Solutions_LPCA_ModuleDirectSumColimit_Defs
import Definitions.hex_0d.hex_45.Def_LPCA_Solutions_LPCA_NativeLegAssembly_SixOne20261024_Defs
import Definitions.hex_f1.hex_6b.Def_LPCA_Solutions_LPCA_SignedSubsetMatrices_Defs
import Definitions.hex_55.hex_e6.Def_LPCA_Solutions_LPCA_SimplexContraction_Defs
import Definitions.hex_30.hex_fa.Def_LPCA_Solutions_LPCA_SimplexDegreeContraction_Defs
import Definitions.hex_8a.hex_47.Def_LPCA_Solutions_LPCA_SupportCohomologyPieces_Defs
import Definitions.hex_d8.hex_71.Def_LPCA_Solutions_LPCA_SupportCohomologyPieces_SixTwo20261211_Defs
import Definitions.hex_0e.hex_34.Def_LPCA_Solutions_LPCA_VariableMultiplication_SixOne20261024_Defs
import Definitions.hex_5f.hex_92.Def_LPCA_Solutions_LPCA_VertexAssemblyRetraction_SixTwo20261211_Defs
import Definitions.hex_9c.hex_9a.Def_LPCA_Solutions_LPCA_VertexComplement_Defs
import Definitions.hex_fa.hex_d3.Def_LPCA_Solutions_LPCA_VertexComplement_MinusOne20261025_Defs
import Definitions.hex_ae.hex_a7.Def_LPCA_Solutions_LPCA_VertexComplement_SixTwo20261211_Defs
import Definitions.hex_7a.hex_ca.Def_LPCA_Solutions_LPCA_VertexDegreeAssembly_SixTwo20261211_Defs
import Definitions.hex_45.hex_48.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_MinusOne20261025_Defs
import Definitions.hex_76.hex_27.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_SixTwo20261211_Defs
import Definitions.hex_c0.hex_98.Def_LPCA_Solutions_LPCA_VertexExponentInclusions_SixTwo20261211_Defs
import Definitions.hex_81.hex_aa.Def_LPCA_Solutions_LPCA_VertexSplitting_Defs
import Definitions.hex_17.hex_b9.Def_LPCA_Solutions_LPCA_VertexSplitting_MinusOne20261025_Defs
import Definitions.hex_a8.hex_36.Def_LPCA_Solutions_LPCA_VertexSupportAssembly_SixTwo20261211_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace LPCA.CanonicalVertex

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

/-- The vertex assembly on homogeneous Čech cohomology: degrees with vertex
exponent `0` go to the deletion summand, exponent `n + 1` to the `n`-th link copy. -/
noncomputable def vertexSupportSummandEquiv (rank : V ↪ ℕ) (K : Complex V)
    (i : V) (q : ℕ) :
    DirectSum (V → ℤ) (fun a => localizedCechCohomology k rank K (vertexSupport i) a q) ≃ₗ[k]
      DirectSum (Option ℕ) (fun o => vertexSupportSummand k K i q o) := by
  classical
  exact vertexDegreeAssemblyEquiv k i
    (fun a => localizedCechCohomology k rank K (vertexSupport i) a q)
    (fun a ha => ModuleCat.isZero_iff_subsingleton.mp
      (negativeDegreeComplementCechCohomology_isZero k rank K i a q (lt_of_not_ge ha)))
    (vertexSupportSummand k K i q) (vertexExponentCohomologyEquiv k rank K i q)


/-- The vertex decomposition of the original support cohomology into the deletion
summand and the link copies, as a composite of linear equivalences. -/
noncomputable def vertexSupportFieldEquiv (rank : V ↪ ℕ) (K : Complex V)
    (i : V) (q : ℕ) :
    supportCohomologyField k K (vertexSupport i) q ≃ₗ[k]
      deletionSupportField k K i q × DirectSum ℕ (fun _ => linkSupportField k K i q) :=
  ((supportCohomologyDirectSumIso k rank K (vertexSupport i) q).toLinearEquiv.trans
      (vertexSupportSummandEquiv k rank K i q)).trans
    (DirectSum.lequivProdDirectSum k (α := fun o => vertexSupportSummand k K i q o))

theorem vertexSupportFieldEquiv_factor (rank : V ↪ ℕ) (K : Complex V)
    (i : V) (q : ℕ) (y : supportCohomologyField k K (vertexSupport i) q) :
    vertexSupportFieldEquiv k rank K i q y =
      DirectSum.lequivProdDirectSum k (α := fun o => vertexSupportSummand k K i q o)
        (vertexSupportSummandEquiv k rank K i q
          ((supportCohomologyDirectSumIso k rank K (vertexSupport i) q).hom y)) := by
  unfold vertexSupportFieldEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply]
  rfl

noncomputable def vertexSupportZeroElement (K : Complex V) (i : V) (q : ℕ)
    (d : deletionSupportField k K i q) : vertexSupportSummand k K i q none := d

noncomputable def vertexSupportPositiveElement (K : Complex V) (i : V) (q n : ℕ)
    (l : linkSupportField k K i q) : vertexSupportSummand k K i q (some n) := l

theorem vertexSupportSummandEquiv_zero_lof
    (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (b : {v : V // v ≠ i} → ℤ)
    (x : localizedCechCohomology k rank K (vertexSupport i) (extendVertexDegree i 0 b) q) :
    vertexSupportSummandEquiv k rank K i q
        (DirectSum.lof k (V → ℤ)
          (fun a => localizedCechCohomology k rank K (vertexSupport i) a q)
          (extendVertexDegree i 0 b) x) =
      DirectSum.lof k (Option ℕ) (fun o => vertexSupportSummand k K i q o) none
        (vertexSupportZeroElement k K i q
        (supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q
          ((zeroExtendedCechCohomologyIso k rank K i b q).hom x))) := by
  classical
  let A := fun a => localizedCechCohomology k rank K (vertexSupport i) a q
  have hz : ∀ a, ¬ (0 ≤ a i) → Subsingleton (A a) := fun a ha =>
    ModuleCat.isZero_iff_subsingleton.mp
      (negativeDegreeComplementCechCohomology_isZero k rank K i a q (lt_of_not_ge ha))
  have hg := vertexDegreeAssemblyEquiv_lof k i A hz (vertexSupportSummand k K i q)
    (vertexExponentCohomologyEquiv k rank K i q) none b x
  exact hg.trans (congrArg
    (DirectSum.lof k (Option ℕ) (fun o => vertexSupportSummand k K i q o) none)
    (vertexExponentCohomologyEquiv_zero_lof k rank K i q b x))


theorem vertexSupportSummandEquiv_positive_lof
    (rank : V ↪ ℕ) (K : Complex V) (i : V) (q n : ℕ)
    (b : {v : V // v ≠ i} → ℤ)
    (x : localizedCechCohomology k rank K (vertexSupport i)
      (extendVertexDegree i ((n : ℤ) + 1) b) q) :
    vertexSupportSummandEquiv k rank K i q
        (DirectSum.lof k (V → ℤ)
          (fun a => localizedCechCohomology k rank K (vertexSupport i) a q)
          (extendVertexDegree i ((n : ℤ) + 1) b) x) =
      DirectSum.lof k (Option ℕ) (fun o => vertexSupportSummand k K i q o) (some n)
        (vertexSupportPositiveElement k K i q n
        (supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
          (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q
          ((positiveExtendedCechCohomologyIso k rank K i n b q).hom x))) := by
  classical
  let A := fun a => localizedCechCohomology k rank K (vertexSupport i) a q
  have hz : ∀ a, ¬ (0 ≤ a i) → Subsingleton (A a) := fun a ha =>
    ModuleCat.isZero_iff_subsingleton.mp
      (negativeDegreeComplementCechCohomology_isZero k rank K i a q (lt_of_not_ge ha))
  have hg := vertexDegreeAssemblyEquiv_lof k i A hz (vertexSupportSummand k K i q)
    (vertexExponentCohomologyEquiv k rank K i q) (some n) b x
  exact hg.trans (congrArg
    (DirectSum.lof k (Option ℕ) (fun o => vertexSupportSummand k K i q o) (some n))
    (vertexExponentCohomologyEquiv_positive_lof k rank K i q n b x))

theorem vertexSupportFieldEquiv_zero_inclusion
    (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (b : {v : V // v ≠ i} → ℤ)
    (x : localizedCechCohomology k rank K (vertexSupport i) (extendVertexDegree i 0 b) q) :
    vertexSupportFieldEquiv k rank K i q
        (supportCohomologyDegreeInclusion k rank K (vertexSupport i)
          (extendVertexDegree i 0 b) q x) =
      (supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q
          ((zeroExtendedCechCohomologyIso k rank K i b q).hom x), 0) := by
  classical
  rw [vertexSupportFieldEquiv_factor]
  have h0 := supportCohomologyDirectSumIso_degreeInclusion k rank K (vertexSupport i)
    (extendVertexDegree i 0 b) q x
  have h1 := congrArg (vertexSupportSummandEquiv k rank K i q) h0
  have h2 := h1.trans (vertexSupportSummandEquiv_zero_lof k rank K i q b x)
  exact (congrArg (DirectSum.lequivProdDirectSum k
    (α := fun o => vertexSupportSummand k K i q o)) h2).trans
      (directSumOptionEquiv_lof_none k _ _)

theorem vertexSupportFieldEquiv_positive_inclusion
    (rank : V ↪ ℕ) (K : Complex V) (i : V) (q n : ℕ)
    (b : {v : V // v ≠ i} → ℤ)
    (x : localizedCechCohomology k rank K (vertexSupport i)
      (extendVertexDegree i ((n : ℤ) + 1) b) q) :
    vertexSupportFieldEquiv k rank K i q
        (supportCohomologyDegreeInclusion k rank K (vertexSupport i)
          (extendVertexDegree i ((n : ℤ) + 1) b) q x) =
      (0, DirectSum.lof k ℕ (fun _ => linkSupportField k K i q) n
        (supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
          (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q
          ((positiveExtendedCechCohomologyIso k rank K i n b q).hom x))) := by
  classical
  rw [vertexSupportFieldEquiv_factor]
  have h0 := supportCohomologyDirectSumIso_degreeInclusion k rank K (vertexSupport i)
    (extendVertexDegree i ((n : ℤ) + 1) b) q x
  have h1 := congrArg (vertexSupportSummandEquiv k rank K i q) h0
  have h2 := h1.trans (vertexSupportSummandEquiv_positive_lof k rank K i q n b x)
  exact (congrArg (DirectSum.lequivProdDirectSum k
    (α := fun o => vertexSupportSummand k K i q o)) h2).trans
      (directSumOptionEquiv_lof_some k _ n _)

end LPCA.CanonicalVertex


