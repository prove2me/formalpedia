-- Prove2me | solution 1 for GlobalTheory.ArchMetricCompare.subsingleton_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:21:30.773864+00:00
-- url     : https://prove2.me/submissions/e32b373a-908e-4328-b952-58a49529b7d3

import Mathlib
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_L2SquaredNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchMetricCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt.Arch GlobalTheory.IndefiniteRowSideFullHecke.L2SquaredNorms
open Filter Topology
attribute [local instance] Over.cartesianMonoidalCategory
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
variable {K : Type} [Field K] {σ : K →+* ℂ} {G : Over (Sp K)} [GrpObj G] {φ : A.left ⟶ G.left}
  {t : epsR K ⟶ G} {t' : epsR ℂ ⟶ A}
omit u
namespace GlobalTheory.ArchMetricCompare
theorem _root_.solution (K : Type) [Field K] : Subsingleton (PrimeSpectrum (DualNumber K)) := by
  refine ⟨fun a b => ?_⟩
  have hn : ∀ c : PrimeSpectrum (DualNumber K), c.asIdeal = IsLocalRing.maximalIdeal _ := fun c => by
    refine le_antisymm (IsLocalRing.le_maximalIdeal c.isPrime.ne_top) ?_
    rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.span_singleton_le_iff_mem]
    exact c.isPrime.mem_of_pow_mem 2 (by rw [sq, DualNumber.eps_mul_eps]; exact zero_mem _)
  exact PrimeSpectrum.ext ((hn a).trans (hn b).symm)
end GlobalTheory.ArchMetricCompare
