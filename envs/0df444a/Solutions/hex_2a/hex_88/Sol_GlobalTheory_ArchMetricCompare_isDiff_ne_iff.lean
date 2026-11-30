-- Prove2me | solution 1 for GlobalTheory.ArchMetricCompare.isDiff_ne_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:05:42.754063+00:00
-- url     : https://prove2.me/submissions/74f3da82-3325-4981-8eb8-072e602d1e13

import Mathlib
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_L2SquaredNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_ArchMetricCompare_isTangent_zero
import Theorems.hex_7a.hex_f1.Thm_GlobalTheory_ArchMetricCompare_isDiff_zero
import Theorems.hex_52.hex_fb.Thm_GlobalTheory_ArchMetricCompare_eq_of_isDiff
import Theorems.hex_67.hex_63.Thm_GlobalTheory_ArchMetricCompare_eq_zero_of_isDiff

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
namespace GlobalTheory.ArchMetricCompare
theorem _root_.solution {w : Fin g → ℂ} {v : epsR ℂ ⟶ A} (hv : IsTangent v) (h : u.IsDiff w v) :
    w = 0 ↔ v = toUnit (epsR ℂ) ≫ η[A] :=
  ⟨fun e => eq_of_isDiff u hv (isTangent_zero A) (e ▸ h) (isDiff_zero u), fun e => eq_zero_of_isDiff u (e ▸ h)⟩
end GlobalTheory.ArchMetricCompare
