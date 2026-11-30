-- Prove2me | Definitions.hex_c2.hex_60.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SmulMemSpan
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SmulMemSpan
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:39:01.007131+00:00
-- url     : https://prove2.me/theorems/c2604875-794d-5a3b-8e95-0f9634180595
-- title:
--   Smul Mem Span
-- statement:
--   Definitions and structural lemmas for Smul Mem Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/SmulMemSpan.lean

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_de.hex_28.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelBundlesStatement
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_49.hex_62.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFamConstr
import Definitions.hex_17.hex_bf.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ImageLatticeBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
namespace PositivityTheory.Xgn.A_fam_good2
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {V W : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup W] [Module Ω W]
section Point
variable {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ}
  (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra o Ω) (hR : IsNoetherianRing R) (p : ℕ) (w : Ω)
  (χ : Sg → F → Ω) (hχ : CharData R p w χ) (hB : D.Base R p w)
include hR hχ hB
end Point
end PositivityTheory.Xgn.A_fam_good2


