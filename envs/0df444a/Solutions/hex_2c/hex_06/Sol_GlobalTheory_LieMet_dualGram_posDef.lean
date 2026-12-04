-- Prove2me | solution 1 for GlobalTheory.LieMet.dualGram_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:59:47.858507+00:00
-- url     : https://prove2.me/submissions/9e6ed75c-d6bb-484b-ba54-790353ca78a6

import Mathlib
import Definitions.hex_20.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeE
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_51.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsUniversalBasis
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory.CxPts
open scoped ComplexOrder
open GlobalTheory GlobalTheory.LieMet
attribute [local instance] Over.cartesianMonoidalCategory
variable {M : Type} [AddCommGroup M] [Module ℂ M] {n : Type} [Fintype n]
variable [DecidableEq n]
namespace GlobalTheory.LieMet
theorem _root_.solution {A : Matrix n n ℂ} (hA : A.PosDef) : (dualGram A).PosDef := hA.inv.transpose
end GlobalTheory.LieMet
