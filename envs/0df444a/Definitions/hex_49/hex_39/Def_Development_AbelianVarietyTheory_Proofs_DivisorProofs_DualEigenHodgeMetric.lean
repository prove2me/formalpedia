-- Prove2me | Definitions.hex_49.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualEigenHodgeMetric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualEigenHodgeMetric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:29:55.076706+00:00
-- url     : https://prove2.me/theorems/49391d11-df7f-5c6c-9c5b-427b60a80df4
-- title:
--   Dual Eigen Hodge Metric
-- statement:
--   Definitions and structural lemmas for Dual Eigen Hodge Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualEigenHodgeMetric.lean

import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_c7.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DualEigFrame
open Matrix
end GlobalTheory.DualEigFrame
namespace GlobalTheory.DualEigFrame
open Matrix
open scoped ComplexOrder
end GlobalTheory.DualEigFrame
end


