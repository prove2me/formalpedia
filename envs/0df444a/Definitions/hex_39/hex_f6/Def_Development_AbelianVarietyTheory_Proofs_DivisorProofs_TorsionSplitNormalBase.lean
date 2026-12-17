-- Prove2me | Definitions.hex_39.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSplitNormalBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSplitNormalBase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:58:59.700211+00:00
-- url     : https://prove2.me/theorems/39f60058-1930-5294-93d9-d979d66cd630
-- title:
--   Torsion Split Normal Base
-- statement:
--   Definitions and structural lemmas for Torsion Split Normal Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionSplitNormalBase.lean

import Mathlib
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointExtensionSplitStatement
import Definitions.hex_13.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointTorsionSplitStatement
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModel
import Definitions.hex_ae.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntOIsLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.HtGen
open Formalism.MainNotions.DIV.Cons (intO)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HtGen
end GlobalTheory.HtGen


