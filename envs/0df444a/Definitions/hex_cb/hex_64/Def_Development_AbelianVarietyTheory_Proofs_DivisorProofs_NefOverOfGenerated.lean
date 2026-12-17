-- Prove2me | Definitions.hex_cb.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOverOfGenerated
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOverOfGenerated
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:16:16.847729+00:00
-- url     : https://prove2.me/theorems/cb640ab7-7937-55dd-b66c-aa39eda7324d
-- title:
--   Nef Over Of Generated
-- statement:
--   Definitions and structural lemmas for Nef Over Of Generated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefOverOfGenerated.lean

import Mathlib
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_3a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModelFunctionFieldCompatibility
import Definitions.hex_9c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsomOfInducedHermitianBundles
import Definitions.hex_1c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularSectionOpenCoverStatement
import Definitions.hex_4f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointClosureExtensionStatement
import Definitions.hex_6c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointPlaceConditionStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HtGen.Crit
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
end GlobalTheory.HtGen.Crit


