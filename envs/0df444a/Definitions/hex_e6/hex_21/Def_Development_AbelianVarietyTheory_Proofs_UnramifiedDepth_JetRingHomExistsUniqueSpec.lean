-- Prove2me | Definitions.hex_e6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_JetRingHomExistsUniqueSpec
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_JetRingHomExistsUniqueSpec
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:56:22.481152+00:00
-- url     : https://prove2.me/theorems/e621a20c-b1a0-4742-a143-a0c4eaa3922e
-- title:
--   Jet Ring Hom Exists Unique Spec
-- statement:
--   Definitions and structural lemmas for Jet Ring Hom Exists Unique Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/JetRingHomExistsUniqueSpec.lean

import Mathlib
import Definitions.hex_9d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvBasicNEvalSubCoeffMem
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
namespace GlobalTheory.AlphaPair.JetEv
end GlobalTheory.AlphaPair.JetEv
end


