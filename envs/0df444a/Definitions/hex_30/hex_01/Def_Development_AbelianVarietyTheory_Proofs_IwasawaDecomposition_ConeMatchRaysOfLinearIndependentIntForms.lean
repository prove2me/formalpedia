-- Prove2me | Definitions.hex_30.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeMatchRaysOfLinearIndependentIntForms
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeMatchRaysOfLinearIndependentIntForms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:52:34.34622+00:00
-- url     : https://prove2.me/theorems/3001a328-927f-571b-8097-3b1e7d15b299
-- title:
--   Cone Match Rays Of Linear Independent Int Forms
-- statement:
--   Definitions and structural lemmas for Cone Match Rays Of Linear Independent Int Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeMatchRaysOfLinearIndependentIntForms.lean

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
namespace GlobalTheory.PolFan
namespace ConeMatch
variable {V : Type} [AddCommGroup V] [Module ℝ V]
end ConeMatch
section Forms
variable {X : Type} [AddCommGroup X]
end Forms
end GlobalTheory.PolFan


