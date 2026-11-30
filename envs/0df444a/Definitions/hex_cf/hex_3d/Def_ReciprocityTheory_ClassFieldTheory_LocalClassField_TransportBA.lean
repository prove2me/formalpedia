-- Prove2me | Definitions.hex_cf.hex_3d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBA
-- name    : ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportBA
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:06:33.560447+00:00
-- url     : https://prove2.me/theorems/cf3debd2-639b-5e11-a420-ae54fe8518c9
-- title:
--   Transport BA
-- statement:
--   Definitions and structural lemmas for Transport BA, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/TransportBA.lean

import Mathlib
import Definitions.hex_31.hex_c8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_TransportDefs
import Definitions.hex_1e.hex_90.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsG
import Definitions.hex_48.hex_b5.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ModelC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ValuativeRel Function ReciprocityTheory.Neutral.Cmp
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] {p : ℕ} [Fact p.Prime] (m : Model K p)
noncomputable def Model.toOK : 𝒪[K] →+* OK p m.K' :=
  ((m.e : K →+* m.K').comp 𝒪[K].subtype).codRestrict _ (fun c => (mem_OK_iff p m.K' _).2 ((m.int _).1 c.2))
end ReciprocityTheory.DiscreteGroups.LocalClassField


