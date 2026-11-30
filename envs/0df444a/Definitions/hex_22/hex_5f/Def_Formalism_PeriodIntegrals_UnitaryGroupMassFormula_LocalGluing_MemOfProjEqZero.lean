-- Prove2me | Definitions.hex_22.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_MemOfProjEqZero
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_MemOfProjEqZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:45:12.636122+00:00
-- url     : https://prove2.me/theorems/225fc7af-84c3-48e7-aee1-56ae8b75d629
-- title:
--   Mem Of Proj Eq Zero
-- statement:
--   Definitions and structural lemmas for Mem Of Proj Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalGluing/MemOfProjEqZero.lean

import Definitions.hex_a1.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGluing_LocGlueOfPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
namespace PI.LocHerm.Glue
section Basic
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
def hlin (u : V) : V →ₗ[E] E where
  toFun v := H.h v u
  map_add' a b := H.h_add_left a b u
  map_smul' a v := by rw [H.h_smul_left]; rfl
end Basic
section Proj
variable {E : Type} [CommRing E] {V : Type} [AddCommGroup V] [Module E V]
end Proj
end PI.LocHerm.Glue


