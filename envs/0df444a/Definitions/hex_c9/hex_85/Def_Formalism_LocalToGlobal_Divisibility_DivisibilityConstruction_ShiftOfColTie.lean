-- Prove2me | Definitions.hex_c9.hex_85.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_ShiftOfColTie
-- name    : Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_ShiftOfColTie
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T14:11:05.469777+00:00
-- url     : https://prove2.me/theorems/c9858fc5-ab9f-5e06-8b49-a67bfba3fce8
-- title:
--   Shift Of Col Tie
-- statement:
--   Definitions and structural lemmas for Shift Of Col Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/ShiftOfColTie.lean

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.L2.DIV Formalism.L2.Indef Formalism.HermitianLatticesTheory
noncomputable section
namespace Formalism.L2.DIV.Cons
variable {D : D7}
def nuOf (L : SizeData₂ D) (u : D.what₂.Word) {d : ℕ} (e : (Fin d → D.what₂.LL) ≃ₗ[D.what₂.LL] (D.div.Nu u).V) :
    Submodule (𝓞 D.what₂.LL) (Fin d → D.what₂.LL) :=
  (L.NuLat u).comap ((e : (Fin d → D.what₂.LL) →ₗ[D.what₂.LL] (D.div.Nu u).V).restrictScalars (𝓞 D.what₂.LL))
end Formalism.L2.DIV.Cons
end


