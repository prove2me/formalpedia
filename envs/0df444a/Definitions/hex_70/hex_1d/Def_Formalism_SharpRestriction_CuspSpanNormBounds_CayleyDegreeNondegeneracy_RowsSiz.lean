-- Prove2me | Definitions.hex_70.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T08:24:14.68051+00:00
-- url     : https://prove2.me/theorems/701d88e8-89ba-59bb-b891-7288ac5c001f
-- title:
--   Rows Siz
-- statement:
--   Definitions and structural lemmas for Rows Siz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsSiz.lean

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Abstract
open Classical
def sumOfSquaredModuli {κ : Type} [Fintype κ] (y : κ → ℂ) : ℝ := ∏ v, ((max 1 (‖y v‖ / 1)) ^ 3)⁻¹
end Abstract
section Gram
variable {D : D7}
def gramEntryFunction (D : D7) (Z : GramM D) (i : Fin (D.R.rS + 1) × Fin (D.R.rS + 1)) : D.what₂.Tau → ℂ :=
  fun τ => ((rhoF D i.1 * rhoF D i.2 : ℝ) : ℂ) * embS D τ (Z i.1 i.2)
def rows_one (N : ℕ) (a : Fin N) : Fin 1 ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun _ => a) (fun x y h => absurd h (by rw [Subsingleton.elim x y]; exact lt_irrefl _))
end Gram
section Reduced
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
end Reduced
end Formalism.MainNotions.BridgeLemma₂
end


