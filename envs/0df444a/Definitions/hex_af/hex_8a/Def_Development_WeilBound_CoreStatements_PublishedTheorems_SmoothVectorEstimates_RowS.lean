-- Prove2me | Definitions.hex_af.hex_8a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_RowS
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_RowS
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:23:01.280134+00:00
-- url     : https://prove2.me/theorems/af8a8677-b9bc-57d3-97dc-47b654783d5e
-- title:
--   Row S
-- statement:
--   Definitions and structural lemmas for Row S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/RowS.lean

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
namespace PositivityTheory.jumpWindows.CornerBlockIndex
variable {ι : Type} {a m : ℕ}
abbrev V (ι : Type) (a m : ℕ) : Type := UnipotentBlockColumnIndex a (m + 1) (m + 1) → ι → ℂ
def mm (hm : m + 1 < a) : Fin a := ⟨m, by omega⟩
def ix (hm : m + 1 < a) (j : Fin a) (hj : (j : ℕ) < m + 1) : UnipotentBlockColumnIndex a (m + 1) (m + 1) :=
  ⟨(j, ⟨m + 1, hm⟩), hj, le_rfl, le_rfl⟩
def t0 (hm : m + 1 < a) : UnipotentBlockColumnIndex a (m + 1) (m + 1) := ix hm (mm hm) (Nat.lt_succ_self m)
def O (ι : Type) (hm : m + 1 < a) : Set (V ι a m) := {x | ∀ i, x (t0 hm) i ≠ 0}
def rowS (hm : m + 1 < a) (x : V ι a m) : Fin a → ι → ℂ :=
  fun j => if h : (j : ℕ) < m + 1 then x (ix hm j h) else 0
def rowT (hm : m + 1 < a) (x : V ι a m) : Fin a → ι → ℂ :=
  fun j => if h : (j : ℕ) < m + 1 then
    (if (j : ℕ) = m then (x (t0 hm))⁻¹ else -(x (ix hm j h) * (x (t0 hm))⁻¹)) else 0
def sM (hm : m + 1 < a) (x : V ι a m) : LieI ι a :=
  Matrix.of.symm ((1 : Matrix (Fin a) (Fin a) (ι → ℂ)).updateRow (mm hm) (rowS hm x))
def sI (hm : m + 1 < a) (x : V ι a m) : LieI ι a :=
  Matrix.of.symm ((1 : Matrix (Fin a) (Fin a) (ι → ℂ)).updateRow (mm hm) (rowT hm x))
def e (ι : Type) (hm : m + 1 < a) : V ι a m := Pi.single (t0 hm) 1
def xi (hm : m + 1 < a) (h : GL (Fin a) (ι → ℂ)) : V ι a m := fun t => h.val (mm hm) t.1.1
end PositivityTheory.jumpWindows.CornerBlockIndex
end


