-- Prove2me | Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T05:04:28.336781+00:00
-- url     : https://prove2.me/theorems/5e586c80-b291-506e-a8ff-fd8ae3979ef3
-- title:
--   Seg Defs
-- statement:
--   Definitions and structural lemmas for Seg Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/ZelevinskyJacquet/FineJacquetModules/SegDefs.lean

import Mathlib
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
namespace Zc.Seg
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def dec (Δ : Segment k) : Fin Δ.len → IrrGL k := fun a => Δ.term (Fin.rev a)
def concat {s : ℕ} (c : Fin s → ℕ) (x : ∀ a, Fin (c a) → IrrGL k) : Fin (∑ a, c a) → IrrGL k :=
  fun i => x (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2
def FineJac (Δ : Segment k) : Prop :=
  ∀ {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsLSeg Δ π →
    (∀ hd : ∑ a, (dec Δ a).1 = N, jm (dec Δ) hd π = 1) ∧
    ∀ (c : ℕ) (y : Fin c → IrrGL k) (hy : ∑ a, (y a).1 = N), (∀ a, (y a).IsCusp) → 1 ≤ jm y hy π →
      ∃ h : c = Δ.len, ∀ a, y a = dec Δ (Fin.cast h a)
end Zc.Seg
end


