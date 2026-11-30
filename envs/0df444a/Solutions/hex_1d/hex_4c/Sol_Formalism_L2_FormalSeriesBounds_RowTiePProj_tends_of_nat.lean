-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePProj.tends_of_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:01:27.969488+00:00
-- url     : https://prove2.me/submissions/2ad9c8a4-68c5-497a-9204-8a1ef5e81fdb

import Definitions.hex_b8.hex_2e.Def_Formalism_LocalToGlobal_CharacterGerms_EndomorphismLimitIntegral
import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePProj
open PartialDerivEval RowTiePE0
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.RowTiePProj
theorem _root_.solution {s : ℕ → C} {x : C} (h : ∀ N : ℕ, ∃ n0 : ℕ, ∀ n ≥ n0, V.Ge N (x - s n)) : Tends V s x := by
  intro w
  obtain ⟨n0, hn⟩ := h ⌈w⌉₊
  refine ⟨n0, fun n hn' => ?_⟩
  have h1 := hn n hn'
  unfold VF.Ge at h1 ⊢
  exact le_trans (WithTop.coe_le_coe.mpr (Nat.le_ceil w)) h1
end Formalism.L2.FormalSeriesBounds.RowTiePProj
