-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.DM_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:56:55.417636+00:00
-- url     : https://prove2.me/submissions/f3bec229-873e-41c6-a1ca-8ceac666e5c1

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
import Theorems.hex_91.hex_a7.Thm_PositivityTheory_RgUd_Prod_Asm_dHom_id
import Theorems.hex_84.hex_22.Thm_PositivityTheory_RgUd_Prod_Asm_castHom_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.Asm
theorem _root_.solution (ψ : AddChar k Circle) (j : ℕ) {N n : ℕ} (e : N = n + j) {X : GRep k N}
    (f : X.ρ.IntertwiningMap X.ρ) (h : ∀ v, f v = v) (x : (derivB ψ j (X.cast e)).V) : DM ψ j e f x = x :=
  dHom_id ψ j _ (castHom_id e f h) x
end PositivityTheory.RgUd.Prod.Asm
