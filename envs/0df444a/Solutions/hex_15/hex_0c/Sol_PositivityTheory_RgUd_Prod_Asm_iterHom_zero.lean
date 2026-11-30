-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.iterHom_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:54:02.660218+00:00
-- url     : https://prove2.me/submissions/8fa62903-69fa-4756-acad-bdcd893bea4f

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
import Theorems.hex_0b.hex_a2.Thm_PositivityTheory_RgUd_Prod_Asm_twHom_zero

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
namespace PositivityTheory.RgUd.Prod.Asm
theorem _root_.solution (ψ : AddChar k Circle) : ∀ (j : ℕ) {n : ℕ} {τ τ' : MRep k (n + j)}
    (f : τ.ρ.IntertwiningMap τ'.ρ), (∀ v, f v = 0) → ∀ x, iterHom ψ j f x = 0
  | 0, _, _, _, _, h, x => h x
  | j + 1, _, _, _, f, h, x => solution ψ j (phiHom ψ f) (twHom_zero _ _ _ _ f h) x
end PositivityTheory.RgUd.Prod.Asm
