-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.ColumnAntisymmetry.deg_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T11:33:08.889905+00:00
-- url     : https://prove2.me/submissions/b4f693b3-adc3-4f99-8a63-0d394f542e0f

import Definitions.hex_50.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PColAntiB
import Definitions.hex_9b.hex_0d.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PColAntiA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open PositivityTheory.Rg.Cz.ColumnAntisymmetry
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
variable {m : ℕ} {E : Fin n → Fin n → Module.End ℂ M}
namespace PositivityTheory.Rg.Cz.ColumnAntisymmetry
theorem _root_.solution {d : ℕ} {g : Module.End ℂ (TV n M (Fin m))} (h : Deg E d g) :
    ∀ d', d ≤ d' → Deg E d' g := by
  induction h with
  | one d => intro d' _; exact Deg.one d'
  | add _ _ ih1 ih2 => intro d' h; exact Deg.add (ih1 d' h) (ih2 d' h)
  | smul c _ ih => intro d' h; exact Deg.smul c (ih d' h)
  | @om d g p _ ih =>
    intro d' h
    obtain ⟨k, rfl⟩ : ∃ k, d' = k + 1 := ⟨d' - 1, by omega⟩
    exact Deg.om p (ih k (by omega))
  | perm σ _ ih => intro d' h; exact Deg.perm σ (ih d' h)
end PositivityTheory.Rg.Cz.ColumnAntisymmetry
