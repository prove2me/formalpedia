-- Prove2me | solution 1 for GlobalTheory.LoopC.RowSplit.XLam_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:32:31.691077+00:00
-- url     : https://prove2.me/submissions/1c902692-3667-4e0e-be05-9153a003701d

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowSplit
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
namespace GlobalTheory.LoopC.RowSplit
theorem _root_.solution {T : E} (F : LFlag S r T) (Λ : Submodule (𝓞 E) S.V) (n : S.V ≃ₗ[E] S.V)
    (hn : ∀ x ∈ Xsp F, n x = x) : XLam (Formalism.HermitianLatticesTheory.gmap n Λ) F = XLam Λ F := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, hyx⟩, hx⟩
    have : y = x := n.injective ((show n y = x from hyx).trans (hn x hx).symm)
    exact ⟨this ▸ hy, hx⟩
  · rintro ⟨hx, hx'⟩
    exact ⟨⟨x, hx, hn x hx'⟩, hx'⟩
end GlobalTheory.LoopC.RowSplit
