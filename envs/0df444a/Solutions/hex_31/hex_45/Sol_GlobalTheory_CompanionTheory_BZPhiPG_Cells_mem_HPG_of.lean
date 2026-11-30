-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.Cells.mem_HPG_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:45:23.306282+00:00
-- url     : https://prove2.me/submissions/89a9fe4f-e1f9-4e8a-ab8e-f0c1116a1c47

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Theorems.hex_77.hex_be.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Cells_ePG_true_val
import Theorems.hex_b1.hex_54.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Cells_ePG_false_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Cells
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.Cells
theorem _root_.solution {I T : ℕ} (g : Mir k (I + T))
    (h : ∀ (x : Fin T) (y : Fin I), (g : GL (Fin (I + T + 1)) k).val
        (Fin.castSucc (⟨I + x, by omega⟩ : Fin (I + T))) (Fin.castSucc (⟨y, by omega⟩ : Fin (I + T))) = 0)
    (h' : ∀ x : Fin T, (g : GL (Fin (I + T + 1)) k).val
        (Fin.castSucc (⟨I + x, by omega⟩ : Fin (I + T))) (Fin.last (I + T)) = 0) :
    g ∈ HPG k I T := by
  show (g : GL (Fin (I + T + 1)) k) ∈ parab k (ePG I T)
  refine mem_parab_iff.2 ?_
  rintro (_ | _) (_ | _) a b hab
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · have ea : ePG I T ⟨true, a⟩ = Fin.castSucc ⟨I + a.1, by have := a.2; change a.1 < T at this; omega⟩ :=
      Fin.ext (ePG_true_val I T a)
    induction b using Fin.lastCases with
    | last =>
      rw [ea, ePG_false_last]
      exact h' a
    | cast y =>
      have eb : ePG I T ⟨false, Fin.castSucc y⟩ = Fin.castSucc ⟨y, by omega⟩ := Fin.ext (ePG_false_val I T y)
      rw [ea, eb]
      exact h a y
  · exact absurd hab (by decide)
end GlobalTheory.CompanionTheory.BZPhiPG.Cells
