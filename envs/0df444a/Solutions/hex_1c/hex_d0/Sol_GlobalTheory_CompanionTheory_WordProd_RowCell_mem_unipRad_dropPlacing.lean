-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WordProd.RowCell.mem_unipRad_dropPlacing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:24:50.945464+00:00
-- url     : https://prove2.me/submissions/a030fac8-c2f3-4fd9-b2c3-610cb0fc9814

import Mathlib
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClOfSelf
import Definitions.hex_32.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedProductDropZeroFactors
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_3a.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityOrderEmbedding
import Theorems.hex_db.hex_56.Thm_GlobalTheory_CompanionTheory_WordProd_RowCell_mem_parab_dropPlacing
import Theorems.hex_5c.hex_c9.Thm_GlobalTheory_SmGL_mem_unipRad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M GlobalTheory.CompanionTheory.WordProd
open GlobalTheory.CompanionTheory.FineProd (dropHom)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordProd GlobalTheory.CompanionTheory.WordProd.RowCell
variable {r r' N : ℕ} (d : Fin r → ℕ) (o : Fin r' → Fin r) (ho : StrictMono o)
  (hz : ∀ j, d j ≠ 0 → j ∈ Set.range o)
variable (k : Type) [Field k] (f : (Σ j, Fin (d j)) ≃ Fin N)
namespace GlobalTheory.CompanionTheory.WordProd.RowCell
theorem _root_.solution (g : GL (Fin N) k) :
    g ∈ unipRad k f ↔ g ∈ unipRad k (dropPlacing d o ho hz f) := by
  rw [mem_unipRad, mem_unipRad, ← mem_parab_dropPlacing d o ho hz k f g]
  refine and_congr_right fun _ => ⟨fun h a i j => h (o a) i j, fun h a i j => ?_⟩
  obtain ⟨a, rfl⟩ := hz a (Nat.pos_iff_ne_zero.1 (Fin.pos i))
  exact h a i j
end GlobalTheory.CompanionTheory.WordProd.RowCell
