-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReorderRev.exists_append_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:39.438166+00:00
-- url     : https://prove2.me/submissions/3862ed47-9ca8-404b-a80e-74376bfe46aa

import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_91.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquiv
import Definitions.hex_9f.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductPermEquiv
import Theorems.hex_31.hex_fd.Thm_GlobalTheory_CompanionTheory_ReorderRev_append_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReorderRev
variable {α : Type*} {h : ℕ}
namespace GlobalTheory.CompanionTheory.ReorderRev
theorem _root_.solution {p s : ℕ} (y : Fin (p + (2 + s)) → α) (i j : Fin (p + (2 + s)))
    (hp : (i : ℕ) = p) (hij : (j : ℕ) = i + 1) :
    ∃ (P : Fin p → α) (S : Fin s → α), y = Fin.append P (Fin.append ![y i, y j] S) ∧
      y ∘ Equiv.swap i j = Fin.append P (Fin.append ![y j, y i] S) :=
  ⟨_, _, append_decomp y i j hp hij⟩
end GlobalTheory.CompanionTheory.ReorderRev
