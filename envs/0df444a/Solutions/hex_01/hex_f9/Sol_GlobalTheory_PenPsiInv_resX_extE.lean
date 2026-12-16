-- Prove2me | solution 1 for GlobalTheory.PenPsiInv.resX_extE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:52:42.509043+00:00
-- url     : https://prove2.me/submissions/063bf30d-3c7b-4d28-9129-a89217e71474

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiDatumAgreeColumnDatumAtTypePrime
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_d7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowCharacterIdAddQSmulLatticePreservingEqOne
import Definitions.hex_b2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiAtCongInvariant
import Definitions.hex_30.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupModTypePrime
import Definitions.hex_da.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PenultimateDatumUnchangedFramesCongruentOne
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_0a.hex_99.Thm_GlobalTheory_CongLevel_extE_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.PenPsiInv
open GlobalTheory.CongLevel
variable {E : Type} [Field E]
namespace GlobalTheory.PenPsiInv
theorem _root_.solution {n : ℕ} (c : ℕ) (κ : (Fin n → E) ≃ₗ[E] (Fin n → E)) (v : Fin (n + c) → E) :
    resX c (extE c κ v) = κ (resX c v) := by
  rw [extE_apply, map_add, resX_inX]
  abel
end GlobalTheory.PenPsiInv
