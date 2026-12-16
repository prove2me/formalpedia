-- Prove2me | solution 1 for GlobalTheory.PenPsiInv.atNL_inX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:52:23.823769+00:00
-- url     : https://prove2.me/submissions/d3e16cf3-e26d-4df1-a6ab-fb1e8600816c

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiDatumAgreeColumnDatumAtTypePrime
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_d7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowCharacterIdAddQSmulLatticePreservingEqOne
import Definitions.hex_b2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiAtCongInvariant
import Definitions.hex_30.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupModTypePrime
import Definitions.hex_da.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PenultimateDatumUnchangedFramesCongruentOne
import Theorems.hex_34.hex_50.Thm_GlobalTheory_QNormal_inX_apply
import Theorems.hex_29.hex_4d.Thm_PI_OneCosetSharp_W_inX_apply
import Theorems.hex_fe.hex_85.Thm_PI_UnfoldEquiv_UnitaryGroupMassFormula_inX_apply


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
theorem _root_.solution {n : ℕ} (c : ℕ) (w : Fin n → E) : atNL E (n + c) n (Loc.inX E n c w) = 0 := by
  unfold atNL
  split_ifs with h
  · rw [LinearMap.proj_apply, inX_apply, dif_neg (lt_irrefl n)]
  · rfl
end GlobalTheory.PenPsiInv
