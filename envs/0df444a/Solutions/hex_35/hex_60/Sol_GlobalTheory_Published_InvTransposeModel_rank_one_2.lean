-- Prove2me | solution 2 for GlobalTheory.Published.InvTransposeModel.rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:54:15.972598+00:00
-- url     : https://prove2.me/submissions/3424ace3-0cdc-4784-aa6f-450d6cdaaa62

import Mathlib
import Definitions.hex_d8.hex_d9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GelfandKazhdanDual_95b1c2ca7179b087
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Definitions.hex_c3.hex_f9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__NotPairedId_4a8da4550ff712ff
import Theorems.hex_11.hex_86.Thm_GlobalTheory_ContraPair_Model_paired_invTOp
import Theorems.hex_e9.hex_dc.Thm_GlobalTheory_CuspRep_RankOne_exists_eq_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.ContraPair.Model
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.InvTransposeModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.Published.InvTransposeModel
theorem _root_.solution (π : CuspSub E 1) : Paired π π invTOp := by
  obtain ⟨χ, rfl⟩ := RankOne.exists_eq_twist π
  exact paired_invTOp le_rfl χ
end GlobalTheory.Published.InvTransposeModel
