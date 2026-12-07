-- Prove2me | solution 1 for GlobalTheory.FunObj.SqNum.exists_isBottom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:10:17.517697+00:00
-- url     : https://prove2.me/submissions/8be944ea-fde1-473c-b9cd-d38f3ab9d2a4

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeUNuInv
import Definitions.hex_be.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBetaInvHeckeU
import Definitions.hex_f4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeUAlphaH
import Definitions.hex_5e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomPairBigMemberReferenceTupleStatement
import Definitions.hex_a1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomPairSmallMemberReferenceTupleStatement
import Definitions.hex_dc.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CondEIsCoprimeHalfDifferent
import Definitions.hex_0e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsBottomOfIsCoprime
import Theorems.hex_58.hex_42.Thm_GlobalTheory_FunObj_SqNum_exists_isBottom_of_isCoprime
import Theorems.hex_8f.hex_bf.Thm_GlobalTheory_FunObj_StdDatum_HalfDiff_condE_isCoprime_halfDifferent
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T}
namespace GlobalTheory.FunObj.SqNum
theorem _root_.solution (hL : L.Is μ₀) (G : GridData L sc) (hq : Nat.Coprime D.host.pde (D.host.QS * D.host.q) ∧ Nat.Coprime D.host.pde' (D.host.QS * D.host.q)) :
    ∃ δ t0 : ℂ, ∀ i j : Fin D.R.m, ∃ P P' : GlobalTheory.NormSum.Pair D ⊤ δ t0 (levQ G.pl),
      IsBottom G μ₀ i j (condE G.pl) P P' :=
  exists_isBottom_of_isCoprime hL G (GlobalTheory.FunObj.StdDatum.HalfDiff.condE_isCoprime_halfDifferent G.pl hq).1
    (GlobalTheory.FunObj.StdDatum.HalfDiff.condE_isCoprime_halfDifferent G.pl hq).2
end GlobalTheory.FunObj.SqNum
