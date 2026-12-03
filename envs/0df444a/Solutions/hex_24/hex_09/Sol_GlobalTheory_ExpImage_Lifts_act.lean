-- Prove2me | solution 1 for GlobalTheory.ExpImage.Lifts.act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:05:47.124876+00:00
-- url     : https://prove2.me/submissions/b981ae1f-b960-4718-840d-4411cb5f1709

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Theorems.hex_e2.hex_18.Thm_GlobalTheory_ExpImage_io_act
import Theorems.hex_85.hex_d6.Thm_GlobalTheory_ExpImage_io_injective
import Theorems.hex_b0.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_io_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpImage
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
variable {AI} {K : FinExt l}
namespace GlobalTheory.ExpImage
namespace Lifts
theorem _root_.solution {w : Ainf l} {c : ↥(K0 K)} (h : Lifts AI K w c) {g : GQ l}
    (hg : g ∈ (K0 K).fixingSubgroup) : AI.actW g w = w := by
  apply io_injective AI
  rw [io_act, h.io_eq, P.actQdR_Om]
  exact congrArg (oB P) (hg c)
end Lifts
end GlobalTheory.ExpImage
