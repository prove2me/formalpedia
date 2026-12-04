-- Prove2me | solution 1 for GlobalTheory.Cyc.Graded.toM_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:16:02.919464+00:00
-- url     : https://prove2.me/submissions/09e98c81-01ac-41c8-bc2d-84ff88086278

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinfStatement
import Definitions.hex_fd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiGradedPieceIsoTwistedOC
import Theorems.hex_1d.hex_36.Thm_GlobalTheory_Cyc_Graded_inclW_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Graded
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.Cyc.Graded
theorem _root_.solution (i : ℤ) (a : Ainf l) :
    toM AI i a ∈ (Mxi (AinfSub l) (xiU AI) (i + 1)).comap (Mxi (AinfSub l) (xiU AI) i).subtype ↔
      AI.ξ ∣ a := by
  have key : ∀ b : Ainf l, ((xiU AI ^ (i + 1) : (WCb l)ˣ) : WCb l) * inclW l b =
      ((xiU AI ^ i : (WCb l)ˣ) : WCb l) * inclW l (AI.ξ * b) := by
    intro b
    rw [zpow_add_one, Units.val_mul, map_mul, mul_assoc]; rfl
  constructor
  · rintro ⟨y, ⟨b, rfl⟩, h⟩
    refine ⟨b, ?_⟩
    have h' : ((xiU AI ^ (i + 1) : (WCb l)ˣ) : WCb l) * inclW l b =
      ((xiU AI ^ i : (WCb l)ˣ) : WCb l) * inclW l a := h
    rw [key] at h'
    exact (inclW_inj ((Units.mul_right_inj _).1 h')).symm
  · rintro ⟨b, rfl⟩
    exact ⟨inclW l b, ⟨b, rfl⟩, key b⟩
end GlobalTheory.Cyc.Graded
