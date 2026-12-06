-- Prove2me | solution 2 for GlobalTheory.T.galoisRep_entries_coboundary_complexPadic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:22:24.54561+00:00
-- url     : https://prove2.me/submissions/52ada07b-9f14-4ac0-bcb6-1176b60f0443

import Mathlib
import Definitions.hex_b4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepEntriesCoboundaryComplexPadic
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_78.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepEntriesCoboundaryComplexPadicStatement
import Theorems.hex_66.hex_db.Thm_GlobalTheory_ph_c_cob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (n : Type) [Fintype n] [DecidableEq n] (K : FinExt l) (ρ : ↥(GK K) →* GL n ℚ_[l]) (M : GL n ℂ_[l]), (∀ g : ↥(GK K), (ρ g : Matrix n n ℚ_[l]).map (algebraMap ℚ_[l] ℂ_[l]) * (M : Matrix n n ℂ_[l]).map (Formalism.Per.σC (g : GQ l)) = M) → ∃ b : ℝ, 0 < b ∧ ∀ (H : Subgroup ↥(GK K)) (t : ℝ), 0 < t → (∀ g ∈ H, ∀ i j, ‖((ρ g : Matrix n n ℚ_[l]) - 1) i j‖ ≤ t) → ∀ i j, ∃ y : ℂ_[l], ∀ g ∈ H, ‖Formalism.Per.σC (g : GQ l) y - y - algebraMap ℚ_[l] ℂ_[l] (((ρ g : Matrix n n ℚ_[l]) - 1) i j)‖ ≤ b * t ^ 2 := by
  first | exact @GlobalTheory.ph_c_cob | exact GlobalTheory.ph_c_cob | (intros; apply GlobalTheory.ph_c_cob <;> assumption)
end _root_.GlobalTheory.T
