-- Prove2me | Definitions.hex_1f.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_MuMor
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_MuMor
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:50:51.019627+00:00
-- url     : https://prove2.me/theorems/1f58d667-e655-5bd7-a8c0-4043ee2b1dff
-- title:
--   Mu Mor
-- statement:
--   Definitions and structural lemmas for Mu Mor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/MuMor.lean

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Theorems.hex_97.hex_f6.Thm_CrystallineSemistableComparison_Pb_Mid_phiP_cris
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
namespace CrystallineSemistableComparison.Pb.Mid
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : Res l K) {N : ℕ}
abbrev HM (M : Model l K) (n j : ℕ) : Type 1 := CH.H (B.OM (Lm r M n) ((base l).cris n)) j
def muMor (M : Model l K) (n : ℕ) (hT : TeichmullerCongruence r N) :
    CH.Mor (B.OM (Lm r M n) ((base l).cris n)) (B.OM (B.Lc (B.schFn M.p) (okToOC l K) true n) ((base l).cris n))
      (RingHom.id _) :=
  B.omMor (mIn r M n hT) (RingHom.id _) fun _ => rfl
def nuMor (M : Model l K) (n : ℕ) (hT : TeichmullerCongruence r N) :
    CH.Mor (B.OM (B.Lc (B.schFn M.p) (okToOC l K) true n) ((base l).cris n)) (B.OM (Lm r M n) ((base l).cris n)) (phiA l N) :=
  B.omMor (mOut r M n hT) (phiA l N) (phiP_cris n N)
def mu (M : Model l K) (n j : ℕ) (hT : TeichmullerCongruence r N) :
    HM r M n j →ₗ[Acris l] CH.H (B.OM (B.Lc (B.schFn M.p) (okToOC l K) true n) ((base l).cris n)) j :=
  (muMor r M n hT).pull j
def nu (M : Model l K) (n j : ℕ) (hT : TeichmullerCongruence r N) :
    CH.H (B.OM (B.Lc (B.schFn M.p) (okToOC l K) true n) ((base l).cris n)) j →ₛₗ[phiA l N] HM r M n j :=
  (nuMor r M n hT).pull j
end CrystallineSemistableComparison.Pb.Mid


