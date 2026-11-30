-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.segPPB_paths
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:29:37.881988+00:00
-- url     : https://prove2.me/submissions/957c6483-063e-4c38-bc31-b14746adb19a

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hB1 : Formalism.MainNotions.CovariantDegrees.RotatedSumBound D) [NeZero r] {K : ℕ} [NeZero K]
    (hK : segN F j + r ≤ K) (m : ℤ → ℤ) (th : ℤ → ℝ) (B : Fin (segN F j) → ℕ)
    (q : (Fin (segN F j + 1) → Fin r → ℤ) × (Fin (segN F j + 1) → Fin K → ℤ))
    (hq : q ∈ segPPB F j K m th B) :
    ∃ b' b'' : Fin (segN F j) → ℕ, b' + b'' = B ∧ (∃ P1 : PPath r (segN F j) (segLL F j) b', P1.mu = q.1) ∧
      ∃ P2 : PPath K (segN F j) (segLL F j) b'', P2.mu = q.2 := by
  obtain ⟨b', b'', hs, h1, h2, -⟩ := (hB1 (segN F j) r K (segLL F j) B hK q.1 q.2).mp hq.1
  exact ⟨b', b'', funext hs, h1, h2⟩
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
