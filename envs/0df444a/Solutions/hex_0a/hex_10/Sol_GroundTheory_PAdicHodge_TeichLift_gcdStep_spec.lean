-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.gcdStep_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:48:52.554089+00:00
-- url     : https://prove2.me/submissions/a95b45fa-6ab4-4915-85b8-ccbbd12b81a0

import Mathlib
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (k : ℕ) (S : T.GcdSt ρ0) :
    S.x = T.ptProd ρ0 (T.gcdStep hRE k S).1 * (T.gcdStep hRE k S).2.x ∧
      S.y = T.ptProd ρ0 (T.gcdStep hRE k S).1 * (T.gcdStep hRE k S).2.y ∧
      (∀ P ∈ (T.gcdStep hRE k S).1, annLo ρ0 k ≤ T.ptRad P.1 ∧ T.ptRad P.1 ≤ annHi ρ0 k) ∧
      ∀ Q : T.Pt, ∀ hQ : annLo ρ0 k ≤ T.ptRad Q.1 ∧ T.ptRad Q.1 ≤ annHi ρ0 k,
        ¬ (T.ptEval Q.2 (hQ.2.trans (annHi_lt k).le) (T.gcdStep hRE k S).2.x = 0 ∧
          T.ptEval Q.2 (hQ.2.trans (annHi_lt k).le) (T.gcdStep hRE k S).2.y = 0) := by
  have h := T.exists_stage hRE (annLo_pos (ρ0 := ρ0) k) (annLo_le k) (annHi_lt k) S.hx S.hy
  have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.2⟩
end GroundTheory.PAdicHodge.TeichLift
