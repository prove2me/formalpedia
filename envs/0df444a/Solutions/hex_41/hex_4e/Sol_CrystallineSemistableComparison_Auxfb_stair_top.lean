-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfb.stair_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:54:02.027798+00:00
-- url     : https://prove2.me/submissions/a300b598-7a82-4e1d-95fc-34e3c6b44181

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_77.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexFlipIsomorphismStatement
import Definitions.hex_81.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatTransUpToSqPullbackStatement
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Theorems.hex_e2.hex_92.Thm_P2M_CrystallineSemistableComparison_Auxfb_Dmem__3d5ec6e81b02
import Theorems.hex_03.hex_f4.Thm_CrystallineSemistableComparison_Auxfb_stair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfb
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.Auxfb
theorem _root_.solution (K : DCx.{w} R) (s : R) (N : ℕ)
    (hex : ∀ p q, p + q + 1 = N → ExactUpTo s (K.dv p q) (K.dv p (q + 1)))
    (x : ∀ p q, K.X p q) (hx : x ∈ K.T N) (hD : ∀ p q, K.D x p (q + 1) = 0) :
    ∃ y : ∀ p q, K.X p q, (∀ p q, p + q + 1 ≠ N → y p q = 0) ∧
      s ^ N • x - K.D y = K.sgl N 0 ((s ^ N • x - K.D y) N 0) := by
  obtain ⟨y, hy, hs⟩ := stair K s N hex x hx hD N le_rfl
  refine ⟨y, hy, ?_⟩
  have hT : s ^ N • x - K.D y ∈ K.T N := Submodule.sub_mem _ (Submodule.smul_mem _ _ hx) (Dmem' K N y hy)
  funext p q
  by_cases h : p = N ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h; rw [K.sgl_self]
  · rw [K.sgl_ne _ (by omega)]
    rcases q with _ | q
    · exact hT p 0 (by omega)
    · exact hs p (q + 1) (by omega)
end CrystallineSemistableComparison.Auxfb
