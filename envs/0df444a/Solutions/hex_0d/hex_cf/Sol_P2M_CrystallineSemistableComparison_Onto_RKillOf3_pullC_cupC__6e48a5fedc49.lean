-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_Onto_RKillOf3_pullC_cupC__6e48a5fedc49
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:23:49.411619+00:00
-- url     : https://prove2.me/submissions/69392d3b-ae3a-4faf-9dde-1a60ceb0e259

import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_c0.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_ClsZeroOfNull
import Theorems.hex_bf.hex_b9.Thm_CrystallineSemistableComparison_Onto_RKillOf3_pullC_cupC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.RKillOf3
open Pb HT CH
universe u v w
variable {K : Type} [Field K] {Z Y : Scheme.{0}}
theorem solution {p : Z ⟶ Spec (CommRingCat.of K)} {q : Y ⟶ Spec (CommRingCat.of K)} (u : Y ⟶ Z) (hu : u ≫ p = q)
    {a a' c i j n : ℕ} (ha : a + a' = c) (h : i + j = n) (f : CH.Cn (G p a) i) (g : CH.Cn (G p a') j) :
    pullC u hu c n (cupC p ha h f g) = cupC q ha h (pullC u hu a i f) (pullC u hu a' j g) := by
  exact pullC_cupC (smS u hu) _ _ _ _ _ _ _ _ h f g
