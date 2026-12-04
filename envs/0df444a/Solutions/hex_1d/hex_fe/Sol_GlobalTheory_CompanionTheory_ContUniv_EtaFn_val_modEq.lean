-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.EtaFn.val_modEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:19:08.510485+00:00
-- url     : https://prove2.me/submissions/c29b3fb6-33eb-484e-a7a9-c2ae53e67c3b

import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_9d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousEpsilonPower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv GlobalTheory.CompanionTheory.ContUniv.EtaFn
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContUniv.EtaFn
theorem _root_.solution {m m' : ℕ} (h : m ≤ m') (z : ℤ_[l]) :
    (PadicInt.toZModPow m' z).val ≡ (PadicInt.toZModPow m z).val [MOD l ^ m] := by
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, ZMod.natCast_zmod_val,
    PadicInt.cast_toZModPow _ _ h]
end GlobalTheory.CompanionTheory.ContUniv.EtaFn
