-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.EtaFn.le_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:41:23.484398+00:00
-- url     : https://prove2.me/submissions/7c143ec4-dc1e-46eb-989b-684af4fa8b10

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
variable {S : Type} [CommRing S] {l : ℕ} [Fact l.Prime] {ϖ x : S}
namespace GlobalTheory.CompanionTheory.ContUniv.EtaFn
theorem _root_.solution (k : ℕ) : k ≤ l ^ k := (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le
end GlobalTheory.CompanionTheory.ContUniv.EtaFn
