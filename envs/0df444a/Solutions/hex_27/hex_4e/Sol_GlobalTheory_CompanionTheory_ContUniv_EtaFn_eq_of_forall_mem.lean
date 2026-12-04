-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.EtaFn.eq_of_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:08:53.605464+00:00
-- url     : https://prove2.me/submissions/82f0c797-366f-447a-89ec-5edd653b4e2b

import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_9d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousEpsilonPower
import Theorems.hex_98.hex_f0.Thm_GlobalTheory_CompanionTheory_ContUniv_EtaFn_span_pow_le
import Theorems.hex_27.hex_5a.Thm_GlobalTheory_CompanionTheory_ContUniv_EtaFn_le_pow
import Theorems.hex_2d.hex_e0.Thm_GlobalTheory_CompanionTheory_ContUniv_Tends_unique
import Theorems.hex_79.hex_3b.Thm_GlobalTheory_CompanionTheory_ContUniv_tends_const
import Theorems.hex_53.hex_f3.Thm_GroundTheory_PAdicHodge_IsAdicSum_unique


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
theorem _root_.solution [IsHausdorff (Ideal.span {ϖ}) S] {a b : S}
    (h : ∀ m, a - b ∈ Ideal.span {ϖ ^ l ^ m}) : a = b :=
  Tends.unique (ϖ := ϖ) (x := fun _ => a) (tends_const a)
    fun k => ⟨0, fun _ _ => span_pow_le (le_pow (l := l) k) (h k)⟩
end GlobalTheory.CompanionTheory.ContUniv.EtaFn
