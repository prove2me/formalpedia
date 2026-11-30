-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CosieveBC.tens_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:50:07.882623+00:00
-- url     : https://prove2.me/submissions/452620dd-709f-42e2-963f-edda0d6b20a2

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
import Definitions.hex_15.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BalancedLiftTmul
import Theorems.hex_5f.hex_56.Thm_GlobalTheory_CompanionTheory_CosieveBC_balanced_lift_tmul
import Theorems.hex_f9.hex_c6.Thm_GlobalTheory_CompanionTheory_CosieveBC_gmap_single
import Theorems.hex_18.hex_01.Thm_GlobalTheory_CompanionTheory_CosieveBC_hom_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
universe w w'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosieveBC
variable (R : Type) [CommRing R] {ι : Type} {N : ι → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable {R}
variable {M : ι → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {P : Type w'} [AddCommGroup P]
variable [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.CosieveBC
theorem _root_.solution {p : ∀ i, N i → M i → P} (hp : Bal R p) :
    Tens R (N := N) (M := M) (M' := P) p ↔ Function.Bijective (gmap hp) := by
  constructor
  · rintro ⟨g, hg⟩
    have e : g.toAddMonoidHom = gmap hp := hom_ext fun i n x => by
      rw [gmap_single, balanced_lift_tmul]
      exact hg i n x
    rw [← e]
    exact g.bijective
  · intro h
    refine ⟨AddEquiv.ofBijective (gmap hp) h, fun i n x => ?_⟩
    change gmap hp _ = _
    rw [gmap_single, balanced_lift_tmul]
end GlobalTheory.CompanionTheory.CosieveBC
