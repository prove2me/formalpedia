-- Prove2me | Definitions.hex_a8.hex_83.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_NmK
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_NmK
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:16:15.973019+00:00
-- url     : https://prove2.me/theorems/a88318ab-92e9-505d-9733-fc2cc59cb785
-- title:
--   Nm K
-- statement:
--   Definitions and structural lemmas for Nm K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/NmK.lean

import Mathlib
import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_2b.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_IsFirstChernThickening
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.Pb.Kap
section NM
variable {O A A' : Type} [CommRing O] [CommRing A] [CommRing A'] [Algebra O A] [Algebra O A'] {I : Ideal A} {I' : Ideal A'}
  (γ : DividedPowers I) (γ' : DividedPowers I') {X X' : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O))
  (q' : X' ⟶ Spec (CommRingCat.of O))
def nmK (σ : A →+* A') (hσ : IsDPMorphism γ γ' σ) (hO : ∀ a, σ (algebraMap O A a) = algebraMap O A' a) (u : X' ⟶ X)
    (hu : u ≫ q = q') : NMor γ q (κA O I) γ' q' (κA O I') σ where
  hI := hσ
  u := u
  g := RingHom.id O
  hu := by rw [hu, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  hκ a r h := by
    have h1 : algebraMap O A a - r ∈ I := Ideal.Quotient.eq.1 h
    have h2 : σ (algebraMap O A a - r) ∈ I' := hσ.1 (Ideal.mem_map_of_mem σ h1)
    rw [map_sub, hO] at h2
    exact Ideal.Quotient.eq.2 h2
end NM
end CrystallineSemistableComparison.Pb.Kap


