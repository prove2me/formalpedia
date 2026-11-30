-- Prove2me | solution 1 for GlobalTheory.Mem.TruePeriods.lamConj_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:13:54.949074+00:00
-- url     : https://prove2.me/submissions/3d4496bf-97ef-4091-bbce-ef3b26615a0f

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Retie
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EisGEqZeroOfInfinite
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_46.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemInvMulDifferent
import Definitions.hex_7b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodPairBaseLat
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Theorems.hex_2d.hex_ee.Thm_GlobalTheory_LatticeInvariants_exists_periodPair_of_invariants
import Theorems.hex_71.hex_9a.Thm_GlobalTheory_LatticeInvariants_invariants_dictionary
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.Mem.Per GlobalTheory.Glob
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TruePeriods
variable {D : D7} {δ : ℂ} {M : IntermediateField ℚ ℂ}
namespace GlobalTheory.Mem.TruePeriods
theorem _root_.solution {Λ : AddSubgroup ℂ} (h : TaylorLogMetric.discr Λ = 1) (h2 : g2 Λ ∈ M) (h3 : g3 Λ ∈ M) (ρ : M →ₐ[ℚ] ℂ) :
    g2 (lamConj M ρ Λ) = ρ ⟨_, h2⟩ ∧ g3 (lamConj M ρ Λ) = ρ ⟨_, h3⟩ ∧ TaylorLogMetric.discr (lamConj M ρ Λ) = 1 := by
  have h1 : ρ ⟨_, h2⟩ ^ 3 - 27 * ρ ⟨_, h3⟩ ^ 2 = 1 := by
    have : (⟨_, h2⟩ : M) ^ 3 - 27 * (⟨_, h3⟩ : M) ^ 2 = 1 := Subtype.ext h
    have e := congrArg ρ this
    rwa [map_sub, map_mul, map_pow, map_pow, map_ofNat, map_one] at e
  obtain ⟨L, e2, e3⟩ := GlobalTheory.LatticeInvariants.exists_periodPair_of_invariants (a := ρ ⟨_, h2⟩) (b := ρ ⟨_, h3⟩)
    (by rw [h1]; exact one_ne_zero)
  have hd := GlobalTheory.LatticeInvariants.invariants_dictionary L L.lattice.toAddSubgroup (fun _ => Iff.rfl)
  have l2 : liftM M (g2 Λ) = ⟨_, h2⟩ := dif_pos h2
  have l3 : liftM M (g3 Λ) = ⟨_, h3⟩ := dif_pos h3
  have hs := Classical.epsilon_spec (p := fun Λ' : AddSubgroup ℂ =>
    g2 Λ' = ρ (liftM M (g2 Λ)) ∧ g3 Λ' = ρ (liftM M (g3 Λ)))
    ⟨L.lattice.toAddSubgroup, by rw [hd.1, e2, l2], by rw [hd.2.1, e3, l3]⟩
  have a2 : g2 (lamConj M ρ Λ) = ρ ⟨_, h2⟩ := hs.1.trans (by rw [l2])
  have a3 : g3 (lamConj M ρ Λ) = ρ ⟨_, h3⟩ := hs.2.trans (by rw [l3])
  exact ⟨a2, a3, by rw [TaylorLogMetric.discr, a2, a3, h1]⟩
end GlobalTheory.Mem.TruePeriods
