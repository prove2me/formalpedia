-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.x_kills_case_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:33:16.239655+00:00
-- url     : https://prove2.me/submissions/aa7334b9-e859-49fc-b5a7-b483406849db

import Definitions.hex_43.hex_9b.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_StatementA
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
import Definitions.hex_fe.hex_24.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_RegulatorQuotientCaseA
import Theorems.hex_3b.hex_05.Thm_Formalism_RepresentationBoundsCohomology_JN_ceiling_bound_holds
import Theorems.hex_6b.hex_6f.Thm_Formalism_RepresentationBoundsCohomology_N1_wach_top_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution : StatXKillsA := by
  intro ℓ _ A A₀ _ _ _ _ S B Δ _ _ _ IB ι _ pr D₀ D₁ D₂ _ _ _ _ _ _ _ _ _ _ _ _ W₀ W₁ W₂ E M h M₀ H
    ρ₁ ρ₂ D₁' D₂' _ _ _ _ _ _ _ _ V₁ V₂ F J₁ J₂ hℓ hs hR hD a0 a1 a2 b0 b1 b2 c0 c1 c2 hP6 hM hH
    hcard hΔ hρN hρf hρs hF n hn
  obtain ⟨-, -, hinv, -⟩ := wach_top_statement ℤ_[ℓ] A S ι pr D₀ D₁ D₂ W₀ W₁ W₂ E M h M₀ H H hR hD a0 a1 a2 b0 b1
    b2 c0 c1 c2 hP6 hM (fun i => by have := hH i; omega) hH
  obtain ⟨-, -, hw, -, ε₀, -, hjX⟩ := hΔ
  choose w hwu hw using hw
  have h2 : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  have hπ' : IB.j B.X = (IB.j ε₀ * ∏ d : Δ, w d) * S.π ^ (ℓ - 1) := by
    rw [hjX, mul_assoc, ← hcard, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun d _ => hw d
  have hunit : IsUnit ((Fintype.card Δ : ℕ) : ℤ_[ℓ]) := by
    rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]
    have h0 : IsUnit (1 - (ℓ : ℤ_[ℓ])) :=
      IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ PadicInt.prime_p.not_isUnit
    have : (ℓ : ℤ_[ℓ]) - 1 = -(1 - (ℓ : ℤ_[ℓ])) := by ring
    rw [this]
    exact h0.neg
  have hXinv : ∀ d : Δ, d • IB.j B.X = IB.j B.X := (IB.j_range _).2 ⟨_, rfl⟩
  have key := hinv (IB.j B.X) (IB.j ε₀ * ∏ d : Δ, w d) 1 (ℓ - 1) Δ ρ₁ ρ₂ hs (by rw [hℓ, one_mul]) hπ' hunit hρN
    hρf (fun i d x => by rw [hρs, hXinv])
  rw [hℓ, ceiling_bound_holds ℓ H h2] at key
  have hy : ∀ i d, ρ₂ i d (J₂.j n i) = J₂.j n i := (J₂.j_range _).2 ⟨n, rfl⟩
  choose n₁ hn₁ hn₁inv hn₁f using fun i => key i (J₂.j n i) ((J₂.j_N n).1 hn i) (hy i)
  obtain ⟨m, hm⟩ := (J₁.j_range n₁).1 hn₁inv
  refine ⟨m, (J₁.j_N m).2 (fun i => by rw [hm]; exact hn₁ i), J₂.j_inj ?_⟩
  funext i
  rw [hF, hm, hn₁f, J₂.j_smul, map_pow]
end Formalism.RepresentationBoundsCohomology.JN
