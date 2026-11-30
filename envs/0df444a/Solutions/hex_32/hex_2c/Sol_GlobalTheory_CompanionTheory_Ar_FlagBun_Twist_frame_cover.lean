-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.frame_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:40:40.834041+00:00
-- url     : https://prove2.me/submissions/1b1b9f6c-d81f-4c0e-a1d9-179881ba6b78

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
import Theorems.hex_d0.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_chart_prime
import Theorems.hex_dc.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_chart_point
import Theorems.hex_66.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_chart_nbhd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
theorem _root_.solution (h : CoordTie ℤ ξ x) {L : Lat ξ E} {r : ℕ} {V : Submodule Ω E} (hL : L.IsVB r V)
    {c : κ} (hc : x c ≠ 0) :
    ∃ S : Finset (chartR x c), (∀ q : Cpt ξ, InChart ξ x c q → ∃ s ∈ S, unitAt ξ q (s : Ω)) ∧
      ∀ s ∈ S, ∃ b : Fin r → E, LinearIndependent Ω b ∧
        ∀ q : Cpt ξ, InChart ξ x c q → unitAt ξ q (s : Ω) → L.IsFrameAt b q := by
  classical
  let G : Set (chartR x c) := {s | ∃ b : Fin r → E, LinearIndependent Ω b ∧
    ∀ q : Cpt ξ, InChart ξ x c q → unitAt ξ q (s : Ω) → L.IsFrameAt b q}
  have hG : Ideal.span G = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hGM⟩ := (Ideal.span G).exists_le_maximal hne
    obtain ⟨q, hqc, f1, -⟩ := chart_prime h hc M hM.isPrime
    obtain ⟨W, hW, b, -, hb⟩ := hL q (Set.mem_univ _)
    obtain ⟨s, hs, hsW⟩ := chart_nbhd h hc q hqc W hW
    have hsG : s ∈ G := ⟨b, (hb q (Set.mem_univ _) hW).1,
      fun q' hq' hu => hb q' (Set.mem_univ _) (hsW q' hq' hu)⟩
    exact (f1 s).1 (hGM (Ideal.subset_span hsG)) hs
  obtain ⟨S, hSG, hS⟩ := (Ideal.span_eq_top_iff_finite G).1 hG
  refine ⟨S, fun q hqc => ?_, fun s hs => hSG hs⟩
  obtain ⟨Q, hQ, f⟩ := chart_point h hc q hqc
  by_contra hn
  push_neg at hn
  have : Ideal.span (S : Set (chartR x c)) ≤ Q := Ideal.span_le.2 fun s hs => (f s).2 (hn s hs)
  rw [hS] at this
  exact hQ.ne_top (top_le_iff.1 this)
end GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
