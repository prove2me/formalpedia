-- Prove2me | solution 1 for Montgomery.SignOK.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:52:30.821021+00:00
-- url     : https://prove2.me/submissions/9b9e3064-5e70-4b71-88c8-b94525526829

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_06.hex_55.Def_Montgomery_Split

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
namespace SignOK
theorem _root_.solution {j : Fin r} {z z' : V → ℝ} (hR : ∀ u, z' u = 0 ∨ 0 < z' u * z u)
    {𝒜 : List ((Fin r → V) × ℝ)} {ℬ : List (V × V × ℝ)} (h : SignOK j z' 𝒜 ℬ) :
    SignOK j z 𝒜 ℬ := by
  refine ⟨fun p hp i hi => ?_, fun p hp => ?_⟩
  · have h1 := h.1 p hp i hi
    rcases hR (p.1 i) with h0 | h2
    · rw [h0, mul_zero] at h1
      exact absurd h1 (lt_irrefl 0)
    · nlinarith [mul_pos h1 h2, sq_nonneg (z' (p.1 i))]
  · obtain ⟨h1, h2, h3⟩ := h.2 p hp
    refine ⟨h1, ?_, ?_⟩
    · rcases hR p.1 with h0 | h4
      · linarith
      · nlinarith
    · rcases hR p.2.1 with h0 | h4
      · linarith
      · nlinarith
end SignOK
end Montgomery
