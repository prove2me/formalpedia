-- Prove2me | solution 1 for Montgomery.SplitOK.append
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:19:07.182207+00:00
-- url     : https://prove2.me/submissions/599a7e09-a710-450f-9c6f-b66cb2ba44a9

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
namespace SplitOK
theorem _root_.solution {v : V} {j : Fin r} {𝒜₁ 𝒜₂ : List ((Fin r → V) × ℝ)}
    {ℬ₁ ℬ₂ : List (V × V × ℝ)} (h₁ : SplitOK G part v j 𝒜₁ ℬ₁)
    (h₂ : SplitOK G part v j 𝒜₂ ℬ₂) : SplitOK G part v j (𝒜₁ ++ 𝒜₂) (ℬ₁ ++ ℬ₂) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    exacts [h₁.1 p hp, h₂.1 p hp]
  · rcases List.mem_append.1 hp with hp | hp
    exacts [h₁.2 p hp, h₂.2 p hp]
end SplitOK
end Montgomery
