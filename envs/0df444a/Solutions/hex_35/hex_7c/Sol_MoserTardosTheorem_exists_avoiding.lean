-- Prove2me | solution 1 for MoserTardosTheorem.exists_avoiding
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:54:30.779077+00:00
-- url     : https://prove2.me/submissions/d8bc08bc-9f26-468d-9beb-cdc89b738059

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
public import Theorems.hex_b3.hex_30.Thm_MoserTardos_Inst_exists_avoiding


set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}
variable [Fintype ι] [DecidableEq ι] [Fintype α]
namespace MoserTardosTheorem
theorem _root_.solution (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (hdep : ∀ j (ω ω' : ι → α), (∀ i ∈ vbl j, ω i = ω' i) → (ev j ω ↔ ev j ω'))
    {P : ι → α → ℝ} (hP : IsPMF P) (a₀ : α) {x : Fin n → ℝ} (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j < 1) (hlll : ∀ j, pProb P (ev j) ≤ x j * ∏ k ∈ nbr vbl j, (1 - x k)) :
    ∃ ω : ι → α, ∀ j, ¬ ev j ω := (inst vbl ev hdep).exists_avoiding hP a₀ hx0 hx1 hlll
end MoserTardosTheorem
