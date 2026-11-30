-- Prove2me | solution 1 for MoserTardos.Inst.child_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:15:05.658359+00:00
-- url     : https://prove2.me/submissions/9761c2c1-2ca9-44f5-a121-62c10dd26d08

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_04.hex_3b.Thm_MoserTardos_Inst_logAt_of_mem
public import Theorems.hex_29.hex_12.Thm_MoserTardos_Inst_eq_of_lab_dp
public import Theorems.hex_d0.hex_23.Thm_MoserTardos_Inst_par_spec

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable (T : ι → ℕ → α) (s : ℕ)
variable {T s}
variable {j₀ : Fin n}
namespace MoserTardos.Inst
theorem _root_.solution (hs : I.logAt T s = some j₀) {r u₁ u₂ : ℕ} {k : Fin n}
    (h₁ : I.par T s u₁ = some r ∧ I.logAt T u₁ = some k)
    (h₂ : I.par T s u₂ = some r ∧ I.logAt T u₂ = some k) : u₁ = u₂ := by
  obtain ⟨-, -, -, -, hm₁, hd₁⟩ := I.par_spec h₁.1
  obtain ⟨-, -, -, -, hm₂, hd₂⟩ := I.par_spec h₂.1
  refine I.eq_of_lab_dp hs hm₁ hm₂ ?_ (by omega)
  rw [I.logAt_of_mem hs hm₁] at h₁
  rw [I.logAt_of_mem hs hm₂] at h₂
  exact Option.some.inj (h₁.2.trans h₂.2.symm)
end MoserTardos.Inst
