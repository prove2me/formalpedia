-- Prove2me | solution 1 for MoserTardos.Inst.isDesc_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:35:52.115699+00:00
-- url     : https://prove2.me/submissions/d9b28ba3-c0ed-4b28-9161-16088c753122

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_d0.hex_23.Thm_MoserTardos_Inst_par_spec
public import Theorems.hex_65.hex_30.Thm_MoserTardos_Inst_exists_par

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
theorem _root_.solution {u : ℕ} (hu : I.Mem T s u) : I.IsDesc T s u s := by
  induction h : s - u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    by_cases hus : u = s
    · subst hus
      exact Relation.ReflTransGen.refl
    · obtain ⟨v, hv⟩ := I.exists_par hu hus
      obtain ⟨h1, h2, -, h4, -⟩ := I.par_spec hv
      exact Relation.ReflTransGen.head hv (ih (s - v) (by omega) h4 rfl)
end MoserTardos.Inst
