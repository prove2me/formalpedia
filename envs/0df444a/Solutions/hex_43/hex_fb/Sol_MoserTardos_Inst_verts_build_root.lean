-- Prove2me | solution 1 for MoserTardos.Inst.verts_build_root
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:23:16.211614+00:00
-- url     : https://prove2.me/submissions/d37d9b37-fb19-4d27-9e88-189fb109a652

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Theorems.hex_38.hex_26.Thm_MoserTardos_Inst_mem_self
public import Theorems.hex_18.hex_d2.Thm_MoserTardos_Inst_dp_self
public import Theorems.hex_05.hex_83.Thm_MoserTardos_Inst_verts_build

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
theorem _root_.solution (hs : I.logAt T s = some j₀) {d : ℕ} (hsd : s ≤ d) :
    I.verts (d + 1) j₀ (I.build T s d s j₀) 0 =
      (I.descF T s s).val.map fun u => (I.lab T j₀ u, I.dp T s u) := by
  rw [← I.verts_build hs d s j₀ I.mem_self hs hsd, dp_self]
end MoserTardos.Inst
