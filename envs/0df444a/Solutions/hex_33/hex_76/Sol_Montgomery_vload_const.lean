-- Prove2me | solution 1 for Montgomery.vload_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:13:48.034273+00:00
-- url     : https://prove2.me/submissions/34fbec26-cb9d-41f4-abda-56d3bba16ddf

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (c : ℝ) (p : V) : vload r G (fun _ => c) p = c * zVert r G p := by
  simp [vload, zVert, sum_const, nsmul_eq_mul, mul_comm]
end Montgomery
