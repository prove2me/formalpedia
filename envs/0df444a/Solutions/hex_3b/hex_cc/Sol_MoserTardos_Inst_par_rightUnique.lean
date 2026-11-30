-- Prove2me | solution 1 for MoserTardos.Inst.par_rightUnique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:17:44.13591+00:00
-- url     : https://prove2.me/submissions/eeacd82a-943a-4714-997c-62718e2b681d

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree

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
theorem _root_.solution : Relator.RightUnique fun x y => I.par T s x = some y :=
  fun _ _ _ h1 h2 => Option.some.inj (h1.symm.trans h2)
end MoserTardos.Inst
