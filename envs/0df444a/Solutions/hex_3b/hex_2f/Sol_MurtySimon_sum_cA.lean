-- Prove2me | solution 1 for MurtySimon.sum_cA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T23:02:02.240641+00:00
-- url     : https://prove2.me/submissions/0f9a5286-22ea-4c4e-b958-dedf6364710a

module
public import Definitions.hex_4f.hex_66.Def_MurtySimon_Components
public import Definitions.hex_c3.hex_b5.Def_MurtySimon_Bound
public import Theorems.hex_77.hex_fd.Thm_MurtySimon_IsMid_symm


set_option autoImplicit true
@[expose] public section
public section
open MurtySimon
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
noncomputable section
variable {M : Finset (Sym2 V)}
namespace MurtySimon
theorem _root_.solution (M : Finset (Sym2 V)) : ∑ C, cA G M C = #(Lt G M) :=
  (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
end MurtySimon
