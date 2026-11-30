-- Prove2me | solution 1 for Nikodym.MultiQuad.scaffold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:40:31.205209+00:00
-- url     : https://prove2.me/submissions/09da33c8-2d05-4695-875b-c12d1fd925b6

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_2e.hex_26.Def_Nikodym_MultiQuadratic_Scaffold
import Theorems.hex_b6.hex_4d.Thm_Nikodym_MultiQuad_rank_eq
import Theorems.hex_e2.hex_95.Thm_Nikodym_MultiQuad_abs_emb_mono_le
import Theorems.hex_e1.hex_d8.Thm_Nikodym_MultiQuad_abs_repr_le
import Theorems.hex_0f.hex_66.Thm_Nikodym_MultiQuad_eq_zero_of_map_eq_zero
import Theorems.hex_d5.hex_19.Thm_Nikodym_MultiQuad_exists_int_sum_emb
import Theorems.hex_d2.hex_15.Thm_Nikodym_MultiQuad_monoBasis_apply
attribute [local simp] Nikodym.MultiQuad.monoBasis_apply



set_option autoImplicit true
open Nikodym Nikodym.MultiQuad
noncomputable section
open Finset
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k))
    {F : Type*} [Field F] [Fintype F] (hp : (Fintype.card F).Prime)
    (s : Fin m → F) (hs : ∀ j, s j ^ 2 = (r j : F)) :
    Nikodym.Scaffold (monoBasis hr1 hsq hcop) (fun ε : Fin m → ℤˣ ↦ emb r ε) (reduce r s hs)
      (∏ j, (r j : ℝ)) 1 where
  card_eq := by
    rw [rank_eq, Fintype.card_finset, Fintype.card_fin]
  basis_bound := fun ε S ↦ by
    rw [monoBasis_apply]
    exact abs_emb_mono_le hr1 ε S
  coord_bound := fun x T hx S ↦ by
    rw [one_mul]
    exact abs_repr_le hr1 hsq hcop hx S
  trace_int := exists_int_sum_emb hr1 hsq hcop
  small_ker := fun x hx hsmall ↦
    eq_zero_of_map_eq_zero hr1 hsq hcop hp (reduce r s hs) hx hsmall
end Nikodym.MultiQuad
