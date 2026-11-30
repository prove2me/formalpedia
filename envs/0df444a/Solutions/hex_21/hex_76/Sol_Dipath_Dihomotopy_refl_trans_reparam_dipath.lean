-- Prove2me | solution 1 for Dipath.Dihomotopy.refl_trans_reparam_dipath
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:28:31.509811+00:00
-- url     : https://prove2.me/submissions/e66f9e9a-a568-452a-9079-c5af69861ee5

import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_cd.hex_0a.Def_Lean4_trans_refl
import Theorems.hex_f0.hex_2e.Thm_Dipath_Dihomotopy_refl_trans_reparam
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext


set_option autoImplicit true
open DirectedSpace DirectedMap
open scoped unitInterval
universe u v
variable {X : Type u} {Y : Type v}
variable [DirectedSpace X] [DirectedSpace Y]
variable {x₀ x₁ : X}
noncomputable section
open Dipath
open Dipath.Dihomotopy
open Path.Homotopy
namespace Dipath.Dihomotopy
theorem _root_.solution (p : Dipath x₀ x₁) : (Dipath.refl x₀).trans p =
    p.reparam ReflTransReparamAuxMap
      (Subtype.ext reflTransReparamAux_zero) (Subtype.ext reflTransReparamAux_one) := by
  ext t
  have : ((Dipath.refl x₀).trans p) t =  (Path.refl x₀).trans p.toPath t := rfl
  rw [this, refl_trans_reparam p.toPath]
  rfl
end Dipath.Dihomotopy
