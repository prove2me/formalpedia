-- Prove2me | solution 1 for Scott1980.Neighborhood.Example62Regular.select_append
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:42:36.01277+00:00
-- url     : https://prove2.me/submissions/2f88e7b7-f390-40e8-b934-4dc0f7b30592

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
import Theorems.hex_0d.hex_2c.Thm_Scott1980_Neighborhood_Example62Regular_select_apply
import Theorems.hex_44.hex_29.Thm_Scott1980_Neighborhood_Example62Regular_select_nil
import Theorems.hex_a7.hex_f6.Thm_Scott1980_Neighborhood_Example62Regular_pos_select
attribute [local simp] Scott1980.Neighborhood.Example62Regular.select_apply
attribute [local simp] Scott1980.Neighborhood.Example62Regular.select_nil
attribute [local simp] Scott1980.Neighborhood.Example62Regular.pos_select

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}
namespace Scott1980.Neighborhood.Example62Regular
theorem _root_.solution (a : Tree n) (σ τ : List (Fin n)) :
    select a (σ ++ τ) = select (select a σ) τ := by
  funext ρ; simp [List.append_assoc]
end Scott1980.Neighborhood.Example62Regular
