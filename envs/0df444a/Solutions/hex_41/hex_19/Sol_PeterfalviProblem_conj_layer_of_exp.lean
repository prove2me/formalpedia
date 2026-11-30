-- Prove2me | solution 1 for PeterfalviProblem.conj_layer_of_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:33:53.786251+00:00
-- url     : https://prove2.me/submissions/f44f19eb-08bb-4c03-b386-7f159fdc6952

import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities

set_option autoImplicit false
open PeterfalviProblem
variable {G : Type*} [Group G]
variable {a₀ a₁ a₂ b₀ b₁ b₂ : G}
namespace PeterfalviProblem
theorem _root_.solution {g v : G} {e : ℕ} (hexp : g * v = v ^ e * g) (z : G) :
    v⁻¹ * (g⁻¹ * z * g) * v = g⁻¹ * ((v ^ e)⁻¹ * z * v ^ e) * g := by
  calc v⁻¹ * (g⁻¹ * z * g) * v = (g * v)⁻¹ * z * (g * v) := by group
    _ = (v ^ e * g)⁻¹ * z * (v ^ e * g) := by rw [hexp]
    _ = g⁻¹ * ((v ^ e)⁻¹ * z * v ^ e) * g := by group
end PeterfalviProblem
