-- Prove2me | solution 1 for Erdos274.Chamber.eq_of_meet_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:11:28.641726+00:00
-- url     : https://prove2.me/submissions/4c4529a9-ce09-4a48-a70f-335168b11f87

module
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_43.hex_13.Thm_Erdos274_Group_ExactCovering_cellEquiv_apply
public import Theorems.hex_c1.hex_f8.Thm_Erdos274_NormaliserSlice_eq_of_mem_cell
public import Theorems.hex_34.hex_f8.Thm_Erdos274_NormaliserSlice_mem_piece
public import Theorems.hex_69.hex_97.Thm_Erdos274_NormaliserSlice_mem_piece_iff_of_mem
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.ExpWeight.W_empty
attribute [local simp] Erdos274.Group.ExactCovering.cellEquiv_apply
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Chamber
open QuotientShadow SevenJoin
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
namespace Erdos274.Chamber
theorem _root_.solution {j k : κ} {δ : G ⧸ F} (hδj : δ ∈ shadow C F j)
    (hδk : δ ∈ shadow C F k)
    (hmul : ∀ f ∈ F, ∃ a ∈ C.parts j ⊓ F, ∃ b ∈ C.parts k ⊓ F, f = a * b) : j = k := by
  obtain ⟨x₀, hx₀⟩ : (NormaliserSlice.piece C F j δ).Nonempty := hδj
  obtain ⟨y₀, hy₀⟩ : (NormaliserSlice.piece C F k δ).Nonempty := hδk
  have hf : x₀⁻¹ * y₀ ∈ F := by
    have hx := ((NormaliserSlice.mem_piece C F).mp hx₀).2
    have hy := ((NormaliserSlice.mem_piece C F).mp hy₀).2
    exact QuotientGroup.eq.mp (hx.trans hy.symm)
  obtain ⟨a, ha, b, hb, hab⟩ := hmul _ hf
  have hz : x₀ * a = y₀ * b⁻¹ := by
    calc x₀ * a = x₀ * (x₀⁻¹ * y₀) * b⁻¹ := by rw [hab]; group
      _ = y₀ * b⁻¹ := by group
  have hzj : x₀ * a ∈ NormaliserSlice.piece C F j δ :=
    (NormaliserSlice.mem_piece_iff_of_mem C F hx₀).mpr (by simpa using ha)
  have hzk : x₀ * a ∈ NormaliserSlice.piece C F k δ := by
    rw [hz]
    exact (NormaliserSlice.mem_piece_iff_of_mem C F hy₀).mpr
      (by simpa using (C.parts k ⊓ F).inv_mem hb)
  exact NormaliserSlice.eq_of_mem_cell C ((NormaliserSlice.mem_piece C F).mp hzj).1
    ((NormaliserSlice.mem_piece C F).mp hzk).1
end Erdos274.Chamber
