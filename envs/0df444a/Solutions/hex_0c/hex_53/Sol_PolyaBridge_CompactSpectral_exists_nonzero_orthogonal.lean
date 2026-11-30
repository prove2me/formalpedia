-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.exists_nonzero_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:53.369137+00:00
-- url     : https://prove2.me/submissions/90ab694d-27c9-48d9-9492-4907f1641226

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.CompactSpectral
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.CompactSpectral
theorem _root_.solution (hInfinite : ¬ Module.Finite ℝ H)
    (e : ℕ → H) (n : ℕ) :
    ∃ x : H, x ≠ 0 ∧ ∀ i < n, ⟪e i, x⟫_ℝ = 0 := by
  classical
  let coordinates : H →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x i => ⟪e i, x⟫_ℝ
      map_add' := by
        intro x y
        ext i
        simp [inner_add_right]
      map_smul' := by
        intro c x
        ext i
        simp [inner_smul_right] }
  have hker : LinearMap.ker coordinates ≠ ⊥ := by
    intro hker
    exact hInfinite
      (FiniteDimensional.of_injective coordinates (LinearMap.ker_eq_bot.mp hker))
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨x, hx0, ?_⟩
  intro i hi
  have hzero := congrFun (LinearMap.mem_ker.mp hx) (⟨i, hi⟩ : Fin n)
  simpa [coordinates] using hzero
end PolyaBridge.CompactSpectral
