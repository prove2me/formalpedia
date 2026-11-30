-- Prove2me | solution 1 for PolyaBridge.SpectralMinmax.minmax_lower_of_eigenfamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:44.853353+00:00
-- url     : https://prove2.me/submissions/41718676-a41b-4577-93cb-7b33a12c9caf

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_be.hex_95.Thm_PolyaBridge_SpectralMinmax_exists_trial_vector_orthogonal
public import Theorems.hex_7d.hex_37.Thm_PolyaBridge_SpectralMinmax_lower_rayleigh_of_orthogonality

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.SpectralMinmax
open Set
open scoped InnerProductSpace
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
namespace PolyaBridge.SpectralMinmax
theorem _root_.solution (J : V →L[ℝ] H)
    (hJ : Function.Injective J) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB : IsCoercive B) (hSym : ∀ u v, B u v = B v u)
    {j : ℕ} (hj : 0 < j)
    (f : CompactSpectral.PositiveEigenFamily (CoerciveForm.formInverse J B hB) j) :
    ENNReal.ofReal (1 / f.values (j - 1)) ≤ CoreMinmax.formMinmaxOn B J ⊤ j := by
  unfold CoreMinmax.formMinmaxOn
  refine le_iInf fun W => le_iInf fun _ => le_iInf fun hWdim => ?_
  obtain ⟨u, huW, hu0, huOrth⟩ := exists_trial_vector_orthogonal J hj W hWdim f.vectors
  exact le_iSup_of_le u (le_iSup_of_le huW (le_iSup_of_le hu0
    (lower_rayleigh_of_orthogonality J hJ B hB hSym hj f hu0 huOrth)))
end PolyaBridge.SpectralMinmax
