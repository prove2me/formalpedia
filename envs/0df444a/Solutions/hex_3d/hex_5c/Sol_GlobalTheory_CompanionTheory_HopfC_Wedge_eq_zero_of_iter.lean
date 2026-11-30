-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.Wedge.eq_zero_of_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:09:44.769669+00:00
-- url     : https://prove2.me/submissions/d61daaa6-4e4e-429d-9023-b024e079d5d2

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_f8.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula
import Theorems.hex_46.hex_c8.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_D_iter
import Theorems.hex_6f.hex_85.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_iter_eq
import Theorems.hex_ee.hex_43.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_coord_self
import Theorems.hex_48.hex_fe.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_coord_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.Wedge
variable {R : Type} [CommRing R] {H : ℕ → Type} [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
  {L : ∀ n, H 1 →ₗ[R] H n →ₗ[R] H (n + 1)}
  {D : ∀ n, Module.Dual R (H 1) → H (n + 1) →ₗ[R] H n} {τ : ∀ n, H n →ₗ[R] H n}
  {g : ℕ}
namespace GlobalTheory.CompanionTheory.HopfC.Wedge
theorem _root_.solution
    (hD : ∀ n l x z, D (n + 1) l (L (n + 1) x z) = l x • τ (n + 1) z - L n x (D n l z))
    (hτ : ∀ n x z, τ (n + 2) (L (n + 1) x z) = L (n + 1) x (τ (n + 1) z))
    (b : Module.Basis (Fin g) R (H 1)) {c : H 2} (hc : τ 2 c = c)
    (hc0 : ∀ l, D 1 l c = 0) (s : List (Fin g)) (hs : s.Nodup)
    (h : iter L c (s.map b) = 0) : c = 0 := by
  have key : ∀ s : List (Fin g), s.Nodup → GlobalTheory.CompanionTheory.HopfC.Wedge.iter L c (s.map b) = 0 → c = 0 := by
    intro s
    induction s with
    | nil => exact fun _ h => h
    | cons i s ih =>
      intro hs h
      rw [List.nodup_cons] at hs
      have hx : b.coord i (b i) = 1 := GlobalTheory.CompanionTheory.HopfC.Wedge.coord_self b i
      have hzero : ∀ y ∈ s.map b, b.coord i y = 0 := by
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        exact GlobalTheory.CompanionTheory.HopfC.Wedge.coord_ne b fun hij => hs.1 (by rw [hij]; exact hj)
      have h' : GlobalTheory.CompanionTheory.HopfC.Wedge.iter L c (b i :: s.map b) = 0 := h
      apply ih hs.2
      rw [GlobalTheory.CompanionTheory.HopfC.Wedge.iter_eq hD hτ hc (s.map b) hx, h', map_zero,
        GlobalTheory.CompanionTheory.HopfC.Wedge.D_iter hD (hc0 (b.coord i)) (s.map b) hzero, map_zero, add_zero]
  exact key s hs h
end GlobalTheory.CompanionTheory.HopfC.Wedge
