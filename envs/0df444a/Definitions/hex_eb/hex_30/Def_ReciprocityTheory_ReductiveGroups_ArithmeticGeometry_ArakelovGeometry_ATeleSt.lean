-- Prove2me | Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:01:21.0761+00:00
-- url     : https://prove2.me/theorems/eb305379-11c7-4cfd-a967-cc59688ea16e
-- title:
--   ATele St
-- statement:
--   Definitions and structural lemmas for ATele St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/ATeleSt.lean

import Definitions.hex_55.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsBergDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.GeometryOfNumbersTheory MvPolynomial MeasureTheory Module Filter Asymptotics
open scoped ComplexOrder
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
noncomputable def ratioLine (m₀ m₁ : ConeMetric ℂ (Ix κ)) : HermLine (GlobalTheory κ) where
  a := 0
  h z := m₁.ρ z / m₀.ρ z
  pos z hz := by
    have hz0 : z ≠ 0 := fun h0 => by
      obtain ⟨i, hi⟩ := hz ()
      exact hi (congrFun h0 _)
    exact div_pos (m₁.pos z hz0) (m₀.pos z hz0)
  smul c z hc := by
    have : (fun p : Ix κ => c p.1 * z p) = c () • z := by
      funext p
      rfl
    have hc0 : ‖c ()‖ ≠ 0 := norm_ne_zero_iff.mpr (hc ())
    rw [this, m₀.smul, m₁.smul, mul_div_mul_left _ _ hc0]
    simp
def tele_perm {n : ℕ} (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  finSuccEquivLast.trans (finSuccEquiv' i).symm
def tele_fam (m₀ m₁ : ConeMetric ℂ (Ix κ)) (N i : ℕ) : Fin N → HermLine (GlobalTheory κ) :=
  fun j => if j.val < i then HermLine.ofCone m₁ else HermLine.ofCone m₀
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry


