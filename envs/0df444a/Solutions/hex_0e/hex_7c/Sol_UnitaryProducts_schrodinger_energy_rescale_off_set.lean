-- Prove2me | solution 1 for UnitaryProducts.schrodinger_energy_rescale_off_set
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:14:27.654771+00:00
-- url     : https://prove2.me/submissions/0b009e7a-e198-4c65-a8b3-c952b995ef35

module
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Definitions.hex_c3.hex_49.Def_UnitaryProducts_Evolution_EnergyRescale
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero



set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H U : ℝ → 𝕄} {T c : ℝ}
    (hc : 0 < c) (S : Set ℝ)
    (hU : ∀ t ∈ Icc 0 T, t ∉ S →
      HasDerivWithinAt U (-I • (H t * U t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 (T / c), t ∉ (fun x : ℝ ↦ c * x) ⁻¹' S →
      HasDerivWithinAt (fun x ↦ U (c * x))
        (-I • ((c • H (c * t)) * U (c * t))) (Icc 0 (T / c)) t := by
  have hm : MapsTo (fun x : ℝ ↦ c * x) (Icc 0 (T / c)) (Icc 0 T) := fun x hx ↦
    ⟨mul_nonneg hc.le hx.1, (le_div_iff₀' hc).mp hx.2⟩
  intro t ht htS
  refine ((hU (c * t) (hm ht) htS).scomp t ((hasDerivAt_id t).const_mul c).hasDerivWithinAt hm).congr_deriv ?_
  simp only [mul_one, smul_mul_assoc, smul_comm c (-I)]
end UnitaryProducts
