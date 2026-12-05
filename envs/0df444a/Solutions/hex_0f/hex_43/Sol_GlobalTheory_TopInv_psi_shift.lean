-- Prove2me | solution 1 for GlobalTheory.TopInv.psi_shift
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:15:04.421685+00:00
-- url     : https://prove2.me/submissions/7bfd1515-e31f-49a2-bc7a-85faac4e27c7

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Theorems.hex_59.hex_3e.Thm_GlobalTheory_TopInv_form_apply
import Theorems.hex_8d.hex_0f.Thm_GlobalTheory_TopInv_intAt_nat
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_TopInv_mem_intS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
theorem solution (hq0 : (q : E) ≠ 0) (psi : E → K) (D a b : ℕ) (hD : a + b ≤ D)
    (hadd : ∀ x y : E, IntAt P ((q : E) ^ D * x) → IntAt P ((q : E) ^ D * y) → psi (x + y) = psi x * psi y)
    (hint : ∀ x : E, IntAt P x → psi x = 1) {n : ℕ} (η ζ : Sp E n →ₗ[E] E) (y : Sp E n) (e : ℤ)
    (hη : ∀ i, IntAt P ((q : E) ^ a * η (Pi.single i 1))) (hζ : ∀ i, IntAt P (ζ (Pi.single i 1) / (q : E) ^ b))
    (hy : ∀ i, IntAt P ((q : E) ^ b * y i)) : psi ((e : E) * (η + ζ) y) = psi ((e : E) * η y) := by
  have he : IntAt P (e : E) := intCast_mem (intS P) e
  have h1 : IntAt P ((e : E) * ζ y) := by
    rw [form_apply]
    refine he.mul ((intS P).sum_mem fun i _ => ?_)
    have := (hy i).mul (hζ i)
    rw [mem_intS]
    convert this using 1
    field_simp
  have h2 : IntAt P ((q : E) ^ D * ((e : E) * η y)) := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hD
    rw [form_apply, mul_left_comm, Finset.mul_sum]
    refine he.mul ((intS P).sum_mem fun i _ => ?_)
    have := (intAt_nat (P := P) (q ^ c)).mul ((hy i).mul (hη i))
    rw [mem_intS]
    convert this using 1
    push_cast
    ring
  have h3 : IntAt P ((q : E) ^ D * ((e : E) * ζ y)) := by
    have := (intAt_nat (P := P) (q ^ D)).mul h1
    simpa using this
  rw [LinearMap.add_apply, mul_add, hadd _ _ h2 h3, hint _ h1, mul_one]
