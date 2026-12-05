-- Prove2me | solution 1 for GlobalTheory.SatInd.cosetT_v_image
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:26:48.062489+00:00
-- url     : https://prove2.me/submissions/b1b08613-83d1-4140-9a9f-ee6c9f7f0158

import Mathlib
import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_eb.hex_33.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FSatakeC
import Definitions.hex_66.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryTorusUnipotentCosetTransportIff
import Theorems.hex_f5.hex_d2.Thm_GlobalTheory_SatInd_cosetT_le_of_nonunit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd Formalism.UG.P
open GlobalTheory GlobalTheory.SatInd
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
theorem solution (g : K ≃+* K) (hint : ∀ x, x ∈ intL K ↔ g x ∈ intL K) {ϖ : K}
    (hv : Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) :
    Valued.v (g ϖ) ≤ ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  have hϖ0 : ϖ ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hv; exact absurd hv WithZero.zero_ne_coe
  have hmem : ∀ x : K, x ∈ intL K ↔ Valued.v x ≤ 1 := fun x => Iff.rfl
  apply cosetT_le_of_nonunit
  · rw [← hmem, ← hint, hmem, hv]; exact_mod_cast (by decide : (Multiplicative.ofAdd (-1 : ℤ)) ≤ 1)
  · rw [← map_inv₀, ← hmem, ← hint, hmem, map_inv₀, hv]
    rw [← WithZero.coe_inv, ← WithZero.coe_one, WithZero.coe_le_coe]
    decide
  · exact (map_ne_zero g).2 hϖ0
