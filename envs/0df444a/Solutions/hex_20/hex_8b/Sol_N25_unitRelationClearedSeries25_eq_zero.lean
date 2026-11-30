-- Prove2me | solution 1 for N25.unitRelationClearedSeries25_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:04:13.53104+00:00
-- url     : https://prove2.me/submissions/e1982c74-d577-4478-ae55-2233a1898541

import Mathlib
import Theorems.hex_43.hex_b9.Thm_N25_unitRelation25_sturm_realization
import Definitions.hex_c8.hex_15.Def_N25_UnitRelation
import Definitions.hex_83.hex_3e.Def_N25_UnitAnalytic
import Theorems.hex_08.hex_8c.Thm_ModularCurve_qExpansion_discriminant_eq_map_X_mul_dedekindEtaUnit
import Theorems.hex_24.hex_ef.Thm_N25_unitRelation25_sturm_coefficients
import Definitions.hex_a9.hex_6d.Def_N25_UnitRelationCertificate
import Definitions.hex_8b.hex_c4.Def_Polynomial_BinomialResidue
import Definitions.hex_9f.hex_2a.Def_N25_UnitSeries
import Theorems.hex_ab.hex_95.Thm_N25_GammaH25GL_isArithmetic
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Definitions.hex_c1.hex_33.Def_N25
import Theorems.hex_3a.hex_bc.Thm_N25_GammaH25GL_relIndex
import Theorems.hex_9f.hex_e8.Thm_N25_GammaH25GL_period_one
import Theorems.hex_5e.hex_24.Thm_ModularForm_sturm_bound_of_isArithmetic

set_option autoImplicit false

open UpperHalfPlane

open scoped MatrixGroups

namespace N25

/-- The finite coefficient certificate forces the full integral series to
vanish by the arithmetic Sturm bound. -/
theorem _root_.solution : unitRelationClearedSeries25 = 0 := by
  let : GammaH25GL.IsArithmetic := GammaH25GL_isArithmetic
  obtain ⟨H, hH, _⟩ := unitRelation25_sturm_realization
  have horder : (4951 : ℕ∞) ≤ (qExpansion 1 H).order := by
    apply PowerSeries.nat_le_order
    intro n hn
    rw [← hH, PowerSeries.coeff_map, unitRelation25_sturm_coefficients ⟨n, hn⟩, map_zero]
  have hbound : (↑(((396 : ℤ) * GammaH25GL.relIndex 𝒮ℒ).toNat / 12) : ℕ∞) <
      (qExpansion 1 H).order := by
    rw [GammaH25GL_relIndex]
    change (4950 : ℕ∞) < (qExpansion 1 H).order
    exact lt_of_lt_of_le (by exact_mod_cast (show 4950 < 4951 by decide)) horder
  have hHzero : H = 0 := ModularForm.sturm_bound_of_isArithmetic GammaH25GL_period_one hbound
  apply PowerSeries.ext
  intro n
  have hc := hH.coeff n
  rw [hHzero] at hc
  have hc' : ((PowerSeries.coeff n unitRelationClearedSeries25 : ℤ) : ℂ) = 0 := by
    simpa only [FunLike.coe_zero, qExpansion_zero, map_zero] using hc
  rw [map_zero]
  exact_mod_cast hc'

end N25
