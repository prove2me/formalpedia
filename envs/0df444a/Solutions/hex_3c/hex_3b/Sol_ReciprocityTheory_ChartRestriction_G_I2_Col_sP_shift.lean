-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.sP_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:35:30.602094+00:00
-- url     : https://prove2.me/submissions/d643c128-9147-4bc6-baba-ccb7b3ba3465

import Definitions.hex_8a.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_QuotientTorusMinimumBound
import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Theorems.hex_4e.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Tc_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (q : ℕ) {β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ}
  (hβ : β ∈ (YB hI hP q).Sec q)
include hI hβ
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (γ0 : X.L) (v : Vsp X.dim) :
    sP X I q β (v + (γ0 : Vsp X.dim)) = (X.eps (γ0 : Vsp X.dim) : ℂ) ^ q *
      cexp (q * Real.pi * Hf v (γ0 : Vsp X.dim) + q * Real.pi * Hf (γ0 : Vsp X.dim) γ0 / 2) *
        sP X I q β v := by
  unfold sP
  simp only [Tc_shift hI hP q hβ]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.subRight (Submodule.Quotient.mk γ0 : Qc X I)).tsum_eq (fun c => Tc X I q β c v)
end ReciprocityTheory.ChartRestriction.G.I2.Col
