-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.Data.unipotent_shift_orthogonal_Je
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:29:42.9275+00:00
-- url     : https://prove2.me/submissions/48da464d-28db-424f-ba11-009ea44a7899

import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_9b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnipotentOnHyperbolicComplement
import Theorems.hex_fe.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hsym
import Theorems.hex_9e.hex_73.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hyperbolic_projection_Je
import Theorems.hex_98.hex_e0.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_unipotent_shift_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD.Data
variable {r : ℕ} (X : Data E r)
variable (x : Frame X.Ψ r) (τ : X.Ψ) (e : Fin r → ℂ) (δ : (Fin r → ℂ) →ₗ[ℂ] ℂ)
variable {x τ e}
variable (hx : x ∈ X.dom) (he : hermC τ.1 X.Gm e e = 0) (hq : X.d2q x τ e ≠ 0)
include hx he hq
namespace ReciprocityTheory.ChartRestriction.G.FD.Data
theorem _root_.solution : hermC τ.1 X.Gm (X.d2z x τ e δ) (X.Jp x τ e) = 0 := by
  rw [X.hsym, X.unipotent_shift_spec δ hx he hq, X.hyperbolic_projection_Je hx he hq]
  simp
end ReciprocityTheory.ChartRestriction.G.FD.Data
