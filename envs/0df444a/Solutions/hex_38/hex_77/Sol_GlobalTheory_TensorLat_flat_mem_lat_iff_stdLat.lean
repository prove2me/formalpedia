-- Prove2me | solution 1 for GlobalTheory.TensorLat.flat_mem_lat_iff_stdLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T04:34:06.892172+00:00
-- url     : https://prove2.me/submissions/a66dda9d-fd3f-4089-bccb-a537d45aa207

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_a7.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActEMemSpanOmega
import Definitions.hex_f4.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TiledBoundaries_ETSymmApply
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Theorems.hex_c6.hex_f2.Thm_GlobalTheory_TensorLat_flat_eq_eT
import Theorems.hex_e6.hex_88.Thm_GlobalTheory_TensorLat_mem_tensorLat_stdLat
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TensorLat
open NumberField Complex ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.GeometryOfNumbersTheory (stdLat)
noncomputable section
variable {E : Type} [Field E] [NumberField E] {dim : (E →+* ℂ) → ℕ} {n : ℕ}
variable [IsCMField E]
variable {X : PT E} {Λ' : Submodule (𝓞 E) (Fin n → E)}
namespace GlobalTheory.TensorLat
theorem _root_.solution {γ : Fin n → Vsp X.dim} :
    flat γ ∈ lat (TiledBoundaries.bT X n) ↔ γ ∈ tensorLat X (stdLat E n) := by
  rw [mem_tensorLat_stdLat, flat_eq_eT, TiledBoundaries.mem_latT, LinearEquiv.symm_apply_apply]
end GlobalTheory.TensorLat
