-- Prove2me | solution 1 for GlobalTheory.Adelic.HermSys.Hermitian.archNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:06:58.251487+00:00
-- url     : https://prove2.me/submissions/679d125d-fff3-4d3c-a8c7-f4ea280719e4

import Mathlib
import Definitions.hex_69.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointHeight
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockSphereMeanLinForm
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Theorems.hex_bd.hex_fb.Thm_GlobalTheory_Adelic_norm_pairing_le
import Theorems.hex_40.hex_85.Thm_GlobalTheory_Adelic_HermSys_Hermitian_archSize_coords_pos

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
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt
open GlobalTheory.Adelic.HermSys
variable {F : Type} [Field F] [NumberField F] (T : HermSys F)
variable {K : Type} [Field K] {φ : F →+* K} {σ : F →+* ℂ}
variable {T}
namespace GlobalTheory.Adelic.HermSys
namespace Hermitian
theorem _root_.solution (h : T.Hermitian) (hb : T.BasePointFree) (x : T.PtOver σ) (u : Fin T.N → ℂ) :
    T.archNorm x u ≤ frameNorm (T.A σ) u :=
  (div_le_iff₀ (h.archSize_coords_pos hb x)).2 (norm_pairing_le (h σ) _ _)
end Hermitian
end GlobalTheory.Adelic.HermSys
