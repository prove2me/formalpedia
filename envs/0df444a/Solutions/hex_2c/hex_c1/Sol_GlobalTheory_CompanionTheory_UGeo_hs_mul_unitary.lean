-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UGeo.hs_mul_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:03:16.343346+00:00
-- url     : https://prove2.me/submissions/9e3b0075-0ca5-435b-bdf1-ecfe7528f79b

import Mathlib
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_f1.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IwasawaParabolicCompactFactorizationStatement
import Definitions.hex_59.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_UnitaryMaximalCompactIsCompactStatement
import Definitions.hex_f0.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HilbertSchmidtProjectionBoundStatement
import Definitions.hex_2a.hex_71.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsGradedMatrixEigenBoundStatement
import Definitions.hex_da.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InverseGramEigenvaluesSumHsStatement
import Definitions.hex_ad.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EigenvalueGapExistsStatement
import Definitions.hex_83.hex_0a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteNetOfGradedProjectionsStatement
import Definitions.hex_b1.hex_f8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GeometricStatement
import Theorems.hex_f7.hex_e6.Thm_GlobalTheory_CompanionTheory_UGeo_hs_eq_trace
import Theorems.hex_4c.hex_c7.Thm_GlobalTheory_Count_Cartan_hs_eq_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Pointwise
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
local notation "hs" => Formalism.REAL.hs
namespace GlobalTheory.CompanionTheory.UGeo
theorem _root_.solution (M k : Matrix (Fin n) (Fin n) ℂ) (hk : k * kᴴ = 1) : hs (M * k) = hs M := by
  rw [hs_eq_trace, hs_eq_trace, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k, hk, Matrix.one_mul]
end GlobalTheory.CompanionTheory.UGeo
