-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UGeo.tau_right_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:07:00.377771+00:00
-- url     : https://prove2.me/submissions/c0cc74e9-5f8f-45da-aea0-907fc015fc46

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
import Theorems.hex_2c.hex_c1.Thm_GlobalTheory_CompanionTheory_UGeo_hs_mul_unitary
import Theorems.hex_b9.hex_36.Thm_GlobalTheory_CompanionTheory_UGeo_toMK_unitary
import Theorems.hex_c1.hex_26.Thm_GlobalTheory_CompanionTheory_UGeo_comm_of_mem
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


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
theorem _root_.solution (hA : IsGrad ε A) (x y : PSub ε A) (k : S7.KG ε)
    (h : S7.toM (y : S7.UJ ε) = S7.toM (x : S7.UJ ε) * S7.toMK k) :
    tauG A (S7.toM (y : S7.UJ ε)) = tauG A (S7.toM (x : S7.UJ ε)) := by
  have e : (y : S7.UJ ε) = (x : S7.UJ ε) * (k : S7.UJ ε) := Subtype.ext (Units.ext h)
  have hk : (k : S7.UJ ε) ∈ PSub ε A := by
    have : (k : S7.UJ ε) = (x : S7.UJ ε)⁻¹ * (y : S7.UJ ε) := by rw [e]; group
    rw [this]
    exact (PSub ε A).mul_mem ((PSub ε A).inv_mem x.2) y.2
  obtain ⟨c1, c2⟩ := comm_of_mem hA k hk
  unfold tauG
  rw [h, Matrix.mul_assoc, Matrix.mul_assoc, c1, c2, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hs_mul_unitary _ _ (toMK_unitary k), hs_mul_unitary _ _ (toMK_unitary k)]
end GlobalTheory.CompanionTheory.UGeo
