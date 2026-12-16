-- Prove2me | solution 1 for GlobalTheory.T.exists_siegelReduced_basis_of_posDef_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:52:33.52078+00:00
-- url     : https://prove2.me/submissions/d3505c72-95bc-464d-ac50-539d8c929cc1

import Mathlib
import Definitions.hex_99.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSiegelReducedBasisOfPosDefForm
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_6f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSiegelReducedBasisOfPosDefFormStatement
import Theorems.hex_5b.hex_f3.Thm_GlobalTheory_RedTh_RedBasis_exists_siegel_basis
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [AddCommGroup Y] (b₀ : Module.Basis (Fin n) ℤ Y) (B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ), (∀ y z, B y z = B z y) → IsPosDef B → ∃ (b : Module.Basis (Fin n) ℤ Y) (d : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ), _root_.GlobalTheory.RedTh.IsSiegel d u ∧ (∀ i, 0 < d i) ∧ ∀ i j, B (b i) (b j) = gram d u i j := by
  first | exact @GlobalTheory.RedTh.RedBasis.exists_siegel_basis | exact GlobalTheory.RedTh.RedBasis.exists_siegel_basis | (intros; apply GlobalTheory.RedTh.RedBasis.exists_siegel_basis <;> assumption)
end _root_.GlobalTheory.T
