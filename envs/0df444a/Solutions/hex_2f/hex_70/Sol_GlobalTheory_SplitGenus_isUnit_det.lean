-- Prove2me | solution 1 for GlobalTheory.SplitGenus.isUnit_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:24:20.945066+00:00
-- url     : https://prove2.me/submissions/f5ebbf9d-bc6e-4656-adac-2e62ab390b6c

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_7c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitLatticeDatumEverySignatureStatement
import Definitions.hex_fa.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignatureStatement
import Definitions.hex_17.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryConjSplitLatticeOfLocalStatement
import Definitions.hex_05.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsotropicOfIndefinite
import Definitions.hex_b8.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TransvectionIdentitiesUnitary
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LandherrSelfDual
import Definitions.hex_ce.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfIndefinite
import Theorems.hex_2e.hex_62.Thm_GlobalTheory_SplitGenus_herm_zero_left
import Theorems.hex_fa.hex_b3.Thm_GlobalTheory_HermModel_eq_zero_of_herm_eq_zero
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompRat GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SplitGenus
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {H : Host E}
namespace GlobalTheory.SplitGenus
theorem _root_.solution {G γ : Matrix (Fin r) (Fin r) E} (hG : G.det ≠ 0)
    (h : ∀ x y, FD.herm G (γ *ᵥ x) (γ *ᵥ y) = FD.herm G x y) : IsUnit γ.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hv (eq_zero_of_herm_eq_zero hG fun u => by rw [← h, e, herm_zero_left])
end GlobalTheory.SplitGenus
