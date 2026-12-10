-- Prove2me | solution 1 for GlobalTheory.T.exists_isotropic_dual_lattice_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:08:37.36548+00:00
-- url     : https://prove2.me/submissions/e82cf2af-995e-4435-89d7-ef369c9e0ea8

import Mathlib
import Definitions.hex_28.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsotropicDualLatticeVector
import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsotropicDualLatticeVectorStatement
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_5a.hex_2b.Thm_GlobalTheory_UnipKill_exists_isotropic_partner
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (X : Data E N) (ξ : Fin N → E), ξ ∈ X.Λ → ξ ≠ 0 → herm X.Gm ξ ξ = 0 → ∃ (η : Fin N → E) (d : ℕ), 0 < d ∧ η ∈ X.Λ ∧ herm X.Gm ξ η = d ∧ herm X.Gm η η = 0 := by
  first | exact @GlobalTheory.UnipKill.exists_isotropic_partner | exact GlobalTheory.UnipKill.exists_isotropic_partner | (intros; apply GlobalTheory.UnipKill.exists_isotropic_partner <;> assumption)
end _root_.GlobalTheory.T
