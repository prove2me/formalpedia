-- Prove2me | Definitions.hex_b2.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffRenameCayleyBlockSymbolEmbeddi
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffRenameCayleyBlockSymbolEmbeddi
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:27:22.241403+00:00
-- url     : https://prove2.me/theorems/b2a3e6c8-361b-574a-8f95-51c5ab66d0b6
-- title:
--   Top Degree Form Coeff Rename Cayley Block Symbol Embeddi
-- statement:
--   Definitions and structural lemmas for Top Degree Form Coeff Rename Cayley Block Symbol Embeddi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffRenameCayleyBlockSymbolEmbeddi.lean

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_da.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockGraph
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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
open MvPolynomial ReciprocityTheory.PGsh GlobalTheory.CayleyBlock
namespace GlobalTheory.CayleyBlock
namespace TopRename
variable {p q : ℕ} (hc : Fintype.card (Unit × Fin p × Fin q) = p * q)
def idx : Fin p × Fin q ≃ Fin (p * q) :=
  (Equiv.punitProd (Fin p × Fin q)).symm.trans (Fintype.equivFinOfCardEq hc)
def permOf (τ : Fin q → Equiv.Perm (Fin p)) : Equiv.Perm (Fin (p * q)) :=
  (idx hc).permCongr (Equiv.prodCongrLeft fun b => (τ b)⁻¹)
end TopRename
end GlobalTheory.CayleyBlock


