-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.resG_secPull_secPull_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:25:14.406761+00:00
-- url     : https://prove2.me/submissions/0ace2f33-e384-4197-86e7-8588beb6e9fd

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_2c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystem
import Theorems.hex_48.hex_af.Thm_GlobalTheory_CompanionTheory_FormalAlg_resG_app_resG_app
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg
namespace GlobalTheory.CompanionTheory.FormalAlg
theorem _root_.solution {R : Type} [CommRing R] {M : ℕ} {Y C : Scheme.{0}} (j : C ⟶ PSpace R M)
    (b : Y ⟶ C) (l : Fin (M + 1)) (a : PUnit → PUnit → Fin (M + 1)) {W : Y.Opens}
    (h : W ≤ (((O1 R M).pull j).pull b).U a) (h' : W ≤ (b ≫ j) ⁻¹ᵁ chart R M (a ⟨⟩ ⟨⟩)) :
    resG Y h ((Cartier.secPull (Cartier.secPull (coord R M l) j) b).f a) =
      pullRatio (b ≫ j) W (a ⟨⟩ ⟨⟩) h' l :=
  resG_app_resG_app b j _ _ h h' _
end GlobalTheory.CompanionTheory.FormalAlg
