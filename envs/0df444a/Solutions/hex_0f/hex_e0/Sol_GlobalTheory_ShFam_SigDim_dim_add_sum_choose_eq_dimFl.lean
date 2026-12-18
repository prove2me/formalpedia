-- Prove2me | solution 1 for GlobalTheory.ShFam.SigDim.dim_add_sum_choose_eq_dimFl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:29:37.283567+00:00
-- url     : https://prove2.me/submissions/386897d4-b644-482e-9f12-3d3087fc4fd2

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_86.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceDimensionEqSumChoose
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Definitions.hex_f5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDimEqShimuraDim
import Theorems.hex_1b.hex_cc.Thm_GlobalTheory_FlagDimSum_dim_add_sum_choose
import Theorems.hex_94.hex_54.Thm_GlobalTheory_ModelSum_rank_eq
import Theorems.hex_33.hex_09.Thm_GlobalTheory_ShFam_CmDim_card_tau


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.SigDim
namespace GlobalTheory.ShFam.SigDim
theorem _root_.solution : ∀ {D : D7} {A : Amb D} {N j : ℕ} (S : Sig A N j),
    S.Dw.dim + ∑ τ, (S.Dw.mult τ).choose 2 = Formalism.DegreeFormula.dimFl D.what₂.Tau N := by
  intro D A N j S
  rw [GlobalTheory.FlagDimSum.dim_add_sum_choose, S.rank_eq, Formalism.DegreeFormula.dimFl, GlobalTheory.ShFam.CmDim.card_tau]
end GlobalTheory.ShFam.SigDim
