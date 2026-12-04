-- Prove2me | solution 1 for GlobalTheory.IndexAssembly.numericLeaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:40:33.553685+00:00
-- url     : https://prove2.me/submissions/217972b3-4d9b-427e-ac40-2a541cc264c5

import Mathlib
import Definitions.hex_97.hex_71.Def_Development_AutomorphicArithmetic_CMTraceForms_CmDatumSmallPrimesLogBoundsOfParams
import Definitions.hex_dd.hex_30.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONPage
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_02.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RunWeightsSum
import Definitions.hex_a6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeLeScaleOfPowBound
import Theorems.hex_54.hex_cf.Thm_GlobalTheory_IndexAssembly_three_le_scale_of_pow_bound
import Theorems.hex_e4.hex_db.Thm_GlobalTheory_IndexAssembly_pageLeaves
import Theorems.hex_ca.hex_4f.Thm_GlobalTheory_IndexAssembly_leafX
import Theorems.hex_4d.hex_8e.Thm_Formalism_L2_Indef_Tree_OnPage_leafBad_of_page
import Theorems.hex_70.hex_2b.Thm_Formalism_L2_Indef_Tree_OnPage_leafPage_of
import Theorems.hex_56.hex_a0.Thm_Formalism_L2_Indef_Tree_OnPage_leafSizes_of_page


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
open GlobalTheory GlobalTheory.IndexAssembly
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.L2.Indef.Tree.OnPage GlobalTheory.RunDepth
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}
variable {T : Core D} {EX : ErrX D} {Tp : ParamsT D L Pm} {hK : DV.KapDef D} [StarRing (𝓞 D.host.E)]
  {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra (𝓞 T.Q.c.F) (𝓞 K)]
  [Algebra.IsIntegral (𝓞 T.Q.c.F) (𝓞 K)] [Algebra (𝓞 D.host.E) K]
  {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {c : OnConst}
variable {O : OnObj S P c} {ι : Bs.J → ℕ}
namespace GlobalTheory.IndexAssembly
theorem _root_.solution (h : RunTie T EX Tp hK O ι) (hN : NumTie Tp hK O) (hR : SizeRows Tp hK) (hC : ConstC c)
    (hB : ConstBad c) (hx : 3 * c.C ≤ L.sc.x) : LeafPage O ∧ LeafSizes O ∧ LeafX O ∧ LeafBad O := by
  obtain ⟨h02, h11, h12, h1246, h29, h21, h1, hW, h14, h011, hSg, h1243, h121, h1232, h75, h19, h18, h13, h231, h44, hZ3,
    tVd, tX2, tBp, tNc⟩ := pageLeaves h hN hR
  have hx3 : 3 ≤ O.x := h.x_eq ▸ three_le_scale_of_pow_bound hR.2.1
  have hC' : 1 ≤ c.C := hC
  exact ⟨leafPage_of O hC hx3 h11 h12 h1246 h29 h1 hSg h75 tVd tBp tNc,
    leafSizes_of_page O 1 zero_le_one hC' hx3 (by rw [mul_one, h.x_eq]; exact hx) h02 h11 h1246 h29 h21 hW h14 h011 hSg h1243
      h13 h231 h44 tX2 hZ3,
    leafX h hN hR,
    leafBad_of_page O (by linarith) hB.1 hB.2 hx3 h02 h11 h1246 h21 h1 hW h14 h121 h1232 h75 h19 h18 tVd⟩
end GlobalTheory.IndexAssembly
