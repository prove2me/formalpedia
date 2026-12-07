-- Prove2me | Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedCharacterCompositionSeries
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedCharacterCompositionSeries
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:57:53.346562+00:00
-- url     : https://prove2.me/theorems/6c02f392-816f-5e12-acf1-d7fab175391d
-- title:
--   Induced Character Composition Series
-- statement:
--   Definitions and structural lemmas for Induced Character Composition Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedCharacterCompositionSeries.lean

import Mathlib
import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_2d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorDeterminantPairEquivStatement
import Definitions.hex_74.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnEquivStatement
import Definitions.hex_7e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompositionSeriesIntertwiningChainStatement
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
open scoped TensorProduct
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
namespace GlobalTheory.IndLineGL.TorusPiece
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def b₀ (x x' : ℕ) : SizeMatrix (Two (Fin (x + 2)) (Fin x')) fun j : Fin 3 => Fin (blk3 (x + x') j) :=
  ⟨fun r => cond r ![0, x', 0] ![1, x, 1], by
    constructor
    · intro i
      cases i
      · rw [Fin.sum_univ_three]
        refine Eq.trans ?_ (Fintype.card_fin (x + 2)).symm
        show 1 + x + 1 = x + 2
        omega
      · rw [Fin.sum_univ_three]
        refine Eq.trans ?_ (Fintype.card_fin x').symm
        show 0 + x' + 0 = x'
        omega
    · intro j
      rw [Fintype.sum_bool, Fintype.card_fin]
      fin_cases j
      · rfl
      · show x' + x = x + x'
        omega
      · rfl⟩
end GlobalTheory.IndLineGL.TorusPiece


