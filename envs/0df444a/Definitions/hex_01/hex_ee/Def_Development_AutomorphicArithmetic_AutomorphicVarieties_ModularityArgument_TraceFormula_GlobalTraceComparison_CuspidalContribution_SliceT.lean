-- Prove2me | Definitions.hex_01.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_SliceT
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_SliceT
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T01:15:21.82775+00:00
-- url     : https://prove2.me/theorems/01ee89da-3dda-5a7b-81f1-6610269d38fe
-- title:
--   Slice T
-- statement:
--   Definitions and structural lemmas for Slice T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/CuspidalContribution/SliceT.lean

import Definitions.hex_32.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_LevShrink
import Definitions.hex_e0.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_CuspSupportOf
import Definitions.hex_50.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LocallyFiniteOfAlgModCriterion
import Definitions.hex_cc.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockEmbeddingFiniteAdelicGLCompatContinuous
import Definitions.hex_44.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockEmbeddingCommInfEmbAndExp
import Definitions.hex_53.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockEmbeddingAdelicNormCompat
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_51.hex_20.Thm_UpperTheory_blockEmbedding_adelic_norm_compat
import Theorems.hex_2c.hex_47.Thm_UpperTheory_blockEmbedding_comm_infEmb_and_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.LFun UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp
section SlopeTestRemainingChoices
open UpperTheory.V.Af.Fin GroundTheory.Automorphic.AutomorphicForm
variable {R S : Type} [CommRing R] [CommRing S]
end SlopeTestRemainingChoices
section Main
open UpperTheory.V.Af.Fin GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory.Rg.BcB.SpectralAccumulation (TypeB)
open UpperTheory.V.Cj.S (res)
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
theorem st_arch {a n : ℕ} (e : Fin a ↪ Fin n) (k : archCompact E a) : embArch e k.1 ∈ archCompact E n := by
  have h := UpperTheory.blockEmbedding_adelic_norm_compat E a n e _ (Subgroup.mem_comap.1 k.2)
  rw [(UpperTheory.blockEmbedding_comm_infEmb_and_exp E a n e).1] at h
  exact Subgroup.mem_comap.2 h
noncomputable def stJ {a n : ℕ} (e : Fin a ↪ Fin n) (k : Kinf E a) : Kinf E n :=
  (UpperTheory.V.Cm.cptEq E n).symm ⟨embArch e (UpperTheory.V.Cm.cptEq E a k).1, st_arch e _⟩
end Main


