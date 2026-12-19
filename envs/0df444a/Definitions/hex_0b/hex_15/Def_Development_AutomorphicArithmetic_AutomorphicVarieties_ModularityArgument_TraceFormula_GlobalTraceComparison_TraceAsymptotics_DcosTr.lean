-- Prove2me | Definitions.hex_0b.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_DcosTr
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_DcosTr
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T01:11:14.303491+00:00
-- url     : https://prove2.me/theorems/0b151ba1-0249-5615-aef4-563d31305780
-- title:
--   Dcos Tr
-- statement:
--   Definitions and structural lemmas for Dcos Tr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/TraceAsymptotics/DcosTr.lean

import Definitions.hex_54.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_FinprodSplitAlt
import Definitions.hex_a3.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_TrLevel
import Definitions.hex_cf.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomMul
import Definitions.hex_2b.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkApply
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
import Definitions.hex_a0.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHeckePairIwC
import Definitions.hex_8c.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_IrrAdm
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_c2.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugationInvolutiveValuationPreserving
import Definitions.hex_70.hex_fa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CharacterEigenspaceAddMem
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BCT UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open NumberField IsDedekindDomain Formalism.UG
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm
section Abs
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
end Abs
section Lev
variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
end Lev
section Loc
open ValuativeRel GlobalTheory.SmGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
end Loc
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm


