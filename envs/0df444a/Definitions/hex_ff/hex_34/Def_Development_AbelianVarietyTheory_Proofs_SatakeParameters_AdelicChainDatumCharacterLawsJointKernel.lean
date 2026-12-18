-- Prove2me | Definitions.hex_ff.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicChainDatumCharacterLawsJointKernel
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicChainDatumCharacterLawsJointKernel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:30:18.268549+00:00
-- url     : https://prove2.me/theorems/ff34ba16-1994-5401-b283-e0b2d0e589c2
-- title:
--   Adelic Chain Datum Character Laws Joint Kernel
-- statement:
--   Definitions and structural lemmas for Adelic Chain Datum Character Laws Joint Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicChainDatumCharacterLawsJointKernel.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ce.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointsExistAndClassPointsRepresentativesStatement
import Definitions.hex_2a.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CouplingCosetEqChartPointCosetStatement
import Definitions.hex_67.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCharacterLawsNormOneIdelesOfKernelChainStatement
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicDatumRationalInvarianceOfKernelChainStatement
import Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumInvarianceSupportKernelChainStatement
import Definitions.hex_b4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicFiniteDatumIntegralOffBadPrimesStatement
import Definitions.hex_a1.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumDependsOnlyAtBadPlacesMatrixStepStatement
import Definitions.hex_29.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumLevelEquivarianceAtMatrixStepsStatement
import Definitions.hex_76.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumDependsOnlyAtBadPlacesFirstCoupledSteStatement
import Definitions.hex_1d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumLevelEquivarianceFirstCoupledStepStatement
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SymmTransSymm
import Definitions.hex_61.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepAdelicDatumLevelEquivarianceStatement
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU
open scoped TensorProduct
namespace GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Pt
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl Kc Y cX} {t : KerEntTied ex} {u : D.what₂.Word} {μ : D.what₂.Tup} {St : ChainCharts D u μ}
  {A : AdData t u μ St} {a : 𝓞 D.host.E}
end Pt
end GlobalTheory.TwV


