-- Prove2me | solution 1 for Formalism.MainNotions.LocalBesselAndTopKernel.statement_of_degree_and_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:34:02.148725+00:00
-- url     : https://prove2.me/submissions/876a5738-f0c9-4995-8b67-a89791256a76

import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_63.hex_57.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsGramNorm
import Definitions.hex_4e.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PSDKOnOfPSDK
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_e4.hex_bc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LinQRawRange
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_5b.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FrameTransport
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalBesselAndTopKernel
open Formalism.BasicNotions Formalism.MainNotions.S NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.MainNotions.LocalBesselAndTopKernel
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {Cw : ℝ} {Y : ∀ u u', LoopTie D large₂ X u u' Cw} {Z : TermLocs D X}
    {cN : D.what₂.Word → D.what₂.Word → ℝ} {Vm : ValMap D.R.k D.R.rS}
    {Ca Cq C3 C0 C' Cl Cg cb Cu cT CT CA CA' Ce C1 C2 C3' C4 c5 ep0 CV : ℝ}
    (h1 : IntegralityFromMetric D large₂ X Cw Y Z cN Vm Ca Cq C0 C' Cl Cg cb Cu cT CT CA CA' Ce)
    (h2 : HodgeTateFromSandwich D large₂ C3 C0 C' Cl Cg cb Cu cT CT C1 C2 C3' C4 c5 CA ep0 CV) :
    Stmt D large₂ X Cw Y Z cN Vm Ca Cq C3 C0 C' Cl Cg cb Cu cT CT CA CA' Ce C1 C2 C3' C4 c5 :=
  fun hT hA hH => ⟨h1 hT hA.1 hH, (h2 hT hA.2 hH).1⟩
end Formalism.MainNotions.LocalBesselAndTopKernel
