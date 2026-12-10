-- Prove2me | Definitions.hex_67.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JoinSubspaceRealDataExists
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JoinSubspaceRealDataExists
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T15:15:40.792992+00:00
-- url     : https://prove2.me/theorems/675ecad5-cc71-58f5-add4-6c632e6331eb
-- title:
--   Join Subspace Real Data Exists
-- statement:
--   Definitions and structural lemmas for Join Subspace Real Data Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/JoinSubspaceRealDataExists.lean

import Mathlib
import Definitions.hex_69.hex_37.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwArgs
import Definitions.hex_14.hex_06.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_See
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToSTiesRPin
import Definitions.hex_af.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JoinSIOnV0
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SeeExJoinPin
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodOperatorSpectrum
import Definitions.hex_c1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelJoinOnV0Three
import Definitions.hex_c5.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_JoinSI
import Definitions.hex_c9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealPins
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain MeasureTheory
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.Theta Formalism.L2.SG.RowsJoinPinned
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.ColDict
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.SRe GlobalTheory.Mem.SJ
namespace GlobalTheory.Mem.KJoinLat
section
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Yd cX}
  {R : Formalism.L2.RecT ex} {S : Formalism.L2.SG.SpectralTiesReal.STiesR R} {P : RowSideFamily ex}
  {Dcf : ∀ Zs : DefSub P.A3.fam3.amb3, DefCols (P.A3.side3 P.Ps P.ψs Zs)} {Spf : ∀ Zs, SPer (Dcf Zs)}
  {Zscf : DefSub P.A3.fam3.amb3 → IndefScale P.A3.fam3.base3} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
end
end GlobalTheory.Mem.KJoinLat


