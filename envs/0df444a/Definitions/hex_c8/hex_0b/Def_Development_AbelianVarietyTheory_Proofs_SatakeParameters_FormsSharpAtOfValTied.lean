-- Prove2me | Definitions.hex_c8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormsSharpAtOfValTied
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormsSharpAtOfValTied
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T12:32:41.166239+00:00
-- url     : https://prove2.me/theorems/c80b6caf-2456-526e-b91e-2644e91cb32e
-- title:
--   Forms Sharp At Of Val Tied
-- statement:
--   Definitions and structural lemmas for Forms Sharp At Of Val Tied, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormsSharpAtOfValTied.lean

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
import Definitions.hex_01.hex_c5.Def_Formalism_LocalToGlobal_InertKernelTheory_K2OfAgreements
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FormsSharpTie
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms Formalism.L2.KerInert.K2
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc0 : G.Consts} {Dx : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc0 Dx cX}
end GlobalTheory.FormsSharpTie


