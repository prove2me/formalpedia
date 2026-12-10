-- Prove2me | Definitions.hex_21.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CouplingCosetEqChartPointCoset
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CouplingCosetEqChartPointCoset
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T14:32:21.28739+00:00
-- url     : https://prove2.me/theorems/21c2176e-b074-5bb4-b1b3-cafcff3c03d5
-- title:
--   Coupling Coset Eq Chart Point Coset
-- statement:
--   Definitions and structural lemmas for Coupling Coset Eq Chart Point Coset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CouplingCosetEqChartPointCoset.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwV
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl Kc Y cX} {t : KerEntTied ex} {u : D.what₂.Word} {μ : D.what₂.Tup} {St : ChainCharts D u μ}
end
end GlobalTheory.TwV
end


