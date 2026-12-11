-- Prove2me | Definitions.hex_c9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportIdentityOfMemComponentGroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportIdentityOfMemComponentGroup
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-11T05:41:05.249887+00:00
-- url     : https://prove2.me/theorems/c9458854-079f-5500-aec8-943831875432
-- title:
--   Is Transport Identity Of Mem Component Group
-- statement:
--   Definitions and structural lemmas for Is Transport Identity Of Mem Component Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTransportIdentityOfMemComponentGroup.lean

import Mathlib
import Definitions.hex_97.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransp
import Definitions.hex_e3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransporterMovesFrameReadsInverse
import Definitions.hex_98.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueUpToTargetGroup
import Definitions.hex_b5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdentityTransportsComponentToItself
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
namespace GlobalTheory.ShareOn.OneFrame
section Geo
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.LevelCusp
open GlobalTheory.Dict (castFr)
open scoped Matrix CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l}
variable {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} {U : Formalism.L2.PjFree.Unf Xo c σ r}
end Geo
section Frames
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end Frames
end GlobalTheory.ShareOn.OneFrame
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA GlobalTheory.ShareOn
namespace GlobalTheory.ShareOn
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.ShareOn
end


