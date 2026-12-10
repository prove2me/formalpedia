-- Prove2me | Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabFixedOfTypesTrue
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabFixedOfTypesTrue
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T14:32:28.670932+00:00
-- url     : https://prove2.me/theorems/0f56b13f-37cd-5865-bae6-9ca134a11779
-- title:
--   Lab Fixed Of Types True
-- statement:
--   Definitions and structural lemmas for Lab Fixed Of Types True, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabFixedOfTypesTrue.lean

import Mathlib
import Definitions.hex_53.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CoefDuty.OPinModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.HeightCounting GlobalTheory.Mem.Col2
def LabFixed (D : D7) : Prop :=
  GlobalTheory.SerSys.LabTie D fun k => @GlobalTheory.Mem.TypePl.labDat (D.host.g k) ⟨D.host.g_prime k⟩
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}
example (hL : GlobalTheory.Published.LocalLanglandsGL) : NCondition := NX hL (OExt hL)
end GlobalTheory.CoefDuty.OPinModel
end


