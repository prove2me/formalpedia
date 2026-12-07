-- Prove2me | Definitions.hex_4f.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ExtraTr
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ExtraTr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T03:35:52.731993+00:00
-- url     : https://prove2.me/theorems/4faad197-98d3-58e1-952f-c8a50249d6a3
-- title:
--   Extra Tr
-- statement:
--   Definitions and structural lemmas for Extra Tr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ExtraTr.lean

import Definitions.hex_ef.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_BuDefQEta
import Definitions.hex_b2.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_KapSharpTr
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_NchTieTr
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_91.hex_93.Thm_UpperTheory_GalC_kapSharp_tr
import Theorems.hex_f6.hex_c2.Thm_UpperTheory_GalC_nchTie_tr
import Theorems.hex_9c.hex_2b.Thm_UpperTheory_GalC_rrDef_tr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.GalC
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} (c : CutD D)
def raw : Gen.Raw D :=
  ⟨(layCut D c).eta, (layCut D c).eta_nonneg, (layCut D c).reEta _ (layCut D c).eta_nonneg, (layerCut_admissible D c).reEta _ _,
    (layCut D c).etaOk_reEta⟩
@[reducible] def ledTr (L : SizeData₂ D) : SizeData₂ (cut D c) := Gen.ledTr (raw c) L
set_option maxHeartbeats 1600000 in

def extraTr {L : SizeData₂ D} {gatT : GatTies D} {Gx : G.Inst D L} {Gy : G.LatInst D} {K : G.Consts} {X : DivX D} {cX : ExtraC}
    (ex : Extra D L gatT Gx Gy K X cX) :
    Extra (raw c).rec' (Gen.ledTr (raw c) L) (Gen.gatTr (raw c) gatT) (Gen.instTr (raw c) Gx) (Gen.latTr (raw c) Gy) K
      (Gen.divTr (raw c) X) cX :=
  Gen.extraTr (raw c) ex (nchTr c ex.nch) (nchTie_tr c ex.nch_tie) (xdTr c ex.xd)
    (show BaseLevelRowSide (cut D c) from ⟨sideTr c ex.p0.s⟩) (rrDef_tr c _ ex.rationalRoots_def) (ambTr c ex.amb) (ambTr c ex.amb0) (kapSharp_tr c)
end UpperTheory.GalC


