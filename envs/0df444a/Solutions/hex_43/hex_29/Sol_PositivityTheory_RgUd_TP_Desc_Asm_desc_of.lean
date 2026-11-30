-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Asm.desc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:43:10.119352+00:00
-- url     : https://prove2.me/submissions/e624c106-8532-4f7d-a3be-7a48a7f9e3c4

import Definitions.hex_91.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_PieceGood
import Definitions.hex_3d.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_DescOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Desc.Asm
theorem _root_.solution (hR : Restr k) (hP : PieceGood k) (p : ℕ) [Fact p.Prime] [CharP k p]
    (hU : PositivityTheory.RgUd.T.Desc.SLF.Unimod (k := k)) : Desc k := by
  refine ⟨fun n Z => mu Z, fun n Z hZ χ => ?_⟩
  obtain ⟨N, q, Z', hZ', hmu, hq, hr, hb, hpull⟩ := hR p n Z hZ
  obtain ⟨l, hl⟩ := hpull χ
  obtain ⟨m, F, hF, hg⟩ := hl fun χ' _ => hP p hU N q Z' hZ' hq hr hb χ'
  refine ⟨m, F, hF, fun i => (hg i).imp_right fun ⟨N', S, hS, hlt, hv⟩ ih => hv (ih N' S hS hlt)⟩
end PositivityTheory.RgUd.TP.Desc.Asm
