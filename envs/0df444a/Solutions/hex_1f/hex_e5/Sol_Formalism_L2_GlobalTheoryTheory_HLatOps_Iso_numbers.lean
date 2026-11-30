-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.HLatOps.Iso.numbers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:35:27.774607+00:00
-- url     : https://prove2.me/submissions/8af4ad78-a485-44fd-a8ed-c1f89cde33ee

import Definitions.hex_55.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOps
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Theorems.hex_5d.hex_b7.Thm_Formalism_HN_rerealize


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {A B : HLat K}
namespace Formalism.L2.GlobalTheoryTheory.HLatOps
namespace Iso
theorem _root_.solution (I : Iso A B) (hX : FrameOK A) (hL : A.L.FG) :
    A.mu = B.mu ∧ A.muMax = B.muMax ∧ A.muMin = B.muMin ∧ A.lcv = B.lcv := by
  obtain ⟨h1, -, h3, h4, h5, -, -⟩ := rerealize K A.V A.ι B.V B.ι A.b A.X B.b B.X I.e.toLinearMap hX
    (I.frameOK hX) I.e.injective I.norm A.L hL
  rw [I.map_L] at h1 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold HLat.mu muDef; rw [h3]
  · unfold HLat.muMax muMaxDef; rw [h4]
  · unfold HLat.muMin muMinDef; rw [h5]
  · unfold HLat.lcv; rw [h1]
end Iso
end Formalism.L2.GlobalTheoryTheory.HLatOps
