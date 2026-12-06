-- Prove2me | Definitions.hex_3d.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LimitbConv
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LimitbConv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:53:18.942488+00:00
-- url     : https://prove2.me/theorems/3d05e4f0-cfdd-52b6-a99a-656855dd71bf
-- title:
--   Limitb Conv
-- statement:
--   Definitions and structural lemmas for Limitb Conv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/LimitbConv.lean

import Definitions.hex_95.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PCompat
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space
import Theorems.hex_9c.hex_7c.Thm_GroundTheory_Automorphic_AdelicGLn_locallyCompactSpace
import Theorems.hex_fe.hex_82.Thm_GroundTheory_Automorphic_AdelicGLn_t2Space
import Theorems.hex_bc.hex_65.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_locallyCompactSpace
import Theorems.hex_06.hex_82.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_secondCountableTopology
import Theorems.hex_f8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_t2Space
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_10.hex_69.Thm_GroundTheory_Global_IdeleGroup_t2Space

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH lc_G sc_G lc_GLf sc_GLf t2_GL_finite_adeles borelSpaceH
namespace PositivityTheory.Rg.BcB.F.Rd.B
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
theorem sc_H : SecondCountableTopology (H E a b) :=
  (splitH (E := E) a b).toHomeomorph.symm.secondCountableTopology
theorem lc_H : LocallyCompactSpace (H E a b) :=
  (splitH (E := E) a b).toHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
theorem t2_block_group : T2Space (H E a b) :=
  (splitH (E := E) a b).toHomeomorph.t2Space
attribute [local instance] sc_H lc_H t2_block_group
end PositivityTheory.Rg.BcB.F.Rd.B
end


