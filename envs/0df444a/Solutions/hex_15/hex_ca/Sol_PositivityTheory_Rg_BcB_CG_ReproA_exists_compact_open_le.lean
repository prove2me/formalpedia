-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.ReproA.exists_compact_open_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:42.429382+00:00
-- url     : https://prove2.me/submissions/1dc4cf43-2f0c-4b00-a902-9cb4853b4fb9

import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_c9.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PReproA
import Theorems.hex_6e.hex_2f.Thm_GlobalTheory_GLIntegral_exists_isOpen_isCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField GlobalTheory.CuspRep
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.ReproA
namespace PositivityTheory.Rg.BcB.CG.ReproA
theorem _root_.solution (E : Type) [Field E] [NumberField E] (N : ℕ) (K : Subgroup (GL (Fin N) (Af E)))
    (hK : IsOpen (K : Set (GL (Fin N) (Af E)))) :
    ∃ K0 : Subgroup (GL (Fin N) (Af E)), K0 ≤ K ∧ IsOpen (K0 : Set (GL (Fin N) (Af E))) ∧
      IsCompact (K0 : Set (GL (Fin N) (Af E))) := by
  obtain ⟨U, hUo, hUc⟩ := GlobalTheory.GLIntegral.exists_isOpen_isCompact E N
  refine ⟨K ⊓ U, inf_le_left, ?_, ?_⟩
  · exact hK.inter hUo
  · exact hUc.inter_left (K.isClosed_of_isOpen hK)
end PositivityTheory.Rg.BcB.CG.ReproA
