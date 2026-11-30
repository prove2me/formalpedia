-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_det_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:02:15.505664+00:00
-- url     : https://prove2.me/submissions/30b8ee23-3cf9-4f4c-8f8d-d9158e8ab377

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
variable (O : Subring ℂ)
variable {O} {r : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution {M : Matrix (Fin r) (Fin r) ℂ} (h : bwD_Int O M) : M.det ∈ O := by
  have hM : M = O.subtype.mapMatrix (Matrix.of fun a b => (⟨M a b, h a b⟩ : O)) := by
    ext a b; rfl
  rw [hM, ← RingHom.map_det]
  exact Subtype.mem _
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
