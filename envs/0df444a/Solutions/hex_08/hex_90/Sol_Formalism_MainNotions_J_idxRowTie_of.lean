-- Prove2me | solution 1 for Formalism.MainNotions.J.idxRowTie_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:21:02.718493+00:00
-- url     : https://prove2.me/submissions/37704eea-f8c7-45f7-8e66-687758076dfd

import Mathlib
import Definitions.hex_fc.hex_86.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLp
import Definitions.hex_b7.hex_4d.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLe
import Definitions.hex_7b.hex_66.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLq
import Theorems.hex_8d.hex_45.Thm_Formalism_MainNotions_J_idxRowLoc_eq
import Theorems.hex_be.hex_ea.Thm_Formalism_MainNotions_J_finprod_typed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Finset NumberField IsDedekindDomain Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (h : ∀ i, StandardLattice.SplitsF D (D.host.g i)) : IdxRowTie D := by
  have : ∀ i, Fact (D.host.g i).Prime := fun i => ⟨D.host.g_prime i⟩
  unfold IdxRowTie StandardLattice.idxSig LocalBesselAndTopKernel.idxRows
  rw [finprod_typed D h (fun N => LocalBesselAndTopKernel.cardGL (N : ℝ) D.R.r /
    ((N : ℝ) ^ LocalBesselAndTopKernel.dimNS D * (N : ℝ) ^ (D.R.k * (D.R.k - 1) / 2))),
    idxRowLoc_eq _ _ _ D.R.m_even D.R.two_le_m, idxRowLoc_eq _ _ _ D.R.m_even D.R.two_le_m]
  rfl
end Formalism.MainNotions.J
