-- Prove2me | solution 1 for GlobalTheory.IntTerm.RecTerm.Gq_ptOf_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:32:42.09136+00:00
-- url     : https://prove2.me/submissions/d520ad53-16aa-455f-a368-face59e1e227

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_3a.hex_b6.Thm_GlobalTheory_IntTerm_Term_Gq_ptOf_ne_zero_iff
import Theorems.hex_3d.hex_05.Thm_GlobalTheory_IntTerm_exists_norm_eq
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_IntTerm_isFrame_recFrame
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u u' : D.what₂.Word}
theorem solution (t : RecTerm D u u') :
    Gq (starRingEnd D.host.E) ((D.mem u).A.T : D.host.E) ((D.mem u').A.T : D.host.E)
      (Formalism.MainNotions.S.ptMat t.ptOf) ≠ 0 ↔ t.G ≠ 0 ∧ t.At t.ptOf := by
  obtain ⟨ζ, h1, h2⟩ := exists_norm_eq u u'
  exact Term.Gq_ptOf_ne_zero_iff t (isFrame_recFrame D u) h1 h2
