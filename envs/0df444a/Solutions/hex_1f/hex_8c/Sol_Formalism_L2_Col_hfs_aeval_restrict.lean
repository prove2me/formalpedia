-- Prove2me | solution 1 for Formalism.L2.Col.hfs_aeval_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:00:23.929761+00:00
-- url     : https://prove2.me/submissions/a4daa707-f48c-4dca-9e20-c214bbb806a7

import Mathlib
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_66.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HfsAevalRestrict
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Theorems.hex_d8.hex_07.Thm_UpperTheory_Reformulated_B_Qh20_hfs_aeval_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
open Polynomial Module.End
variable {L W : Type} [Field L] [AddCommGroup W] [Module L W]
namespace Formalism.L2.Col
theorem _root_.solution (f : Module.End L W) {p : Submodule L W} (h : ∀ x ∈ p, f x ∈ p) (q : L[X]) (x : p) :
    ((aeval (f.restrict h) q x : p) : W) = aeval f q x := by
  first | exact UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict .. | (apply UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict <;> assumption) | (intros; apply UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict <;> assumption) | (apply @UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict <;> assumption) | (intros; apply @UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict <;> assumption) | (apply @UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict <;> first | assumption | infer_instance) | exact @UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict L W ‹_› ‹_› ‹_› f p h q x | exact @UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict L W ‹_› ‹_› ‹_› f p h q | exact @UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict L W ‹_› ‹_› ‹_› f p h | exact @UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict L W ‹_› ‹_› ‹_› f p | exact @UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict L W ‹_› ‹_› ‹_› f | exact @UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict L W ‹_› ‹_› ‹_› | exact @UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict L W ‹_› ‹_› | exact @UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict L W ‹_› | exact @UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict L W | exact @UpperTheory.Reformulated.B.Qh20.hfs_aeval_restrict L
end Formalism.L2.Col
