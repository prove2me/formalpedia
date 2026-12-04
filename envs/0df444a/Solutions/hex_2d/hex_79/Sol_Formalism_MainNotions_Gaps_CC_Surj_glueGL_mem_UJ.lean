-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Surj.glueGL_mem_UJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:35:05.697928+00:00
-- url     : https://prove2.me/submissions/87bfd529-7aca-4dbe-be03-46bdc6dd87d0

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_d9.hex_c8.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsAsmHformSmulRight
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_a8.hex_14.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerDenominator
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Theorems.hex_67.hex_a2.Thm_Formalism_MainNotions_Gaps_CC_Surj_cT_glueM
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Surj
open Formalism.UG Formalism.UG.CS Formalism.UG.P
variable {R : Type} [CommRing R] {I : Type} [Fintype I] {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.MainNotions.Gaps.CC.Surj
theorem _root_.solution {e : I → R} (he : CompleteOrthogonalIdempotents e) (A : I → GL n R)
    (τ : R →+* R) (hτ : ∀ i, τ (e i) = e i) (J : Matrix n n R) (hA : ∀ i, A i ∈ UJ τ J) :
    glueGL he A ∈ UJ τ J := by
  show cT τ (glueM e (fun i => (A i : Matrix n n R))) * J * glueM e (fun i => (A i : Matrix n n R)) = J
  rw [cT_glueM τ hτ]
  conv_lhs => rw [← glueM_const he J]
  rw [glueM_mul he.toOrthogonalIdempotents, glueM_mul he.toOrthogonalIdempotents]
  have : (fun i => cT τ (A i : Matrix n n R) * J * (A i : Matrix n n R)) = fun _ => J := by
    funext i; exact hA i
  rw [this]
  exact glueM_const he J
end Formalism.MainNotions.Gaps.CC.Surj
