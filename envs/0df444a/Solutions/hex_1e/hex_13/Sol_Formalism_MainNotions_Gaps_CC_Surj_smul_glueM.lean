-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Surj.smul_glueM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:29:46.933371+00:00
-- url     : https://prove2.me/submissions/ec546199-aa0c-4285-b9de-8a00aef42dc3

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_d9.hex_c8.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsAsmHformSmulRight
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_a8.hex_14.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerDenominator
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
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
theorem _root_.solution {e : I → R} (he : OrthogonalIdempotents e) (A : I → Matrix n n R) (i : I) :
    e i • glueM e A = e i • A i := by
  classical
  unfold glueM
  rw [Finset.smul_sum, Finset.sum_eq_single i]
  · rw [smul_smul, (he.idem i).eq]
  · intro j _ hj
    rw [smul_smul, he.ortho (Ne.symm hj), zero_smul]
  · intro h; exact absurd (Finset.mem_univ i) h
end Formalism.MainNotions.Gaps.CC.Surj
