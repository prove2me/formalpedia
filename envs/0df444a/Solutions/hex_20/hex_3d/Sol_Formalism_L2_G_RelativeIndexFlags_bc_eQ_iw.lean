-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.bc_eQ_iw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:58:22.187259+00:00
-- url     : https://prove2.me/submissions/a51be55f-1811-42de-acf1-59b78fc8b98c

import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_f7.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_GramInvIntV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {p : ℕ} {G : GAtP p} (A : LocAt F E n G)
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution (v : Fin G.P.nV) (N : GL (Fin n) E) :
    bc ((A.eQ v : G.P.Qq v →+* (A.pl v).1.adicCompletion F)) (bc (A.iw v) N) = bc (A.phE v) N := by
  apply Units.ext
  exact Matrix.ext fun a b => (A.eQ v).apply_symm_apply _
end Formalism.L2.G.RelativeIndexFlags
