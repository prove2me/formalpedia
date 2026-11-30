-- Prove2me | solution 1 for P2M_UpperTheory_Gal_KunnethLefschetz_Steps_kun__0a30edc7915e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:40:51.129282+00:00
-- url     : https://prove2.me/submissions/4a9c9971-b1ed-4c70-91d0-768d8a13527b

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_da.hex_a3.Def_Development_EtaleCohomology_EtaleTrace_FrobTraceOf
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_f1.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_IntOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace
open scoped TensorProduct DirectSum
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz
open UpperTheory.Gal.KunnethLefschetz.Steps
variable (H : Steps) (hI : In) (hT : TrIn) (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] (hl : (l : k) ≠ 0)
include H hI hl
namespace UpperTheory.Gal.KunnethLefschetz.Steps
theorem _root_.solution (d : ℕ) {X : Scheme.{0}} (p : X ⟶ S k) (hp : SP d p) : Kun l k d p :=
  H.kun l k d p (H.kunBij hI l k hl (H.ring hI l) d p hp)
end UpperTheory.Gal.KunnethLefschetz.Steps
