-- Prove2me | solution 1 for P2M_Formalism_L2_DIV_FamIn3_typesSep3_of__0e768ef1af18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:10:18.222156+00:00
-- url     : https://prove2.me/submissions/8ebf9db2-edcc-46ba-a438-0f9b399c82ea

import Mathlib
import Definitions.hex_48.hex_6a.Def_Formalism_LocalToGlobal_Divisibility_HeckeRI
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Theorems.hex_4a.hex_c9.Thm_Formalism_L2_DIV_DefFam3_typesSep3_of
import Theorems.hex_96.hex_e3.Thm_P2M_Formalism_L2_DIV_FamIn_typesSep_of__dc78fec864cf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.FamIn3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 I0 Ty T : Type} {m : ℕ} (A3 : FamIn3 K G Pl0 I0 Ty T m)
namespace Formalism.L2.DIV.FamIn3
theorem _root_.solution (hq : ∀ P, A3.A.q P ≠ 0) (h0 : ∀ P, A3.A.heckeR A3.A.μ0 (P, 0) = 1)
    (hc : Col.PairComm (A3.A.heckeR A3.A.μ0)) (hI : A3.fam3.TrISep) : A3.fam3.TypesSep3 := by
  exact DefFam3.typesSep3_of (F3 := A3.fam3) hc (FamIn.typesSep_of' A3.A hq h0) hI
end Formalism.L2.DIV.FamIn3
