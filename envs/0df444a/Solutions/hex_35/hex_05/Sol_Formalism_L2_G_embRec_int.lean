-- Prove2me | solution 1 for Formalism.L2.G.embRec_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:47:17.615176+00:00
-- url     : https://prove2.me/submissions/976fd9da-da46-449d-ac18-48aa2a604ccc

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b2.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWEx
import Definitions.hex_fc.hex_f2.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWRec
import Theorems.hex_68.hex_fc.Thm_Formalism_L2_G_val_nonneg_iff
import Theorems.hex_9d.hex_d9.Thm_Formalism_BasicNotions_resChar_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_60.hex_8b.Thm_Formalism_L2_G_induces_tauAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (D : D7)
variable (w : D.what₂.places.Pl) [Fact (D.what₂.places.resChar w).Prime] (n : ℕ)
namespace Formalism.L2.G
theorem _root_.solution (x : D.what₂.LL) :
    (0 : WithTop ℤ) ≤ D.what₂.places.val w x ↔
      embRec D w n x ∈ Set.range (algebraMap (ORec D w n) (KfRec D w n)) := by
  rw [val_nonneg_iff]
  exact induces_tauAt (D.plEq w) (resChar_mem D w) x
end Formalism.L2.G
