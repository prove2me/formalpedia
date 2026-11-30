-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.isConjI_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:11:36.000154+00:00
-- url     : https://prove2.me/submissions/ccb956c5-b901-44fe-b0bc-44d8ca328911

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Theorems.hex_ab.hex_88.Thm_GlobalTheory_Mem_Chr_conjPl_refl_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.Mem.Chr
theorem _root_.solution : IsConjI (RingEquiv.refl L) (MonoidHom.id (Ideles L)) where
  cont := continuous_id
  diag _ := rfl
  inf _ _ := rfl
  infRange _ y := ⟨y, rfl⟩
  loc v v' h k := by
    obtain rfl := (conjPl_refl_iff v v').1 h
    rfl
  locRange v v' h x := by
    obtain rfl := (conjPl_refl_iff v v').1 h
    exact ⟨x, rfl⟩
  val v v' h a := by
    obtain rfl := (conjPl_refl_iff v v').1 h
    exact ⟨rfl, rfl⟩
end GlobalTheory.Mem.Chr
