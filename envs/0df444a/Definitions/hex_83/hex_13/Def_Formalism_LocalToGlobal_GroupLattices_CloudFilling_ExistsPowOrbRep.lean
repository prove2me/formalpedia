-- Prove2me | Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
-- name    : Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:33:37.195233+00:00
-- url     : https://prove2.me/theorems/8313168b-1b96-4415-a316-1205b177d22b
-- title:
--   Exists Pow Orb Rep
-- statement:
--   Definitions and structural lemmas for Exists Pow Orb Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Theorems.hex_39.hex_42.Thm_Formalism_FrobeniusOrbits_mem_Psi_iff
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G
section Generic
variable {G : Type} [Group G] [Finite G] [OrbSec G] (z : G)
def orbOf (g : G) : Fin (nOrb z) := (orbEquiv z).symm (QuotientGroup.mk g)
end Generic
def tau1P (φ : Formalism.HC.Frame) (t : φ.A) : φ.Psi := ⟨φ.tau1 t, (Formalism.HC.Frame.mem_Psi_iff _).2 rfl⟩
abbrev zH (φ : Formalism.HC.Frame) (h : φ.A) : φ.Psi := zPsi φ (φ.iota h)
def vOfH (φ : Formalism.HC.Frame) (h t : φ.A) : Fin (nOrb (zH φ h)) := orbOf (zH φ h) (tau1P φ t)
def bsH (φ : Formalism.HC.Frame) (h t : φ.A) : φ.A :=
  φ.iotaInv ((orbRep (zH φ h) (vOfH φ h t) : φ.Psi) : φ.GG).2
end Formalism.L2.G


