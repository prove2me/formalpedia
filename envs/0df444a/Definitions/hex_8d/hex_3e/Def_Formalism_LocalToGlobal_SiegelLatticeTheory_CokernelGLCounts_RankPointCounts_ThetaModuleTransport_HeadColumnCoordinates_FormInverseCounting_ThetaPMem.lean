-- Prove2me | Definitions.hex_8d.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_ThetaPMem
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_ThetaPMem
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:44:29.175438+00:00
-- url     : https://prove2.me/theorems/8d3ec2e9-521f-5eec-9434-ddde25f635df
-- title:
--   Theta PMem
-- statement:
--   Definitions and structural lemmas for Theta PMem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/ThetaPMem.lean

import Definitions.hex_94.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_FormPair
import Theorems.hex_e1.hex_e1.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_pair_b
import Theorems.hex_95.hex_e5.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_pair_e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
namespace Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
variable (hcj : ∀ x, cj (cj x) = x) (hO : ∀ x ∈ O, cj x ∈ O) (t t' : O)
variable {Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) O}
include hcj
def thetaP (hu₁ : IsUnit (Z₁.map O.subtype).det) (hu₂ : IsUnit (Z₂.map O.subtype).det)
    (hκ₁ : (Z₁.map O.subtype)⁻¹ (Fin.last r) (Fin.last r) = 0)
    (hκ₂ : (Z₂.map O.subtype)⁻¹ (Fin.last r) (Fin.last r) = 0) (p : PairSet O cj hO Z₁ Z₂) :
    DDc O cj (Z₁.map O.subtype) t t' ≃ₗ[O] DDc O cj (Z₂.map O.subtype) t t' :=
  thetaOf O cj hO t t' p.1.1 p.1.2 p.2.1.1 p.2.1.2 (pair_b O cj hcj hO hu₁ hu₂ p)
    (pair_e O cj hcj hO hu₁ hu₂ hκ₁ hκ₂ p)
end Formalism.L2.SG.LocalCountModules.LocCnt0LAlg


