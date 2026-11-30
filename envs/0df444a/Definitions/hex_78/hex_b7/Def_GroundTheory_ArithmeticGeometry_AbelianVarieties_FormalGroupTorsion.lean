-- Prove2me | Definitions.hex_78.hex_b7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupTorsion
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupTorsion
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:41:06.420317+00:00
-- url     : https://prove2.me/theorems/78b776e2-779f-5c14-90a6-26c14bfd0926
-- title:
--   Formal Group Torsion
-- statement:
--   Definitions and structural lemmas for Formal Group Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupTorsion.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupFiltration
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Theorems.hex_98.hex_94.Thm_P2M_GroundTheory_LocalField_FormalGroup_Hom_constantCoeff_eq_zero__3b2369d895ac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing GroundTheory.LocalField.FormalGroup
section FormalGroupPoints
variable {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
namespace MaxIdealPoint
variable {F G H : FormalGroup 𝒪}
def homApply (f : Hom F G) (x : MaxIdealPoint F) : MaxIdealPoint G :=
  mk (psEvalAt (f.toPowerSeries : MvPowerSeries Unit 𝒪) fun _ => x.val)
    (psEvalAt_mem (by rw [f.constantCoeff_eq_zero']; exact zero_mem _) fun _ => x.val_mem)
def evalPointHom {σ : Type*} [Finite σ] (x : σ → MaxIdealPoint F) : F.Point σ →+ MaxIdealPoint F :=
  AddMonoidHom.mk' (evalPoint x) (evalPoint_add x)
end MaxIdealPoint
end FormalGroupPoints
section E1
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [(W.map (algebraMap 𝒪 K)).IsElliptic] [DecidableEq K]
end E1
end
end GroundTheory.Arith.Abelian


