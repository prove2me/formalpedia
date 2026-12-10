-- Prove2me | Definitions.hex_77.hex_c6.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_NormOneUnitIdealAlt
-- name    : Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_NormOneUnitIdealAlt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T04:56:16.714217+00:00
-- url     : https://prove2.me/theorems/77c6fc02-a93e-5264-87fb-59ae391a39ee
-- title:
--   Norm One Unit Ideal Alt
-- statement:
--   Definitions and structural lemmas for Norm One Unit Ideal Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/NormOneUnitIdealAlt.lean

import Definitions.hex_27.hex_ad.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_Reduction
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_f7.hex_56.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DetIdealsKernelNormOne
import Definitions.hex_f4.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDet
import Definitions.hex_12.hex_46.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H
def SmulSD (D : Car) : Prop :=
  letI := D.host.cmStar
  ∀ N (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (γ : Matrix.unitaryGroup (Fin N) D.host.E),
    SD D L → SD D (SDLat.smulLat (γ : Matrix (Fin N) (Fin N) D.host.E) L)
def NormOneUnitIdeal (D : Car) : Prop :=
  letI := D.host.cmStar
  ∀ z : unitary D.host.E, TaylorLogMetric.N1 D (Submodule.span (𝓞 D.host.E) {(z : D.host.E)})
section Paths
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Cd.Base D cc δ)
variable {B}
end Paths
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq


