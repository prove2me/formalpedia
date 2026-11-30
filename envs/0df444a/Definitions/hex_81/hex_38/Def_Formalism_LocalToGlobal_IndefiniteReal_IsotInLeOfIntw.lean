-- Prove2me | Definitions.hex_81.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_IsotInLeOfIntw
-- name    : Formalism_LocalToGlobal_IndefiniteReal_IsotInLeOfIntw
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:42:15.722879+00:00
-- url     : https://prove2.me/theorems/81384066-fb61-5c80-9d9f-91171059344f
-- title:
--   Isot In Le Of Intw
-- statement:
--   Definitions and structural lemmas for Isot In Le Of Intw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsotInLeOfIntw.lean

import Definitions.hex_af.hex_c2.Def_Formalism_LocalToGlobal_IndefiniteReal_CompZeroOfOrth
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory
open scoped TensorProduct
namespace Formalism.IndefR.principalLevelFrame
section Indep
variable {A : Type} [AddCommGroup A] [Module ℂ A]
end Indep
section F
attribute [local instance] Formalism.BasicNotions.Host.cmStar
local instance instCMHostF (D : Formalism.BasicNotions.D7) : IsCMField D.host.E := D.host.isCMField_hostE
variable {D : Formalism.BasicNotions.D7} {n : ℕ}
variable {Y W : Formalism.BasicNotions.TH.HSp D} {SpY SpW : D.what₂.Tau → SPar}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
open Classical in

def IsotF (PY : RowPsi Y n) (MY : Mult.DSModel Y SpY) (JY : Bool → Set (GA D Y)) (χY : Bool → GA D Y → ℂ)
    (eY : Bool → (GA D Y → ℂ) →ₗ[ℂ] (GA D Y → ℂ)) (PW : RowPsi W n) (MW : Mult.DSModel W SpW) (JW : Set (GA D W))
    (χW : GA D W → ℂ) (eW : (GA D W → ℂ) →ₗ[ℂ] (GA D W → ℂ)) : Prop :=
  DirectSum.IsInternal (fun σ : FTR θ PY MY JY χY eY =>
    (isotL θ PW MW JW χW eW (rowRepR θ σ)).comap (Mult.goodPart θ MW JW χW eW).subtype)
end F
end Formalism.IndefR.principalLevelFrame


