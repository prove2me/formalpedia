-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibreCounting.nlam_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:22:49.337677+00:00
-- url     : https://prove2.me/submissions/ddd8016d-ab2c-4b42-8b3f-1246c94027f0

import Mathlib
import Definitions.hex_bc.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OrthXflagMaps
import Definitions.hex_bc.hex_dc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PerpIffOrth
import Theorems.hex_7b.hex_6f.Thm_Formalism_L2_SG_Pf_FibreCounting_perp_iff_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T T' : D.host.E} {F : FlagG (VS D) D.R.rS T} (F0' : FlagG (VS D) D.R.rS T')
variable {F0'}
namespace Formalism.L2.SG.Pf.FibreCounting
theorem _root_.solution {Λ₀ : Submodule (𝓞 D.host.E) (VS D).V} {ν : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hν : ν ∈ NLam Λ₀ (lf D F0')) : ∀ y ∈ perpS (VS D) F0'.X, ν y - y ∈ F0'.X :=
  fun y hy => hν.2.2 y ((perp_iff_orth F0').1 hy)
end Formalism.L2.SG.Pf.FibreCounting
