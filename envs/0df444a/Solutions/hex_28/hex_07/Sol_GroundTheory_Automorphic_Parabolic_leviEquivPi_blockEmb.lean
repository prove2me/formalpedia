-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.leviEquivPi_blockEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:20:10.369296+00:00
-- url     : https://prove2.me/submissions/fe91dbfb-c81a-402c-8e47-ea6fb703795b

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_2f.hex_e1.Def_GroundTheory_AutomorphicForms_CuspidalSplitting
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {δ : Fin n → ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (a : Set.range δ) (y : GL (Fin (blockSize δ a)) F) :
    leviEquivPi F δ (blockEmb F δ a y) = Pi.mulSingle a y := by
  show leviEquivPi F δ ((leviEquivPi F δ).symm (Pi.mulSingle a y)) = _
  exact (leviEquivPi F δ).apply_symm_apply _
end GroundTheory.Automorphic.Parabolic
