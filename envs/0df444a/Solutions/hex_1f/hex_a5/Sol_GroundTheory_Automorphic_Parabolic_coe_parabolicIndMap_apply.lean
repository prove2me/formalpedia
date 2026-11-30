-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.coe_parabolicIndMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:34:47.676141+00:00
-- url     : https://prove2.me/submissions/0e73261e-bbeb-4c09-92e6-a46577192469

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries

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
open GroundTheory GroundTheory.Automorphic
open Function Parabolic
universe u
open GroundTheory.Automorphic.Parabolic
open Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β : Fin n → ℕ} {W W' W'' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup W''] [Module ℂ W''] {σ : Representation ℂ (levi F n β) W}
  {σ' : Representation ℂ (levi F n β) W'} {σ'' : Representation ℂ (levi F n β) W''}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (f : Representation.IntertwiningMap σ σ')
    (φ : parabolicIndSpace F n β σ) (x : GL (Fin n) F) :
    ((parabolicIndMap f φ : parabolicIndSpace F n β σ') : GL (Fin n) F → W') x =
      f ((φ : GL (Fin n) F → W) x) := rfl
end GroundTheory.Automorphic.Parabolic
