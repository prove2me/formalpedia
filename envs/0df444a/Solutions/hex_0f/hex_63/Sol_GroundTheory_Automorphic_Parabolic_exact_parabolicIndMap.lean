-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exact_parabolicIndMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:48:34.432822+00:00
-- url     : https://prove2.me/submissions/bf8ec7ac-7e6d-41a3-8828-3d006a0b0c65

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
import Theorems.hex_d5.hex_75.Thm_GroundTheory_Automorphic_Parabolic_exists_parabolicIndMap_eq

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
    (g : Representation.IntertwiningMap σ' σ'') (hf : Injective f) (hfg : Exact f g) :
    Exact (parabolicIndMap f) (parabolicIndMap g) := by
  intro φ
  constructor
  · intro hφ
    exact exists_parabolicIndMap_eq f hf φ fun x =>
      (hfg _).1 (congrFun (congrArg Subtype.val hφ) x)
  · rintro ⟨ψ, rfl⟩
    refine Subtype.ext (funext fun x => ?_)
    exact (hfg _).2 ⟨_, rfl⟩
end GroundTheory.Automorphic.Parabolic
