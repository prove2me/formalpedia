-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.kerC_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:05:44.723473+00:00
-- url     : https://prove2.me/submissions/00858303-8c7e-4691-ad4d-eeb5c4c2bc81

import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution {V W : HSp D} {χ χ' : chrA D} {Om : GA D V × GA D W →* Module.End ℂ (schC ψ V W)}
    (h : IsWeil ψ V W χ χ' Om) (Φ : schC ψ V W) {γ : GA D V} (hγ : γ ∈ GQ V) (g : GA D V) (x : GA D W) :
    kerC Om Φ (γ * g) x = kerC Om Φ g x := by
  unfold kerC
  have e : ((γ * g, x) : GA D V × GA D W) = (γ, 1) * (g, x) := by rw [Prod.mk_mul_mk, one_mul]
  rw [e, map_mul, Module.End.mul_apply, h.aut γ hγ 1 (one_mem _)]
end Formalism.L2.Fam.ThC
