-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.normInducing_eq_one_of_mem_unipotentRadical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:44:45.452347+00:00
-- url     : https://prove2.me/submissions/ff0cd8e8-c16b-444e-81e7-94bcbe8458f3

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
import Theorems.hex_f0.hex_d7.Thm_GroundTheory_Automorphic_Parabolic_normLeviParSqrtModular_eq_one_of_mem_unipotentRadical
import Theorems.hex_f1.hex_fb.Thm_GroundTheory_Automorphic_Parabolic_conj_mem_unipotentRadical_of_mem
import Theorems.hex_36.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_leviProj
import Theorems.hex_a6.hex_7c.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical_iff_leviProj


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
variable {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (σ : Representation ℂ (levi F n β) W) {w : Equiv.Perm (Fin n)}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (b : cellLeviSub F β δ w)
    (hb : ((b : levi F n δ) : GL (Fin n) F) ∈ unipotentRadical F n (β ∘ w)) :
    normInducing σ δ w b = 1 := by
  have hinner : cellInnerHom β δ w (cellLeviSubIncl F β δ w b) = 1 := by
    apply Subtype.ext
    show ((leviProj F n β (permConj F β w (Subgroup.inclusion cellLeviParabolic_le_blockUpper
      (cellLeviSubIncl F β δ w b))) : levi F n β) : GL (Fin n) F) = 1
    rw [(mem_unipotentRadical_iff_leviProj).1]
    · rfl
    · rw [coe_permConj]
      exact conj_mem_unipotentRadical_of_mem hb
  have hchar : normLeviParSqrtModular F δ (β ∘ w) (cellLeviSubIncl F β δ w b) = 1 :=
    normLeviParSqrtModular_eq_one_of_mem_unipotentRadical _ hb
  have hchar' : ((normLeviParSqrtModular F δ (β ∘ ⇑w)).comp (cellLeviSubIncl F β δ w)) b = 1 :=
    hchar
  refine LinearMap.ext fun v => ?_
  show ((normLeviParSqrtModular F δ (β ∘ ⇑w)).comp (cellLeviSubIncl F β δ w)) b •
    (innerJacquetRep β σ (δ ∘ ⇑w⁻¹)) (cellInnerHom β δ w (cellLeviSubIncl F β δ w b)) v = v
  rw [hchar', hinner, map_one, one_smul]
  rfl
end GroundTheory.Automorphic.Parabolic
