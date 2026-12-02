-- Prove2me | solution 1 for UpperTheory.V.Pa.alSel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:15:09.347643+00:00
-- url     : https://prove2.me/submissions/15a29c78-b530-4efb-bdfc-94b05a1b6927

import Definitions.hex_ab.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EpC
import Definitions.hex_31.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_DefUTest
import Definitions.hex_31.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_DefUSel
import Definitions.hex_ff.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_AlSel
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_b9.hex_c0.Thm_UpperTheory_V_Pa_defUSel
import Theorems.hex_b2.hex_72.Thm_UpperTheory_V_Pa_defUTest
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (S : Ctx l), (∀ α ∈ S.Tp, S.alC α ∈ SelP S.h S.x S.F ∧ BndM S.x.t (S.alC α)) ∧ (∀ μ ∈ S.La, S.laC μ ∈ SelM S.h S.x S.F ∧ BndM S.x.t (S.laC μ)) ∧ (∀ (ι : Type) [Fintype ι] (c : ι → S.F) (α : ι → S.Bh →+ S.F), S.alC (∑ i, c i • α i) = ∑ i, c i • S.alC (α i)) ∧ ∀ (ι : Type) [Fintype ι] (c : ι → S.F) (μ : ι → S.U.N →+ S.F), S.laC (∑ i, c i • μ i) = ∑ i, c i • S.laC (μ i) := by
  intro l _ S
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α hα
    obtain ⟨u, ψ, hU, -, h2⟩ := defUTest l S 1 (fun _ => α) (fun _ => 0) 0 (fun _ => hα)
      (fun _ => S.La.zero_mem) (by intro b y; simp)
    have h := defUSel l _ _ _ S.h S.n S.x 1 u ψ hU 0
    rw [h2 0] at h
    exact h.1
  · intro μ hμ
    obtain ⟨u, ψ, hU, h1, -⟩ := defUTest l S 1 (fun _ => 0) (fun _ => μ) 0 (fun _ => S.Tp.zero_mem)
      (fun _ => hμ) (by intro b y; simp)
    have h := defUSel l _ _ _ S.h S.n S.x 1 u ψ hU 0
    rw [h1 0] at h
    exact h.2
  · intro ι _ c α
    funext g
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Ctx.alC]
    simp only [← smul_mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    ext i j
    simp [Matrix.map_apply, Matrix.sum_apply, AddMonoidHom.finset_sum_apply]
  · intro ι _ c μ
    funext g
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Ctx.laC]
    simp only [← smul_mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    ext i j
    simp [Matrix.map_apply, Matrix.sum_apply, AddMonoidHom.finset_sum_apply]
end UpperTheory.V.Pa
