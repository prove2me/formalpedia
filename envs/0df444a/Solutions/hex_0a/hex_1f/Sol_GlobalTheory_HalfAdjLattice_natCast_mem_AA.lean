-- Prove2me | solution 1 for GlobalTheory.HalfAdjLattice.natCast_mem_AA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:43:37.840931+00:00
-- url     : https://prove2.me/submissions/f97f585c-b71d-47b5-ac31-d8005a73a856

import Mathlib
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentSumSelfDualFramesBound
import Theorems.hex_d4.hex_6e.Thm_GlobalTheory_HalfAdjLattice_halfDifferent_ne_bot
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.HalfAdjLattice
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas.Lat
variable {D : D7}
namespace GlobalTheory.HalfAdjLattice
theorem _root_.solution (k : ℕ) : ((k * Ideal.absNorm D.host.ccK : ℕ) : D.host.E) ∈ D.host.AA := by
  have h1 := Ideal.mem_map_of_mem (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) (Ideal.absNorm_mem D.host.ccK)
  rw [map_natCast] at h1
  have h2 : ((k * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∈ D.host.ccE := by
    rw [Nat.cast_mul]; exact Ideal.mul_mem_left _ _ h1
  have h3 : ((k * Ideal.absNorm D.host.ccK : ℕ) : D.host.E) ∈
      (D.host.ccE : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) :=
    (FractionalIdeal.mem_coeIdeal _).2 ⟨_, h2, map_natCast _ _⟩
  have hb : (D.host.𝔟 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 halfDifferent_ne_bot
  have h4 : (1 : D.host.E) ∈ D.host.AA0 := by
    unfold Formalism.BasicNotions.Host.AA0
    rw [FractionalIdeal.mem_inv_iff hb]
    intro y hy
    rw [one_mul]
    exact FractionalIdeal.coeIdeal_le_one hy
  have h5 := FractionalIdeal.mul_mem_mul h3 h4
  rwa [mul_one] at h5
end GlobalTheory.HalfAdjLattice
