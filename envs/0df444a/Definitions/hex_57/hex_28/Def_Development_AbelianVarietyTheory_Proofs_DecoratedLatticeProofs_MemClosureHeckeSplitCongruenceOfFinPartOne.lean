-- Prove2me | Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T21:01:05.070505+00:00
-- url     : https://prove2.me/theorems/5728c340-4ad4-5a04-91bf-b25bae89ab4b
-- title:
--   Mem Closure Hecke Split Congruence Of Fin Part One
-- statement:
--   Definitions and structural lemmas for Mem Closure Hecke Split Congruence Of Fin Part One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemClosureHeckeSplitCongruenceOfFinPartOne.lean

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetNormOne
import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Definitions.hex_25.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitChar
import Theorems.hex_47.hex_29.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_inv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_41.hex_66.Thm_Formalism_MainNotions_BridgeLemma_LocGen_inv
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Topology Filter
open Formalism.IndefR.Fin.U1 GlobalTheory.HeckeSplitAll.Approx
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HeckeSplitAll
section Local
variable {F : Type} [Field F] [NumberField F]
def GoodAt (N : ℕ) (Δ α β : F) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ‖algebraMap F (v.adicCompletion F) α - 1‖ ≤ ‖(N : v.adicCompletion F)‖ ∧
  ‖algebraMap F (v.adicCompletion F) β‖ ≤ ‖(N : v.adicCompletion F)‖ ∧
  ‖algebraMap F (v.adicCompletion F) (α * α - Δ * (β * β))‖ = 1
end Local
section Cut
variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
def cut {ε : S} (hε : ε * ε = ε) (x : Rˣ) : Rˣ where
  val := algebraMap S R ε * x + (1 - algebraMap S R ε)
  inv := algebraMap S R ε * (x⁻¹ : Rˣ) + (1 - algebraMap S R ε)
  val_inv := by
    have h : algebraMap S R ε * algebraMap S R ε = algebraMap S R ε := by rw [← map_mul, hε]
    linear_combination algebraMap S R ε ^ 2 * x.mul_inv + (2 - (x : R) - (x⁻¹ : Rˣ)) * h
  inv_val := by
    have h : algebraMap S R ε * algebraMap S R ε = algebraMap S R ε := by rw [← map_mul, hε]
    linear_combination algebraMap S R ε ^ 2 * x.mul_inv + (2 - (x : R) - (x⁻¹ : Rˣ)) * h
theorem idem_compl {ε : S} (hε : ε * ε = ε) : (1 - ε) * (1 - ε) = 1 - ε := by linear_combination hε
end Cut
section Main
variable {D : D7}
def epInf (F : Type) [Field F] [NumberField F] : AF F := pairA F 1 0
end Main
end GlobalTheory.HeckeSplitAll
end


