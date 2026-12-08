-- Prove2me | solution 2 for GroundTheory.BlockD.SatakeBound.lamS_comp_of_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:25:47.290478+00:00
-- url     : https://prove2.me/submissions/bc68ad14-760f-4094-9709-52a681b6cd15

import Mathlib
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Definitions.hex_c2.hex_42.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundGauss
import Definitions.hex_dc.hex_5b.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundGroup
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
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.SatakeBound
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GLnLocal Iwasawa Finset Matrix
open scoped ValuativeRel
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution {N : ℕ} {A B : Finset (Fin N)} {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ x, σ x ∈ B ↔ x ∈ A) : lamS B ∘ σ = lamS A := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold lamS; first | tauto | simp_all | grind | aesop)
