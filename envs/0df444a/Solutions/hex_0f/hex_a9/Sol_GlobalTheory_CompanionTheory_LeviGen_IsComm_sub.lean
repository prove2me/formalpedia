-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviGen.IsComm.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:58:40.297569+00:00
-- url     : https://prove2.me/submissions/e0244360-e4d3-47a0-956f-e402352125c1

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Theorems.hex_35.hex_b7.Thm_GlobalTheory_CompanionTheory_LeviGen_prX_sub
import Theorems.hex_80.hex_74.Thm_GlobalTheory_CompanionTheory_LeviGen_prY_sub
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {s : A →+* A} {n r : ℕ} {J : Matrix (Fin n) (Fin n) A}
  {X Y : Matrix (Fin n) (Fin r) A}
variable {G : Matrix (Fin n) (Fin n) A}
namespace GlobalTheory.CompanionTheory.LeviGen
namespace IsComm
theorem _root_.solution {d e : Fin r → A} (hd : IsComm s J X Y G d) (he : IsComm s J X Y G e) : IsComm s J X Y G (d - e) := by
  refine ⟨?_, ?_⟩
  · rw [prX_sub, Matrix.mul_sub, Matrix.sub_mul, hd.1, he.1]
  · rw [prY_sub, Matrix.mul_sub, Matrix.sub_mul, hd.2, he.2]
end IsComm
end GlobalTheory.CompanionTheory.LeviGen
