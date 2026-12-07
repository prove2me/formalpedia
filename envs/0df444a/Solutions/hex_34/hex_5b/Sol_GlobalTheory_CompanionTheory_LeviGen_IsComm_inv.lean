-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviGen.IsComm.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:58:09.406262+00:00
-- url     : https://prove2.me/submissions/554d32bc-e9f9-4ff1-8f7a-ceee6bba0058

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Theorems.hex_c0.hex_c5.Thm_GlobalTheory_CompanionTheory_LeviGen_comm_inv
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
theorem _root_.solution {H : Matrix (Fin n) (Fin n) A} (hGH : G * H = 1) (hHG : H * G = 1) {d : Fin r → A}
    (hd : IsComm s J X Y G d) : IsComm s J X Y H d := ⟨comm_inv hd.1 hGH hHG, comm_inv hd.2 hGH hHG⟩
end IsComm
end GlobalTheory.CompanionTheory.LeviGen
