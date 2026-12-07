-- Prove2me | Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:59:02.475041+00:00
-- url     : https://prove2.me/theorems/89192ae7-5ad7-5f55-bfce-193388948c3b
-- title:
--   Exists Unit Of Comm
-- statement:
--   Definitions and structural lemmas for Exists Unit Of Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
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
namespace GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] (s : A →+* A) {n r : ℕ} (J : Matrix (Fin n) (Fin n) A)
  (X Y : Matrix (Fin n) (Fin r) A)
def prX (d : Fin r → A) : Matrix (Fin n) (Fin n) A := X * diagonal d * cT s Y * J
def prY (d : Fin r → A) : Matrix (Fin n) (Fin n) A := Y * diagonal d * cT s X * J
def onPart (Q g : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A := 1 - Q + g * Q
def ind (I : Set (Fin r)) : Fin r → A := I.indicator fun _ => 1
end GlobalTheory.CompanionTheory.LeviGen
open Matrix
open Formalism.UG (cT)
noncomputable section
namespace GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {s : A →+* A} {n r : ℕ} {J : Matrix (Fin n) (Fin n) A}
  {X Y : Matrix (Fin n) (Fin r) A}
section Basic
end Basic
section Frame
variable (hxx : cT s X * J * X = 0) (hyy : cT s Y * J * Y = 0) (hxy : cT s X * J * Y = 1)
  (hyx : cT s Y * J * X = 1)
end Frame
end GlobalTheory.CompanionTheory.LeviGen
open Matrix
open Formalism.UG (cT)
noncomputable section
namespace GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {s : A →+* A} {n : ℕ} {J : Matrix (Fin n) (Fin n) A}
section OnPart
variable {Q Q' G H : Matrix (Fin n) (Fin n) A}
end OnPart
section FrameComm
end FrameComm
end GlobalTheory.CompanionTheory.LeviGen
open Matrix
open Formalism.UG (cT)
noncomputable section
namespace GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {s : A →+* A} {n r : ℕ} {J : Matrix (Fin n) (Fin n) A}
  {X Y : Matrix (Fin n) (Fin r) A}
variable (s J X Y) in

def prj (d : Fin r → A) : Matrix (Fin n) (Fin n) A := prX s J X Y d + prY s J X Y d
variable (s J X Y) in

def IsComm (G : Matrix (Fin n) (Fin n) A) (d : Fin r → A) : Prop :=
  G * prX s J X Y d = prX s J X Y d * G ∧ G * prY s J X Y d = prY s J X Y d * G
section Comm
variable {G : Matrix (Fin n) (Fin n) A}
variable (hxx : cT s X * J * X = 0) (hyy : cT s Y * J * Y = 0) (hxy : cT s X * J * Y = 1)
  (hyx : cT s Y * J * X = 1)
include hxx hyy hxy hyx
end Comm
end GlobalTheory.CompanionTheory.LeviGen
namespace GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {r : ℕ}
end GlobalTheory.CompanionTheory.LeviGen


