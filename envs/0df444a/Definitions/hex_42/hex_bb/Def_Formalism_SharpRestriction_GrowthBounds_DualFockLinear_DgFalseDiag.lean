-- Prove2me | Definitions.hex_42.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DgFalseDiag
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DgFalseDiag
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:03:15.989979+00:00
-- url     : https://prove2.me/theorems/42bbdee5-796c-5146-8a6f-21a3ef04be4e
-- title:
--   Dg False Diag
-- statement:
--   Definitions and structural lemmas for Dg False Diag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DgFalseDiag.lean

import Definitions.hex_93.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_IsMultiHom
import Theorems.hex_c0.hex_df.Thm_Formalism_L2_G_Model_Nv_false_eq
import Theorems.hex_ed.hex_e4.Thm_Formalism_L2_G_Model_Nv_true_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model (Nv Nv_true_eq Nv_false_eq)
open scoped MonomialOrder
def Mv (R : Type) [CommRing R] (m : ℕ) (vec : Bool) (c : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1) × Fin (m + 1)) R :=
  if vec = true then initMinor R (fun _ : Fin 1 => c) (Nat.succ_le_succ (Nat.zero_le m))
  else initMinor R c.succAbove (Nat.le_succ m)
def dg (m : ℕ) (vec : Bool) (c : Fin (m + 1)) : Fin (m + 1) × Fin (m + 1) →₀ ℕ :=
  if vec = true then Finsupp.single (c, 0) 1
  else ∑ p : Fin m, Finsupp.single (c.succAbove p, Fin.castLE (Nat.le_succ m) p) 1
def sg (F : Type) [Field F] (m : ℕ) (vec : Bool) (c : Fin (m + 1)) : Fˣ :=
  if vec = true then 1 else (-1) ^ ((c : ℕ) + m)
end Formalism.MainNotions.TestSideCounting


