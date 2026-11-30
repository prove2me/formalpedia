-- Prove2me | Definitions.hex_1f.hex_65.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExpansionAllPlacesOfPlace
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExpansionAllPlacesOfPlace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:17:59.454487+00:00
-- url     : https://prove2.me/theorems/1f65b3f9-7e34-4ca3-837d-504c7cfa1a9a
-- title:
--   Expansion All Places Of Place
-- statement:
--   Definitions and structural lemmas for Expansion All Places Of Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ExpansionAllPlacesOfPlace.lean

import Definitions.hex_98.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DworkExponentialRestrictions
import Theorems.hex_db.hex_c9.Thm_Formalism_FG_SolveVAux_low_add
import Theorems.hex_04.hex_a6.Thm_Formalism_FG_SolveVAux_low_mono
import Theorems.hex_c4.hex_56.Thm_Formalism_FG_SolveVAux_low_mul
import Theorems.hex_70.hex_3c.Thm_Formalism_FG_SolveVAux_low_mul_sub
import Theorems.hex_07.hex_cf.Thm_Formalism_FG_SolveVAux_low_neg
import Theorems.hex_14.hex_21.Thm_Formalism_FG_SolveVAux_low_one_iff
import Theorems.hex_e4.hex_18.Thm_Formalism_FG_SolveVAux_low_pow
import Theorems.hex_45.hex_d9.Thm_Formalism_FG_SolveVAux_low_sub
import Theorems.hex_5d.hex_9b.Thm_Formalism_FG_SolveVAux_low_zero
import Theorems.hex_3c.hex_ba.Thm_Formalism_InvariantFactorPaths_G7_eq_of_low
import Theorems.hex_74.hex_11.Thm_Formalism_LT_InvIntP_low_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser eq_of_low)
open Formalism.FG.SolveVAux (Low low_zero low_mono low_add low_sub low_neg low_mul low_pow low_one_iff low_mul_sub)
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Rename₂
variable {κ σ R : Type} [Finite κ] [CommRing R] (φ : κ → σ)
end Rename₂
section RenField
variable {κ σ K : Type} [Finite κ] [Field K] (φ : κ → σ)
def altS (p : ℕ) {ι : Type} [DecidableEq ι] (x : ℕ → ι) : MvPowerSeries ι K :=
  fun n => ∑ l ∈ range (n.degree + 1), if n = Finsupp.single (x l) (p ^ (2 * l)) then (-1) ^ l else 0
def altPart (p : ℕ) {ι : Type} (x : ℕ → ι) (M : ℕ) : MvPowerSeries ι K :=
  ∑ l ∈ range M, MvPowerSeries.C ((-1 : K) ^ l) * MvPowerSeries.X (x l) ^ (p ^ (2 * l))
end RenField
section Places
variable {p : ℕ} [hp : Fact p.Prime]
variable (X : Sys p)
end Places
end Formalism.MainNotions.FormalGroupSystem.Pf


