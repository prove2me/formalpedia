-- Prove2me | Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T09:13:48.700926+00:00
-- url     : https://prove2.me/theorems/d06f5133-9630-4bcc-af15-098db1d7ff0f
-- title:
--   Exists Is Pre Divided Powers Of Generators
-- statement:
--   Definitions and structural lemmas for Exists Is Pre Divided Powers Of Generators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersOfGenerators.lean

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PowerSeries
namespace GlobalTheory.PDA.Gen
variable {B : Type} [CommRing B]
def IsExpType (f : PowerSeries B) : Prop :=
  ∀ m n, coeff m f * coeff n f = ((m + n).choose m : B) * coeff (m + n) f
def ser (g : ℕ → B) (a : B) : PowerSeries B := mk fun n ↦ a ^ n * g n
section Gen
variable {ι : Type} (x : ι → B) (g : ι → ℕ → B)
def E (c : ι →₀ B) : PowerSeries B := c.prod fun i a ↦ ser (g i) a
def L (c : ι →₀ B) : B := c.sum fun i a ↦ a * x i
def gam (n : ℕ) (y : B) : B := by
  classical exact if h : ∃ c, L x c = y then coeff n (E g h.choose) else 0
variable {x g}
end Gen
end GlobalTheory.PDA.Gen
namespace GlobalTheory.PDA
end GlobalTheory.PDA


