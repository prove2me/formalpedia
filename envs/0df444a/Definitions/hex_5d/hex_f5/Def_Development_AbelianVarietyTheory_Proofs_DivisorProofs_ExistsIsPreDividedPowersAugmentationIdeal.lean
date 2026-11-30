-- Prove2me | Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T09:16:27.789855+00:00
-- url     : https://prove2.me/theorems/5df510a9-00ee-4d45-b8d0-25d31b24dfc7
-- title:
--   Exists Is Pre Divided Powers Augmentation Ideal
-- statement:
--   Definitions and structural lemmas for Exists Is Pre Divided Powers Augmentation Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean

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
open DividedPowers
namespace GlobalTheory.PDA
def IsExpSer {R : Type} [CommRing R] (f : PowerSeries R) : Prop :=
  PowerSeries.coeff 0 f = 1 ∧ ∀ m n, PowerSeries.coeff m f * PowerSeries.coeff n f =
    ((m + n).choose m : R) * PowerSeries.coeff (m + n) f
variable {B : Type} [CommRing B]
def PDPoly.expTerm (Q : PDPoly B) (k : ℕ) (b : B) : PowerSeries Q.P :=
  if k = 0 then 1 else
    PowerSeries.mk fun n ↦ algebraMap B Q.P (b ^ n) * ((n.uniformBell k : Q.P) * Q.e (n * k))
def PDPoly.augExp (Q : PDPoly B) (p : Q.P) : PowerSeries Q.P := (Q.e.repr p).prod Q.expTerm
open Classical in

def PDPoly.augDP (Q : PDPoly B) (n : ℕ) (p : Q.P) : Q.P :=
  if p ∈ Q.aug then PowerSeries.coeff n (Q.augExp p) else 0
open PowerSeries Finset
end GlobalTheory.PDA


