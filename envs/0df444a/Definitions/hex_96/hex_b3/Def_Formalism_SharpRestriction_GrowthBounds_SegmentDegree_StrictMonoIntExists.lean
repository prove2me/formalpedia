-- Prove2me | Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T10:26:51.971511+00:00
-- url     : https://prove2.me/theorems/96b34977-109a-4f54-aec6-f440756c1931
-- title:
--   Strict Mono Int Exists
-- statement:
--   Definitions and structural lemmas for Strict Mono Int Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Theorems.hex_ee.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
section Supp
variable {σ τ R : Type*} [CommRing R]
def imgMon (g : σ → τ) (e : σ → ℕ) (m : σ →₀ ℕ) : τ →₀ ℕ := m.sum fun v n => Finsupp.single (g v) (e v * n)
end Supp
section Wt
variable {n' r K : ℕ}
def wtVS (v : Fin n' × Fin (r + K)) : ℕ :=
  if Even v.1.val then (if r ≤ v.2.val then 1 else 0) else (if v.2.val < r then 1 else 0)
end Wt
section Fr
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
def eFr (j : ℤ) : ℤ := F.fr j (r - 1)
variable {F} {L₁ N₁ : ℕ}
open Classical in

def nonW (F : Frames n' r) (j : ℤ) : Finset ℤ := (F.letters j).filter fun x => ¬ F.IsW j x
end Fr
section Seg
variable {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K]
def okVars (F : Frames n' r) (K : ℕ) (j : ℤ) : Set (ℤ × Fin (r + K)) :=
  {v | v.1 ∈ F.letters j ∧ (r ≤ v.2.val → ¬ F.IsW j v.1)}
end Seg
section Num
variable {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ)
def B1 : ℝ := X.La * X.a / ((p : ℝ) * Dat.k (r := r) K) + 10 * X.a * (p : ℝ) ^ (-(X.L₁ : ℤ))
variable {X p K}
end Num
section Main
variable {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r} {p : ℕ}
end Main
end Formalism.MainNotions.SelectionLemmas.Pf


