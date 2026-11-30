-- Prove2me | Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:15:04.904026+00:00
-- url     : https://prove2.me/theorems/fdb35e01-d87b-55e3-8a87-2750a66bf59c
-- title:
--   PHerm Extend
-- statement:
--   Definitions and structural lemmas for PHerm Extend, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PHermExtend.lean

import Mathlib
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
namespace HermExtend
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def blkSq (z : (Σ k, ι k) → ℂ) (k : K) : ℝ :=
  ∑ i, ‖z ⟨k, i⟩‖ ^ 2
def proj (z : (Σ k, ι k) → ℂ) : (Σ k, ι k × ι k) → ℂ :=
  fun q => z ⟨q.1, q.2.1⟩ * starRingEnd ℂ (z ⟨q.1, q.2.2⟩) * ((blkSq z q.1 : ℝ) : ℂ)⁻¹
def secAt (z₀ : (Σ k, ι k) → ℂ) (Q : (Σ k, ι k × ι k) → ℂ) : (Σ k, ι k) → ℂ :=
  fun p => ∑ j, Q ⟨p.1, (p.2, j)⟩ * z₀ ⟨p.1, j⟩
def coefAt (z₀ w : (Σ k, ι k) → ℂ) (k : K) : ℂ :=
  (∑ j, starRingEnd ℂ (w ⟨k, j⟩) * z₀ ⟨k, j⟩) * ((blkSq w k : ℝ) : ℂ)⁻¹
variable (ι) in

def blocksNe : Set ((Σ k, ι k) → ℂ) :=
  {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0}
local notation "𝕟" => ((⊤ : ℕ∞) : WithTop ℕ∞)
def unitPts (P : Ideal (MRing ι)) : Set ((Σ k, ι k) → ℂ) :=
  {z | z ∈ mcPts P ∧ ∀ k, blkSq z k = 1}
def logRatio (a : K → ℤ) (F : ((Σ k, ι k) → ℂ) → ℝ) (z : (Σ k, ι k) → ℂ) : ℝ :=
  Real.log (F z / refNorm a z)
variable {P : Ideal (MRing ι)} {a : K → ℤ} {F : ((Σ k, ι k) → ℂ) → ℝ}
open Classical in

def descend (P : Ideal (MRing ι)) (a : K → ℤ) (F : ((Σ k, ι k) → ℂ) → ℝ) (Q : (Σ k, ι k × ι k) → ℂ) : ℝ :=
  if h : ∃ z ∈ mcPts P, proj z = Q then logRatio a F h.choose else 0
end HermExtend
end GroundTheory.Heights₂.Heights.LowerBoundFree


