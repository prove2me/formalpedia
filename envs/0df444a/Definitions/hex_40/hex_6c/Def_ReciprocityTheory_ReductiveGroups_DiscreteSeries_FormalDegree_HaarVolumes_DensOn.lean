-- Prove2me | Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:44:50.216861+00:00
-- url     : https://prove2.me/theorems/406c73be-e74c-4771-851f-24721ee4585b
-- title:
--   Dens On
-- statement:
--   Definitions and structural lemmas for Dens On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/DensOn.lean

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
abbrev KPair (ε : Fin n → Bool) : Type := {ab : Fin n × Fin n // ab.2 < ab.1 ∧ ε ab.1 = ε ab.2}
abbrev KCo (ε : Fin n → Bool) : Type := (Fin n → ℝ) × (KPair ε → ℂ)
def kMat {ε : Fin n → Bool} (w : KCo ε) : Matrix (Fin n) (Fin n) ℂ := fun a b =>
  if a = b then Complex.I * ((w.1 a : ℝ) : ℂ)
  else if h : b < a ∧ ε a = ε b then w.2 ⟨(a, b), h⟩
  else if h' : a < b ∧ ε b = ε a then -star (w.2 ⟨(b, a), h'⟩) else 0
abbrev GCo (ε : Fin n → Bool) : Type := KCo ε × (PCoord ε → ℂ)
def gMat {ε : Fin n → Bool} (s : GCo ε) : Matrix (Fin n) (Fin n) ℂ := kMat s.1 + pmat s.2
def expSet {ε : Fin n → Bool} (S : Set (GCo ε)) : Set (UJ ε) :=
  {g | ∃ s ∈ S, toM g = NormedSpace.exp (gMat s)}
def polSet {ε : Fin n → Bool} (S : Set (GCo ε)) : Set (UJ ε) :=
  {g | ∃ s ∈ S, toM g = NormedSpace.exp (kMat s.1) * NormedSpace.exp (pmat s.2)}
def DensOn {ε : Fin n → Bool} (ν : Set (GCo ε) → ENNReal) (d : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ > 0, ∀ S : Set (GCo ε), MeasurableSet S → (∀ s ∈ S, ‖s‖ < δ) →
    ν S ≤ ENNReal.ofReal ((1 + η) * d) * volume S ∧ ENNReal.ofReal ((1 - η) * d) * volume S ≤ ν S
end ReciprocityTheory.ChartRestriction.DS


