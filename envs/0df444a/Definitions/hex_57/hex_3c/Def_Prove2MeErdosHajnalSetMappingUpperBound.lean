-- Prove2me | Definitions.hex_57.hex_3c.Def_Prove2MeErdosHajnalSetMappingUpperBound
-- name    : Prove2MeErdosHajnalSetMappingUpperBound
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:31:34.010921+00:00
-- url     : https://prove2.me/theorems/573cb070-3bd2-5dc3-a508-85fee0ebb60c
-- title:
--   The logarithmic upper bound for the Erdős–Hajnal set-mapping threshold — definitions
-- statement:
--   An exterior map names a point outside every proper subset and its value on the full set is unused. An h-set sees a name when some subset is mapped to that name. The unrestricted finite condition permits any color on any subset.
-- source:
--   Erdős–Hajnal, 1968 paper pp. 345–348 and Erdős Problem 624, https://www.erdosproblems.com/624

import Mathlib

namespace Prove2MeErdosHajnalSetMappingUpperBound

def Exterior {n : ℕ} (f : Finset (Fin n) → Fin n) : Prop :=
  ∀ A : Finset (Fin n), A ≠ Finset.univ → f A ∉ A

def ExteriorCovers {n : ℕ} (f : Finset (Fin n) → Fin n) (h : ℕ) : Prop :=
  ∀ Y : Finset (Fin n), Y.card=h → ∀ c : Fin n,
    ∃ A : Finset (Fin n), A ⊆ Y ∧ A ≠ Finset.univ ∧ f A=c

def Covers {n q : ℕ} (f : Finset (Fin n) → Fin q) (h : ℕ) : Prop :=
  ∀ Y : Finset (Fin n), Y.card=h → ∀ c : Fin q,
    ∃ A : Finset (Fin n), A ⊆ Y ∧ f A=c

noncomputable def log2 (x : ℝ) : ℝ := Real.log x/Real.log 2

end Prove2MeErdosHajnalSetMappingUpperBound


