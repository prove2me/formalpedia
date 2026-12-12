-- Prove2me | Definitions.hex_4a.hex_88.Def_MOAIProbabilityMatroidProphetDensityBirth
-- name    : MOAIProbabilityMatroidProphetDensityBirth
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T17:08:48.310554+00:00
-- url     : https://prove2.me/theorems/4a88ecdb-c97b-508f-a140-fb019e7537cd
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.Density.Birth
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.Density.Birth` of the one-sample matroid prophet construction (geometric overload decay, trimming, guard accounting) giving the 1/50000 guarantee with 53n+27 fair bits. Definitions and proved lemmas from mvp593/math matroid-prophet (crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/Density/Birth.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic import fixes, ite/prod renames, measurable_pi_iff, Gluing instance, MixedReset/RecordSignPatterns/ChenChronStreams convert fixes). Target theorem removed from ChenFixedVector for separate stub upload.

import Definitions.hex_39.hex_55.Def_MOAIProbabilityMatroidProphetDensityGuarded
import Mathlib.Data.Nat.Find

namespace OAI

namespace MatroidProphet
open Set
variable {α : Type*} [Fintype α]
attribute [local instance] Classical.propDecidable

def pathHorizon (h : ℕ) : ℕ := 3 * (h + 1)

lemma activation_add_horizon (h : ℕ) : activation h + (pathHorizon h : ℤ) = 0 := by
  dsimp [activation, pathHorizon]
  omega

lemma exists_nominal_member (M : Matroid α) (hE : M.E = univ)
    (κ : ℕ) (D C : ℕ → Set α) (h : ℕ) (e : α) :
    ∃ j : ℕ, e ∈ nominalPath M hE κ D C h (activation h + j) := by
  refine ⟨pathHorizon h, ?_⟩
  rw [activation_add_horizon, nominalPath_nonnegative M hE κ D C h (by omega)]
  trivial

noncomputable def nominalBirth (M : Matroid α) (hE : M.E = univ)
    (κ : ℕ) (D C : ℕ → Set α) (h : ℕ) (e : α) : ℤ :=
  activation h + Nat.find (exists_nominal_member M hE κ D C h e)

lemma nominalBirth_mem (M : Matroid α) (hE : M.E = univ)
    (κ : ℕ) (D C : ℕ → Set α) (h : ℕ) (e : α) :
    e ∈ nominalPath M hE κ D C h (nominalBirth M hE κ D C h e) :=
  Nat.find_spec (exists_nominal_member M hE κ D C h e)

lemma nominalBirth_bounds (M : Matroid α) (hE : M.E = univ)
    (κ : ℕ) (D C : ℕ → Set α) (h : ℕ) (e : α) :
    activation h ≤ nominalBirth M hE κ D C h e ∧ nominalBirth M hE κ D C h e ≤ 0 := by
  have hmem : e ∈ nominalPath M hE κ D C h (activation h + (pathHorizon h : ℤ)) := by
    rw [activation_add_horizon, nominalPath_nonnegative M hE κ D C h (by omega)]
    trivial
  have hle := Nat.find_min' (exists_nominal_member M hE κ D C h e) hmem
  have hi : (Nat.find (exists_nominal_member M hE κ D C h e) : ℤ) ≤ pathHorizon h := by
    exact_mod_cast hle
  have hh := activation_add_horizon h
  dsimp only [nominalBirth]
  omega

lemma nominalBirth_not_activation_succ (M : Matroid α) (hE : M.E = univ)
    (κ : ℕ) (D C : ℕ → Set α) (h : ℕ) (e : α) :
    nominalBirth M hE κ D C h e ≠ activation h + 1 := by
  intro heq
  have hm := nominalBirth_mem M hE κ D C h e
  rw [heq, nominalPath_baseline_gap] at hm
  have hm0 : e ∈ nominalPath M hE κ D C h (activation h + (0 : ℕ)) := by simpa using hm
  have hj := Nat.find_min' (exists_nominal_member M hE κ D C h e) hm0
  have hj0 : Nat.find (exists_nominal_member M hE κ D C h e) = 0 := Nat.eq_zero_of_le_zero hj
  dsimp only [nominalBirth] at heq
  rw [hj0] at heq
  omega

lemma nominalBirth_range (M : Matroid α) (hE : M.E = univ)
    (κ : ℕ) (D C : ℕ → Set α) (h : ℕ) (e : α) :
    nominalBirth M hE κ D C h e = activation h ∨
      (activation h + 2 ≤ nominalBirth M hE κ D C h e ∧ nominalBirth M hE κ D C h e ≤ 0) := by
  have hb := nominalBirth_bounds M hE κ D C h e
  have hg := nominalBirth_not_activation_succ M hE κ D C h e
  omega

lemma not_mem_nominal_before_birth (M : Matroid α) (hE : M.E = univ)
    (κ : ℕ) (D C : ℕ → Set α) (h : ℕ) (e : α) (he : e ∉ M.closure ∅)
    {k : ℤ} (hk : k < nominalBirth M hE κ D C h e) :
    e ∉ nominalPath M hE κ D C h k := by
  by_cases hka : k < activation h
  · rwa [nominalPath_early M hE κ D C h hka]
  · intro hm
    have heq : activation h + ((k - activation h).toNat : ℤ) = k := by
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have hm' : e ∈ nominalPath M hE κ D C h
        (activation h + ((k - activation h).toNat : ℤ)) := by rwa [heq]
    have hf := Nat.find_min' (exists_nominal_member M hE κ D C h e) hm'
    have hfi : (Nat.find (exists_nominal_member M hE κ D C h e) : ℤ) ≤
        ((k - activation h).toNat : ℤ) := by exact_mod_cast hf
    dsimp only [nominalBirth] at hk
    omega

lemma mem_nominal_iff_birth_le (M : Matroid α) (hE : M.E = univ)
    (κ : ℕ) (D C : ℕ → Set α) (h : ℕ) (e : α) (he : e ∉ M.closure ∅) (k : ℤ) :
    e ∈ nominalPath M hE κ D C h k ↔ nominalBirth M hE κ D C h e ≤ k := by
  constructor
  · intro hm
    by_contra hn
    exact not_mem_nominal_before_birth M hE κ D C h e he (by omega) hm
  · intro hk
    exact nominalPath_mono M hE κ D C h hk (nominalBirth_mem M hE κ D C h e)

lemma nominalPath_generators (M : Matroid α) (hE : M.E = univ)
    (κ : ℕ) (hκ : 0 < κ) (D C : ℕ → Set α) (h : ℕ) :
    ∃ Jtotal : Set α, Jtotal ⊆ D h ∧ κ * Jtotal.ncard ≤ (D h).ncard ∧
      ∃ J : ℕ → Set α, Monotone J ∧ (∀ j ≤ pathHorizon h, J j ⊆ Jtotal) ∧
        (∀ j ≤ pathHorizon h,
          M.closure (guardedPath M hE κ D C h (activation h + j) ∪ J j) =
            nominalPath M hE κ D C h (activation h + j)) := by
  have hmono : Monotone (fun j : ℕ => guardedPath M hE κ D C h (activation h + j)) := by
    intro i j hij
    apply guardedPath_mono M hE κ D C h
    have hi : (i : ℤ) ≤ j := by exact_mod_cast hij
    omega
  obtain ⟨Jtotal, hJD, hcard, J, hJmono, hJJ, hgen⟩ :=
    densityPath_generators M hE κ hκ (D h)
      (fun j : ℕ => guardedPath M hE κ D C h (activation h + j)) hmono (pathHorizon h)
  refine ⟨Jtotal, hJD, hcard, J, hJmono, hJJ, ?_⟩
  intro j hj
  rw [nominalPath, densityEnabled, if_pos (by omega)]
  exact hgen j hj

end MatroidProphet

end OAI


