-- Prove2me | solution 1 for P06_LargeFreshSlotOptimum
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T18:29:38.612744+00:00
-- url     : https://prove2.me/submissions/60ea16fe-7de6-4d4c-af4e-e55054dd5ae0

import Definitions.hex_04.hex_9f.Def_P06_LargeFreshOptimumModel
import Theorems.hex_94.hex_6e.Thm_P06_UniformIndexedMaximum

theorem largeFreshSchedule_iff (D M F : ℕ) (hCapacity : 2 * M ≤ D) :
    LargeFreshSchedule D M F ↔
      3 ≤ F ∧ 2 * D - 3 * M ≤ 4 * F ∧ F % 3 = (2 * D) % 3 := by
  constructor
  · rintro ⟨hF, P, S, L, hP, hD, hSlots⟩
    refine ⟨hF, ?_, ?_⟩ <;> omega
  · rintro ⟨hF, hLower, hResidue⟩
    let S := D - 2 * M
    let H := M + 2 * S
    let L := (4 * F - H) / 3
    have hS : D = 2 * M + S := by dsimp [S]; omega
    have hH : H = M + 2 * S := rfl
    have hHle : H ≤ 4 * F := by dsimp [H, S]; omega
    have hRem : (4 * F - H) % 3 = 0 := by dsimp [H, S]; omega
    have hDiv := Nat.mod_add_div (4 * F - H) 3
    refine ⟨hF, M, S, L, le_rfl, hS, ?_⟩
    dsimp [L] at *
    omega

theorem largeFreshMinimum_spec (D M : ℕ) (hCapacity : 2 * M ≤ D) :
    LargeFreshSchedule D M (LargeFreshMinimum D M) ∧
      ∀ F, LargeFreshSchedule D M F → LargeFreshMinimum D M ≤ F := by
  let B := LargeFreshBase D M
  let R := (2 * D + 3 - B % 3) % 3
  have hB3 : 3 ≤ B := by dsimp [B, LargeFreshBase]; omega
  have hBbound : 2 * D - 3 * M ≤ 4 * B := by
    dsimp [B, LargeFreshBase]
    omega
  have hR : R < 3 := by dsimp [R]; omega
  have hResidue : (B + R) % 3 = (2 * D) % 3 := by dsimp [R]; omega
  constructor
  · apply (largeFreshSchedule_iff D M _ hCapacity).2
    change 3 ≤ B + R ∧ 2 * D - 3 * M ≤ 4 * (B + R) ∧
      (B + R) % 3 = (2 * D) % 3
    exact ⟨by omega, by omega, hResidue⟩
  · intro F hSchedule
    obtain ⟨hF3, hFbound, hFresidue⟩ := (largeFreshSchedule_iff D M F hCapacity).1 hSchedule
    have hBF : B ≤ F := by dsimp [B, LargeFreshBase]; omega
    change B + R ≤ F
    dsimp [R] at *
    omega

theorem solution (profile : List ℕ) (a : Fin profile.length)
    (hMax : ∀ i, profile.get i ≤ profile.get a) :
    let D := profile.sum
    let M := min (D / 2) (D - profile.get a)
    (∃ pair : Fin M → IndexedOldStub profile × IndexedOldStub profile,
      Function.Injective pair ∧ IndexedOldStubMatching pair) ∧
    (∀ F, LargeFreshSchedule D M F ↔
      3 ≤ F ∧ 2 * D - 3 * M ≤ 4 * F ∧ F % 3 = (2 * D) % 3) ∧
    LargeFreshSchedule D M (LargeFreshMinimum D M) ∧
    (∀ F, LargeFreshSchedule D M F → LargeFreshMinimum D M ≤ F) := by
  dsimp only
  let D := profile.sum
  let M := min (D / 2) (D - profile.get a)
  have hcap : 2 * M ≤ D := by
    dsimp [M]
    have hdiv := Nat.div_mul_le_self D 2
    omega
  obtain ⟨pair, hinj, hmatch, _⟩ := P06_UniformIndexedMaximum profile a hMax
  refine ⟨⟨pair, hinj, hmatch⟩, ?_, ?_⟩
  · intro F
    exact largeFreshSchedule_iff D M F hcap
  · exact largeFreshMinimum_spec D M hcap

#print axioms solution
