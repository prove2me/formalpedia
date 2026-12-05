-- Prove2me | solution 1 for ScatPoly.Inequiv.display_37
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:18:46.097611+00:00
-- url     : https://prove2.me/submissions/b5e4e608-a10b-4478-9a73-474c9bd426ac

import Mathlib
import Definitions.hex_c0.hex_56.Def_ScatPoly_Inequiv_Model

open ScatPoly.Inequiv

private theorem chart {F : Type*} [Field F] (u v x y : F) (hx : x ≠ 0) :
    point ![u, v] = point ![x, y] ↔ u ≠ 0 ∧ v / u = y / x := by
  constructor
  · intro h
    have hm : ![x, y] ∈ point ![u, v] := by
      rw [h]
      exact ⟨1, (one_smul F _).symm⟩
    obtain ⟨s, hs⟩ := hm
    have h0 : x = s * u := congrFun hs 0
    have h1 : y = s * v := congrFun hs 1
    have hu : u ≠ 0 := fun hz => hx (by simp [h0, hz])
    refine ⟨hu, (div_eq_div_iff hu hx).2 ?_⟩
    rw [h0, h1]
    ring
  · rintro ⟨hu, he⟩
    have cross := (div_eq_div_iff hu hx).1 he
    apply Set.ext
    intro w
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨s * u / x, ?_⟩
      funext i
      fin_cases i
      · change s * u = s * u / x * x
        field_simp [hx]
      · change s * v = s * u / x * y
        field_simp [hx] <;> linear_combination s * cross
    · rintro ⟨s, rfl⟩
      refine ⟨s * x / u, ?_⟩
      funext i
      fin_cases i
      · change s * x = s * x / u * u
        field_simp [hu]
      · change s * y = s * x / u * v
        field_simp [hu] <;> linear_combination -s * cross

private theorem image_point {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F) (x y : F) :
    A.mulVec '' point ![x, y] = point ![A 0 0 * x + A 0 1 * y, A 1 0 * x + A 1 1 * y] := by
  have h (s : F) : A.mulVec (s • ![x, y]) =
      s • ![A 0 0 * x + A 0 1 * y, A 1 0 * x + A 1 1 * y] := by
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] <;> ring
  apply Set.ext
  intro w
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, h s⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, h s⟩

private theorem fixed_matrix {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F) (g f : F → F) :
    (fun P => A.mulVec '' P) '' linSet g = linSet f ↔
      (∀ x : F, x ≠ 0 → A 0 0 * x + A 0 1 * g x ≠ 0) ∧
      {y : F | ∃ x : F, x ≠ 0 ∧ y = f x / x} =
        {y : F | ∃ x : F, x ≠ 0 ∧ y = (A 1 0 * x + A 1 1 * g x) / (A 0 0 * x + A 0 1 * g x)} := by
  let U (x : F) := A 0 0 * x + A 0 1 * g x
  let V (x : F) := A 1 0 * x + A 1 1 * g x
  let P (x : F) := point ![U x, V x]
  have him (x : F) : A.mulVec '' point ![x, g x] = P x := image_point A x (g x)
  constructor
  · intro h
    have forward (x : F) (hx : x ≠ 0) : ∃ z : F, z ≠ 0 ∧ P x = point ![z, f z] := by
      change P x ∈ linSet f
      rw [← h]
      exact ⟨_, ⟨x, hx, rfl⟩, him x⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨z, hz, hp⟩ := forward x hx
      exact ((chart (U x) (V x) z (f z) hz).mp hp).1
    · apply Set.ext
      intro y
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hm : point ![z, f z] ∈ linSet f := ⟨z, hz, rfl⟩
        rw [← h] at hm
        obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := hm
        have hp := (him x).symm.trans he
        exact ⟨x, hx, ((chart (U x) (V x) z (f z) hz).mp hp).2.symm⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, hz, hp⟩ := forward x hx
        exact ⟨z, hz, ((chart (U x) (V x) z (f z) hz).mp hp).2⟩
  · rintro ⟨hn, hs⟩
    apply Set.ext
    intro W
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hm : V x / U x ∈ {y : F | ∃ z : F, z ≠ 0 ∧ y = f z / z} := by
        rw [hs]; exact ⟨x, hx, rfl⟩
      obtain ⟨z, hz, he⟩ := hm
      exact ⟨z, hz, (him x).trans ((chart (U x) (V x) z (f z) hz).mpr ⟨hn x hx, he⟩)⟩
    · rintro ⟨z, hz, rfl⟩
      have hm : f z / z ∈ {y : F | ∃ x : F, x ≠ 0 ∧ y = V x / U x} := by
        change f z / z ∈ {y : F | ∃ x : F, x ≠ 0 ∧ y = (A 1 0 * x + A 1 1 * g x) / (A 0 0 * x + A 0 1 * g x)}
        rw [← hs]; exact ⟨z, hz, rfl⟩
      obtain ⟨x, hx, he⟩ := hm
      exact ⟨_, ⟨x, hx, rfl⟩, (him x).trans ((chart (U x) (V x) z (f z) hz).mpr ⟨hn x hx, he.symm⟩)⟩

theorem solution (F : Type*) [Field F] [Fintype F] (p r n q : ℕ) [Fact p.Prime] [CharP F p]
    (hr : 0 < r) (hq : q = p ^ r) (hn : 1 ≤ n) (hcard : Fintype.card F = q ^ n)
    (α β : ℕ → F) (hα0 : α 0 = 0) (hβ0 : β 0 = 0)
    (hf : IsScatteredPoly q (ScatPoly.Construction.qpoly q n α)) (hg : IsScatteredPoly q (ScatPoly.Construction.qpoly q n β)) :
    PGLEquiv (linSet (ScatPoly.Construction.qpoly q n β)) (linSet (ScatPoly.Construction.qpoly q n α)) ↔
      ∃ a b c d : F, a * d - b * c ≠ 0 ∧
        (∀ x : F, x ≠ 0 → a * x + b * ScatPoly.Construction.qpoly q n β x ≠ 0) ∧
        {y : F | ∃ x : F, x ≠ 0 ∧ y = ScatPoly.Construction.qpoly q n α x / x} =
          {y : F | ∃ x : F, x ≠ 0 ∧
            y = (c * x + d * ScatPoly.Construction.qpoly q n β x) / (a * x + b * ScatPoly.Construction.qpoly q n β x)} := by
  constructor
  · rintro ⟨A, hdet, h⟩
    exact ⟨A 0 0, A 0 1, A 1 0, A 1 1, by simpa only [Matrix.det_fin_two] using hdet.ne_zero, (fixed_matrix A _ _).mp h⟩
  · rintro ⟨a, b, c, d, hd, hnz, hs⟩
    let A : Matrix (Fin 2) (Fin 2) F := !![a, b; c, d]
    exact ⟨A, isUnit_iff_ne_zero.mpr (by simpa [A, Matrix.det_fin_two] using hd), (fixed_matrix A _ _).mpr ⟨hnz, hs⟩⟩
