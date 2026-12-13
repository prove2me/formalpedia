-- Prove2me | Definitions.hex_5c.hex_e0.Def_USubmissionPreparedGrid
-- name    : USubmissionPreparedGrid
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:18:54.337858+00:00
-- url     : https://prove2.me/theorems/5ce02e6f-cb81-5dee-9a62-7acf2b509c58
-- title:
--   U module Submission.PreparedGrid
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_11.hex_1d.Def_USubmissionSurvival
import Definitions.hex_0e.hex_d2.Def_USubmissionDifferentialGrid

namespace GridRefinement
open UnitDistanceGrid

universe u
variable {k F : Type u} [Field k] [CharZero k] [Field F] [CharZero F] [Algebra k F]

abbrev Coeff (C : Subfield F) {q : ℕ} (g : Fin q → F) :=
  algebraicClosure (Generated C g) F

omit [CharZero F] in
lemma generator_field_le (C : Subfield F) {q : ℕ} (g : Fin q → F) :
    (Generated C g).toSubfield ≤ (Coeff C g).toSubfield := by
  intro x hx
  rw [show x ∈ (Coeff C g).toSubfield ↔ x ∈ Coeff C g from Iff.rfl,
    mem_algebraicClosure_iff]
  exact isAlgebraic_algebraMap (⟨x, hx⟩ : Generated C g)

omit [CharZero F] in
lemma holds_mono {n m : ℕ} {G : VelocityGrid F n m} {C C' : Subfield F}
    (h : HoldsAnchorData G C) (hle : C ≤ C') : HoldsAnchorData G C' := fun j =>
  ⟨hle (h j).1, hle (h j).2.1, hle (h j).2.2⟩

/-- Produce a normalized grid, actual seven generators over the anchor-position
field, and a surviving point. No lower bound on a sum of numerical ranks is an
input. `x` indexes either a curve parameter or both plane coordinates. -/
theorem prepare_eight_four {δ : Type*} [Fintype δ]
    (G : LabelGrid k F 8 4) (C : Subfield F) (I : F) (hI : I^2 = -1)
    (hr : ∀ j, G.a j ∈ C ∧ G.b j ∈ C) (hIC : I ∈ C)
    (hv : dot (euclidean I (G.a 1) (G.b 1) - euclidean I (G.a 0) (G.b 0))
      (euclidean I (G.a 1) (G.b 1) - euclidean I (G.a 0) (G.b 0)) ≠ 0)
    (x : Fin 8 × δ → F) (hx : AlgebraicIndependent C x) :
    ∃ V : VelocityGrid F 8 4, ∃ g : Fin 7 → F, ∃ i : Fin 8,
      V.p = (fun i => euclidean I (G.z i) (G.w i)) ∧
      V.r = (fun j => euclidean I (G.a j) (G.b j)) ∧
      V.R = (fun i j => (G.l i j)⁻¹-G.l i j) ∧
      HoldsAnchorData V (Coeff C g).toSubfield ∧
      AlgebraicIndependent (Coeff C g) (fun j => x (i,j)) := by
  obtain ⟨D,A,t,hD,hlog⟩ := G.exists_derivation_log
  let V₀ := G.velocityGrid I hI D A t hD hlog
  obtain ⟨V,hp,hr',hR,hT,h0,h1⟩ := V₀.normalized 0 1 hv
  have htwo : (2 : F) ∈ C := by
    rw [show (2 : F) = 1 + 1 by norm_num]
    exact C.add_mem C.one_mem C.one_mem
  have hpC (j) : (V.r j).1 ∈ C ∧ (V.r j).2 ∈ C := by
    rw [hr']
    change (euclidean I (G.a j) (G.b j)).1 ∈ C ∧ (euclidean I (G.a j) (G.b j)).2 ∈ C
    refine ⟨C.div_mem (C.add_mem (hr j).1 (hr j).2) htwo,
      C.div_mem (C.sub_mem (hr j).1 (hr j).2) (C.mul_mem htwo hIC)⟩
  have h1' : V.U 1 = 0 ∨ V.U 1 = V.r 1 - V.r 0 := by rwa [hr']
  obtain ⟨g,hg⟩ := general_anchor_generators V hpC hT h0 h1'
  obtain ⟨i,hi⟩ := OAI.UnitDistanceSurvival.survives_algebraic_closure x hx g (by decide)
  exact ⟨V,g,i,hp,hr',hR,holds_mono hg (generator_field_le C g),hi⟩

/-- Convert an affine line in split coordinates to a single Euclidean
separation and scalar parameters, without assuming its velocity is constant. -/
lemma anchor_line_form {m : ℕ} (a b : Fin m → F) (j₀ j₁ : Fin m)
    (I e c : F) (h : ∀ j, b j = e*a j+c) (ha : a j₁ ≠ a j₀) :
    ∃ s : Fin m → F, s j₀ = 0 ∧ s j₁ = 1 ∧ ∀ j,
      euclidean I (a j) (b j) = euclidean I (a j₀) (b j₀) +
        s j • (euclidean I (a j₁) (b j₁) - euclidean I (a j₀) (b j₀)) := by
  let s : Fin m → F := fun j => (a j-a j₀)/(a j₁-a j₀)
  have hd := sub_ne_zero.mpr ha
  refine ⟨s, by simp [s], by simp [s, hd], ?_⟩
  intro j
  apply Prod.ext
  · simp [euclidean, s, h]
    field_simp [hd]
    ring
  · by_cases hI : I = 0
    · subst I
      simp [euclidean, s, h]
    · simp [euclidean, s, h]
      field_simp [hd, hI]
      ring

/-- Prepare either line branch. The supplied generator theorem is the finite
normal-form computation (five for four anchors, three for three). -/
theorem prepare_line {n m q : ℕ} [NeZero n] [NeZero m] {δ : Type*} [Fintype δ]
    (G : LabelGrid k F n m) (C : Subfield F) (I : F) (hI : I^2 = -1)
    (hr : ∀ j, G.a j ∈ C ∧ G.b j ∈ C) (hIC : I ∈ C)
    (e c : F) (he : e ≠ 0) (hb : ∀ j, G.b j = e*G.a j+c)
    (j₀ j₁ : Fin m) (ha : G.a j₁ ≠ G.a j₀)
    (x : Fin n × δ → F) (hx : AlgebraicIndependent C x) (hq : q < n)
    (budget : ∀ (V : VelocityGrid F n m) (v : F × F), v.1 ∈ C ∧ v.2 ∈ C →
      ∀ s : Fin m → F, (∀ j, V.U j = s j • v) → V.T j₀ = 0 →
        s j₀ = 0 → (s j₁ = 0 ∨ s j₁ = 1) →
        ∃ g : Fin q → F, HoldsAnchorData V (Generated C g).toSubfield) :
    ∃ V : VelocityGrid F n m, ∃ g : Fin q → F, ∃ i : Fin n,
      V.p = (fun i => euclidean I (G.z i) (G.w i)) ∧
      V.r = (fun j => euclidean I (G.a j) (G.b j)) ∧
      V.R = (fun i j => (G.l i j)⁻¹-G.l i j) ∧
      HoldsAnchorData V (Coeff C g).toSubfield ∧
      AlgebraicIndependent (Coeff C g) (fun j => x (i,j)) := by
  obtain ⟨D,A,t,hD,hlog⟩ := G.exists_derivation_log
  let V₀ := G.velocityGrid I hI D A t hD hlog
  let v := V₀.r j₁ - V₀.r j₀
  have hv : dot v v ≠ 0 := by
    change dot (euclidean I (G.a j₁) (G.b j₁)-euclidean I (G.a j₀) (G.b j₀))
      (euclidean I (G.a j₁) (G.b j₁)-euclidean I (G.a j₀) (G.b j₀)) ≠ 0
    rw [euclidean_sep_norm I hI, hb j₀, hb j₁]
    have aux : e*G.a j₁+c-(e*G.a j₀+c) = e*(G.a j₁-G.a j₀) := by ring
    rw [aux]
    exact mul_ne_zero (sub_ne_zero.mpr ha) (mul_ne_zero he (sub_ne_zero.mpr ha))
  obtain ⟨s,h0,h1,hs⟩ := anchor_line_form G.a G.b j₀ j₁ I e c hb ha
  obtain ⟨V,μ,hp,hr',hR,hT,hU,hμ0,hμ1⟩ :=
    normalized_on_line D V₀ j₀ j₁ s h0 h1 hs (fun _ => rfl) hv
  have htwo : (2 : F) ∈ C := by
    rw [show (2 : F) = 1 + 1 by norm_num]
    exact C.add_mem C.one_mem C.one_mem
  have hpC (j) : (V₀.r j).1 ∈ C ∧ (V₀.r j).2 ∈ C :=
    ⟨C.div_mem (C.add_mem (hr j).1 (hr j).2) htwo,
      C.div_mem (C.sub_mem (hr j).1 (hr j).2) (C.mul_mem htwo hIC)⟩
  have hvC : v.1 ∈ C ∧ v.2 ∈ C :=
    ⟨C.sub_mem (hpC j₁).1 (hpC j₀).1, C.sub_mem (hpC j₁).2 (hpC j₀).2⟩
  obtain ⟨g,hg⟩ := budget V v hvC μ hU hT hμ0 hμ1
  obtain ⟨i,hi⟩ := OAI.UnitDistanceSurvival.survives_algebraic_closure x hx g
    (by simpa only [Fintype.card_fin] using hq)
  exact ⟨V,g,i,hp,hr',hR,holds_mono hg (generator_field_le C g),hi⟩

/-- Split-coordinate representatives of the normalized anchor data in the
coefficient field. The change-of-coordinates constant adds no generator. -/
theorem split_anchor_data {n m : ℕ} (V : VelocityGrid F n m)
    (K : Subfield F) (I : F) (hI : I^2 = -1) (hIK : I ∈ K)
    (h : HoldsAnchorData V K) :
    ∃ da db t : Fin m → K, (∀ j, V.U j = euclidean I (da j : F) (db j : F)) ∧
      (∀ j, V.T j = (t j : F)) := by
  have hI0 : I ≠ 0 := by intro hz; simp [hz] at hI
  let da : Fin m → K := fun j => ⟨(split I (V.U j)).1,
    K.add_mem (h j).1 (K.mul_mem hIK (h j).2.1)⟩
  let db : Fin m → K := fun j => ⟨(split I (V.U j)).2,
    K.sub_mem (h j).1 (K.mul_mem hIK (h j).2.1)⟩
  exact ⟨da, db, (fun j => ⟨V.T j, (h j).2.2⟩),
    (fun j => (euclidean_split I hI0 (V.U j)).symm), fun _ => rfl⟩

/-- The equation and nonvanishing data for the retained row, with all
anchor quantities explicitly in `K`. -/
structure RowAnchors {n m : ℕ} [NeZero n] [NeZero m]
    (G : LabelGrid k F n m) (i : Fin n) (K : Subfield F) (I : F) where
  a : Fin m → K
  b : Fin m → K
  da : Fin m → K
  db : Fin m → K
  t : Fin m → K
  H : F × F
  A : F
  ha : ∀ j, (a j : F) = G.a j
  hb : ∀ j, (b j : F) = G.b j
  eqn : ∀ j, SysEq (euclidean I (G.z i) (G.w i)) (euclidean I (a j) (b j)) H
    (euclidean I (da j) (db j)) ((G.l i j)⁻¹-G.l i j) A (t j)
  nz : ∀ j, A-(t j : F) ≠ 0

omit [CharZero k] in
theorem exists_row_anchors {n m : ℕ} [NeZero n] [NeZero m]
    (G : LabelGrid k F n m) (V : VelocityGrid F n m) (i : Fin n) (K : Subfield F)
    (I : F) (hI : I^2 = -1) (hIK : I ∈ K)
    (hrK : ∀ j, G.a j ∈ K ∧ G.b j ∈ K)
    (hp : V.p = (fun i => euclidean I (G.z i) (G.w i)))
    (hr : V.r = (fun j => euclidean I (G.a j) (G.b j)))
    (hR : V.R = (fun i j => (G.l i j)⁻¹-G.l i j))
    (hg : HoldsAnchorData V K) : Nonempty (RowAnchors G i K I) := by
  obtain ⟨da,db,t,hU,hT⟩ := split_anchor_data V K I hI hIK hg
  refine ⟨⟨(fun j => ⟨G.a j, (hrK j).1⟩), (fun j => ⟨G.b j, (hrK j).2⟩),
    da, db, t, V.H i, V.A i, (fun _ => rfl), (fun _ => rfl), ?_, ?_⟩⟩
  · intro j
    simpa only [hp,hr,hR,hU,hT] using V.eqn i j
  · intro j
    simpa only [hT] using V.nz i j

end GridRefinement


