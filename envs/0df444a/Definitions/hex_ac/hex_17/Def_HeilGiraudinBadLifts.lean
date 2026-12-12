-- Prove2me | Definitions.hex_ac.hex_17.Def_HeilGiraudinBadLifts
-- name    : HeilGiraudinBadLifts
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:04:51.375175+00:00
-- url     : https://prove2.me/theorems/ac1767c6-cf40-59bc-be5a-03dfbb3c5ec4
-- title:
--   Heilbronn Giraudin module GiraudinBadLifts
-- statement:
--   Module `GiraudinBadLifts` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinBadLifts.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

/- Copyright OpenAI. Licensed under the Apache License, Version 2.0. -/
import Definitions.hex_95.hex_35.Def_HeilGiraudinMomentApplication
import Definitions.hex_da.hex_68.Def_HeilGiraudinOrbitSampling

/-! Connect the sampling law to the actual short determinant event.
Lifting inequalities adapted from the local OpenAI reference's `DeterminantResidue`,
`BadTripleAverage`, and `LiftedBadEvent`. -/
namespace Heilbronn.Giraudin

noncomputable section

open OrbitSampling

namespace Sampling

open LiftingProbability

lemma small_eq_of_modEq {h τ a b : ℤ} (hwidth : 2 * τ < h)
    (ha : |a| ≤ τ) (hb : |b| ≤ τ) (hab : a ≡ b [ZMOD h]) : a = b := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hdist : |b - a| < h := by
    rw [abs_lt]
    omega
  have hz := Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp hab) hdist
  omega

lemma small_eq_of_zmod_eq {h : ℕ} {τ a b : ℤ} (hwidth : 2 * τ < h)
    (ha : |a| ≤ τ) (hb : |b| ≤ τ) (hab : (a : ZMod h) = b) : a = b :=
  small_eq_of_modEq hwidth ha hb ((ZMod.intCast_eq_intCast_iff a b h).mp hab)

lemma small_residue_subsingleton {h : ℕ} {τ : ℤ} (hwidth : 2 * τ < h)
    (c : ZMod h) : Set.Subsingleton {a : ℤ | |a| ≤ τ ∧ (a : ZMod h) = c} := by
  intro a ha b hb
  exact small_eq_of_zmod_eq hwidth ha.1 hb.1 (ha.2.trans hb.2.symm)

lemma small_filter_eq_fiber {α : Type*} [DecidableEq α] (s : Finset α)
    (d : α → ℤ) {h : ℕ} {τ : ℤ} (hwidth : 2 * τ < h)
    (c : ZMod h) (hres : ∀ x ∈ s, (d x : ZMod h) = c)
    {a : α} (ha : a ∈ s) (hasmall : |d a| ≤ τ) :
    s.filter (fun x => |d x| ≤ τ) = s.filter (fun x => d x = d a) := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hsmall⟩
    exact ⟨hx, small_eq_of_zmod_eq hwidth hsmall hasmall
      ((hres x hx).trans (hres a ha).symm)⟩
  · rintro ⟨hx, heq⟩
    exact ⟨hx, heq ▸ hasmall⟩

lemma sum_small_le_of_fiber_bound {α : Type*} [DecidableEq α]
    (s : Finset α) (d : α → ℤ) (w : α → ℝ) {h : ℕ} {τ : ℤ}
    (hwidth : 2 * τ < h) (c : ZMod h)
    (hres : ∀ x ∈ s, (d x : ZMod h) = c) {B : ℝ} (hB : 0 ≤ B)
    (hfiber : ∀ t : ℤ, |t| ≤ τ → ∑ x ∈ s.filter (fun x => d x = t), w x ≤ B) :
    ∑ x ∈ s.filter (fun x => |d x| ≤ τ), w x ≤ B := by
  by_cases hempty : (s.filter (fun x => |d x| ≤ τ)).Nonempty
  · obtain ⟨a, ha⟩ := hempty
    have hamem := (Finset.mem_filter.mp ha).1
    have hasmall := (Finset.mem_filter.mp ha).2
    rw [small_filter_eq_fiber s d hwidth c hres hamem hasmall]
    exact hfiber (d a) hasmall
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty]
    simpa using hB
theorem lifting_weighted_count_bound
    {h N D E orbit c₀ C L mass : ℝ}
    (hh : 0 < h) (hN : 0 < N) (hD : 0 < D) (hE : 0 < E)
    (ho : 0 < orbit) (hc₀ : 0 < c₀)
    (hmass : 0 ≤ mass)
    (horbit : c₀ * h ^ 8 / (D ^ 3 * E ^ 2) ≤ orbit)
    (hcount : mass ≤ C * L ^ 2 * N ^ 6 / (D ^ 2 * E ^ 2)) :
    h ^ 9 / (N ^ 9 * orbit) * mass ≤
      (C / c₀) * L ^ 2 * h * D / N ^ 3 := by
  have hinv : 1 / orbit ≤ (D ^ 3 * E ^ 2) / (c₀ * h ^ 8) := by
    apply (div_le_div_iff₀ ho (by positivity)).2
    have hl := (div_le_iff₀ (by positivity : 0 < D ^ 3 * E ^ 2)).1 horbit
    simpa only [one_mul, mul_one, mul_comm] using hl
  calc
    h ^ 9 / (N ^ 9 * orbit) * mass = (h ^ 9 / N ^ 9) * (1 / orbit) * mass := by
      ring
    _ ≤ (h ^ 9 / N ^ 9) * ((D ^ 3 * E ^ 2) / (c₀ * h ^ 8)) * mass :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv (by positivity)) hmass
    _ ≤ (h ^ 9 / N ^ 9) * ((D ^ 3 * E ^ 2) / (c₀ * h ^ 8)) *
        (C * L ^ 2 * N ^ 6 / (D ^ 2 * E ^ 2)) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = (C / c₀) * L ^ 2 * h * D / N ^ 3 := by
      field_simp

lemma auxiliaryWeight_nonneg {Ω B : Type*} [Fintype Ω]
    (q s : ℕ) (w : Ω → ℝ) (V : Ω → Finset B)
    (hw : ∀ ω, 0 ≤ w ω) (b : Fin 3 → B) :
    0 ≤ auxiliaryWeight q s w V b := by
  unfold auxiliaryWeight
  exact mul_nonneg (by positivity) (inclusionMass_nonneg w V hw b)

theorem lifted_small_event_le
    {X A Ω B : Type*} [DecidableEq X] [DecidableEq A] [Fintype Ω]
    (f : X → A) (g : X → (Fin 3 → B)) (d : X → ℤ)
    (O : Finset A) (hO : O.Nonempty) (w : Ω → ℝ) (V : Ω → Finset B)
    (s h q L : ℕ) (hs : 0 < s) (hh : 0 < h) (hq : 0 < q) (hL : 0 < L)
    (hw : ∀ ω, 0 ≤ w ω) (S : Finset X)
    {τ : ℤ} (hwidth : 2 * τ < h) (c : ZMod h)
    (hres : ∀ x ∈ S, f x ∈ O → (d x : ZMod h) = c)
    {D E c₀ C R : ℝ} (hD : 0 < D) (hE : 0 < E) (hc₀ : 0 < c₀) (hC : 0 ≤ C)
    (horbit : c₀ * (h : ℝ) ^ 8 / (D ^ 3 * E ^ 2) ≤ (O.card : ℝ))
    (hcount : ∀ t : ℤ, |t| ≤ τ →
      (∑ x ∈ (S.filter (fun x => f x ∈ O)).filter (fun x => d x = t),
        auxiliaryWeight q s w V (g x)) ≤
          C * R ^ 2 * ((L * (h * q) : ℕ) : ℝ) ^ 6 / (D ^ 2 * E ^ 2)) :
    (∑ x ∈ S.filter (fun x => |d x| ≤ τ), liftedMass f g O w V s (L ^ 9) x) ≤
      (C / c₀) * R ^ 2 * (h : ℝ) * D / ((L * (h * q) : ℕ) : ℝ) ^ 3 := by
  classical
  rw [exact_lifting_identity f g O hO w V s h q L hs hh hq hL]
  rw [Finset.filter_comm]
  apply lifting_weighted_count_bound
  · exact_mod_cast hh
  · exact_mod_cast (Nat.mul_pos hL (Nat.mul_pos hh hq))
  · exact hD
  · exact hE
  · exact_mod_cast Finset.card_pos.mpr hO
  · exact hc₀
  · exact Finset.sum_nonneg fun x hx => auxiliaryWeight_nonneg q s w V hw (g x)
  · exact horbit
  · apply sum_small_le_of_fiber_bound
      (S.filter (fun x => f x ∈ O)) d (fun x => auxiliaryWeight q s w V (g x))
      hwidth c
    · intro x hx
      exact hres x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    · positivity
    · exact hcount


end Sampling

/-- Main modulus of the composite encoding. -/
abbrev giraudinMainModulus (r B₂ : ℕ) : ℕ := r * (r * B₂)^1259

/-- Matrix of column residues, in the column-first convention of the action on tuples. -/
def giraudinSampleResidues {r M : ℕ} [Fact r.Prime] (B₂ : ℕ)
    (x : Fin 3 → GaloisField r 3) (u : Fin 3 → Fin 1260 → Fin M) :
    Fin 3 → Fin 3 → ZMod (giraudinMainModulus r B₂) :=
  fun j i => ((giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) i j : ℤ)

lemma det_residue_of_lift {h q L : ℕ} [NeZero h]
    {shift : Fin 3 → ℤ} {C : Fin 3 → Fin 3 → ZMod h}
    {a : Fin 3 → IntegerSampling.Box (L * (h * q)) 3 shift}
    (ha : (fun i => IntegerSampling.residue h (a i)) ∈ orbitFinset (MainGroup h) C) :
    ((integralMatrix a).det : ZMod h) = (Matrix.transpose C).det := by
  obtain ⟨G, hG⟩ := integralMatrix_reduction_of_mem_orbit h q L shift C a ha
  calc
    ((integralMatrix a).det : ZMod h) =
        ((integralMatrix a).map (Int.cast : ℤ → ZMod h)).det :=
      (Int.castRingHom (ZMod h)).map_det _
    _ = (Matrix.transpose C).det := by rw [hG, Matrix.det_mul, G.prop, one_mul]

lemma det_giraudinSampleResidues {r M : ℕ} [Fact r.Prime] (B₂ : ℕ)
    (x : Fin 3 → GaloisField r 3) (u : Fin 3 → Fin 1260 → Fin M) :
    (Matrix.transpose (giraudinSampleResidues B₂ x u)).det =
      ((giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u).det :
        ZMod (giraudinMainModulus r B₂)) := by
  exact ((Int.castRingHom (ZMod (giraudinMainModulus r B₂))).map_det _).symm

lemma giraudin_short_det_of_lift {r M B₂ q L : ℕ} [Fact r.Prime]
    [NeZero (giraudinMainModulus r B₂)] {shift : Fin 3 → ℤ}
    {x : Fin 3 → GaloisField r 3} {u : Fin 3 → Fin 1260 → Fin M}
    {a : Fin 3 → IntegerSampling.Box (L * (giraudinMainModulus r B₂ * q)) 3 shift}
    (ha : (fun i => IntegerSampling.residue (giraudinMainModulus r B₂) (a i)) ∈
        orbitFinset (MainGroup (giraudinMainModulus r B₂)) (giraudinSampleResidues B₂ x u))
    (ht : 2 * |(integralMatrix a).det| ≤ ((r : ℤ) * B₂)^1259) :
    giraudinShortDetEvent B₂ x u := by
  refine ⟨_, ht, ?_⟩
  have hm := (ZMod.intCast_eq_intCast_iff _ _ (giraudinMainModulus r B₂)).1
    ((det_residue_of_lift ha).trans (det_giraudinSampleResidues B₂ x u))
  simpa only [giraudinMainModulus, Nat.cast_mul, Nat.cast_pow] using hm

/-- In the exact lifting law, the summation support for bad triples is empty outside `J`.
`S` can be the set of triples with distinct projections, but the conclusion holds for any subset. -/
theorem giraudin_bad_lifts_off_short_det {r M B₂ q L : ℕ} [Fact r.Prime]
    [NeZero (giraudinMainModulus r B₂)] {shift : Fin 3 → ℤ}
    {x : Fin 3 → GaloisField r 3} {u : Fin 3 → Fin 1260 → Fin M}
    (S : Finset (Fin 3 → IntegerSampling.Box (L * (giraudinMainModulus r B₂ * q)) 3 shift))
    (hJ : ¬ giraudinShortDetEvent B₂ x u) :
    (S.filter (fun a => 2 * |(integralMatrix a).det| ≤ ((r : ℤ) * B₂)^1259)).filter
      (fun a => (fun i => IntegerSampling.residue (giraudinMainModulus r B₂) (a i)) ∈
        orbitFinset (MainGroup (giraudinMainModulus r B₂)) (giraudinSampleResidues B₂ x u)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨hs, horb⟩ := Finset.mem_filter.mp ha
  exact hJ (giraudin_short_det_of_lift horb (Finset.mem_filter.mp hs).2)

end
end Heilbronn.Giraudin

#print axioms Heilbronn.Giraudin.Sampling.lifted_small_event_le
#print axioms Heilbronn.Giraudin.giraudin_bad_lifts_off_short_det


