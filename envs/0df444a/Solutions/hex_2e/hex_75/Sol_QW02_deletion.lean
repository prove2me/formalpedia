-- Prove2me | solution 1 for QW02.deletion
-- status  : ACCEPTED   (prove)
-- author  : @mprotti
-- created : 2026-12-19T16:25:51.250036+00:00
-- url     : https://prove2.me/submissions/cbdb7cc1-0280-4e23-8536-d20a05ae619e

import Definitions.hex_ab.hex_0d.Def_QW02_coverable

namespace QW02.Build
open QW02.PathObstruction
namespace PathObstruction

variable {L : ℕ} {R : Type*} [CommRing R]

/-- Add the coordinate vector at i. Only shifts with i ≤ L occur below. -/
def shift (u : Config L R) (i : ℕ) : Config L R :=
  fun j => u j + if j.val = i then 1 else 0

section Prime

variable {p : ℕ} [Fact p.Prime]
theorem phase_add (x y : ZMod p) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add, ← add_div, ← mul_add, ← Nat.cast_add]
  rcases lt_or_ge (x.val + y.val) p with h | h
  · rw [ZMod.val_add_of_lt h]
  · have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    rw [ZMod.val_add_val_of_le h, Nat.cast_add, mul_add, add_div,
      mul_div_cancel_right₀ _ hp, Complex.exp_periodic]

theorem phase_one_ne : phase (1 : ZMod p) ≠ 1 := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hπ : (0 : ℝ) < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  let t : ℝ := 2 * Real.pi / p
  have ht : 0 < t := div_pos hπ (zero_lt_one.trans hp)
  have hlt : t < 2 * Real.pi := div_lt_self hπ hp
  have e : phase (1 : ZMod p) = Complex.exp ((t : ℂ) * Complex.I) := by
    unfold phase t
    rw [ZMod.val_one, Nat.cast_one, mul_one]
    push_cast
    rw [div_mul_eq_mul_div]
  intro h
  rw [e] at h
  have hc := congrArg Complex.re h
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hc
  exact ht.ne' ((Real.cos_eq_one_iff_of_lt_of_lt ((neg_neg_of_pos hπ).trans ht) hlt).mp hc)

end Prime

end PathObstruction
namespace PathDeletion

abbrev Vertex (L : ℕ) := Fin (L + 1)
abbrev History (L : ℕ) := Option (Vertex L)
abbrev Aux (L : ℕ) := Option (Vertex L)

variable {L : ℕ} {R : Type*} [Ring R]

theorem family_size (L : ℕ) : Fintype.card (History L) = L + 2 := by
  simp [History, Vertex]

/-- The clock on the last shift is supported at the preceding vertex. -/
def theta (i : Vertex L) : Aux L → R
  | none => 0
  | some j => if i.val = L ∧ j.val + 1 = i.val then 1 else 0

/-- The central flag is the tail 2,...,L at 0, the two neighbours in
the interior, and the spectator d at L. -/
def flag (i : Vertex L) : Aux L → R
  | none => if i.val = L then 1 else 0
  | some j =>
    if i.val = 0 then (if 2 ≤ j.val then 1 else 0)
    else if i.val = L then 0
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- Auxiliary clock of the corrected shift. -/
def row (m : Vertex L → R) (i : Vertex L) (j : Aux L) : R :=
  theta i j + m i * flag i j

/-- Clock of the first word evaluated on the translation of the second.
The anchor is the bare shift at q. Every word translates q once. -/
def entry (m s : Vertex L → R) : History L → History L → R
  | none, _ => 0
  | some i, none => s i
  | some i, some j => row m i (some j) + s i

/-- Symmetry is equivalent to zero alternating pairing on all retained words. -/
def Compatible (S : Set (History L)) (m s : Vertex L → R) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, entry m s a b = entry m s b a

def Feasible (R : Type*) [Ring R] (S : Set (History L)) : Prop :=
  ∃ m s : Vertex L → R, Compatible S m s

/-- Effective coefficient on each adjacent edge, including its boundary data. -/
def weight (m : Vertex L → R) (i : Vertex L) : R :=
  if i.val = 0 then 0 else if i.val = L then 1 else m i

theorem local_zero (m : Vertex L → R) (i : Vertex L) :
    row m i (some i) = 0 := by
  simp only [row, theta, flag]
  split_ifs <;> first | omega | simp

private theorem adjacent (m s : Vertex L → R) (i j : Vertex L)
    (h : i.val + 1 = j.val) :
    entry m s (some i) (some j) = weight m i + s i ∧
    entry m s (some j) (some i) = weight m j + s j := by
  simp (disch := omega) only [entry, row, theta, flag, weight, if_pos, if_neg]
  split_ifs <;> first | omega | simp

private theorem distant (m s : Vertex L → R) (i j : Vertex L)
    (h : i.val + 1 < j.val) :
    entry m s (some i) (some j) = (if i.val = 0 then m i else 0) + s i ∧
    entry m s (some j) (some i) = s j := by
  simp (disch := omega) only [entry, row, theta, flag, if_pos, if_neg]
  split_ifs <;> first | omega | simp

/-- Multipliers of the central flags for a chosen missing history. -/
def multiplier (lost : History L) (i : Vertex L) : R :=
  match lost with
  | none => if i.val = 0 then -1 else if i.val = L then 0 else 1
  | some k => if k.val < i.val ∧ i.val < L then 1 else 0

/-- The only nonzero clock correction occurs at vertex 0 if A is missing. -/
def logical (lost : History L) (i : Vertex L) : R :=
  match lost with
  | none => if i.val = 0 then 1 else 0
  | some _ => 0

/-- Level of the effective edge coefficient, including the logical clock. -/
private def level (lost : History L) (i : Vertex L) : R :=
  match lost with
  | none => 1
  | some k => if k.val < i.val then 1 else 0

private theorem level_eq (lost : History L) (i : Vertex L) (hi : some i ≠ lost) :
    weight (multiplier lost) i + logical lost i = (level lost i : R) := by
  cases lost with
  | none =>
    simp only [weight, multiplier, logical, level]
    split_ifs <;> simp
  | some k =>
    have ne : i.val ≠ k.val := fun e => hi (congrArg some (Fin.ext e))
    simp only [weight, multiplier, logical, level]
    split_ifs <;> first | omega | simp

private theorem ordered (lost : History L) (i j : Vertex L)
    (hi : some i ≠ lost) (hj : some j ≠ lost) (lt : i.val < j.val) :
    entry (multiplier lost) (logical lost) (some i) (some j) =
      (entry (multiplier lost) (logical lost) (some j) (some i) : R) := by
  by_cases h : i.val + 1 = j.val
  · obtain ⟨a, b⟩ := adjacent (R := R) (multiplier lost) (logical lost) i j h
    rw [a, b, level_eq lost i hi, level_eq lost j hj]
    cases lost with
    | none => rfl
    | some k =>
      have ne : i.val ≠ k.val := fun e => hi (congrArg some (Fin.ext e))
      simp only [level]
      split_ifs <;> first | rfl | omega
  · obtain ⟨a, b⟩ := distant (R := R) (multiplier lost) (logical lost) i j (by omega)
    rw [a, b]
    cases lost <;> simp only [logical, multiplier] <;>
      split_ifs <;> first | omega | simp

/-- A single choice works simultaneously for every subset avoiding `lost`. -/
theorem deletion {S : Set (History L)} (lost : History L) (missing : lost ∉ S) :
    Compatible (R := R) S (multiplier lost) (logical lost) := by
  intro a ha b hb
  have h₁ : a ≠ lost := fun e => missing (e ▸ ha)
  have h₂ : b ≠ lost := fun e => missing (e ▸ hb)
  cases a with
  | none =>
    cases lost with
    | none => exact (h₁ rfl).elim
    | some _ => cases b <;> rfl
  | some i =>
    cases b with
    | none =>
      cases lost with
      | none => exact (h₂ rfl).elim
      | some _ => rfl
    | some j =>
      rcases lt_trichotomy i.val j.val with lt | eq | gt
      · exact ordered lost i j h₁ h₂ lt
      · rw [Fin.ext eq]
      · exact (ordered lost j i h₂ h₁ gt).symm

end PathDeletion

/- GraphDiagonal.lean -/

/-! A diagonal phase refinement for the finite path code, including characteristic two. -/
namespace GraphDiagonal
open PathObstruction
variable {p : ℕ} [Fact p.Prime]

noncomputable def kappa (p : ℕ) : ℂ := if p = 2 then Complex.I else 1

noncomputable def g (z : ZMod p) : ℂ :=
  if p = 2 then (if z = 0 then 1 else Complex.I) else phase (-(z * (z - 1)) / 2)

omit [Fact p.Prime] in
theorem phase_unit (z : ZMod p) : star (phase z) * phase z = 1 := by
  unfold phase
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_mul, neg_div, neg_add_cancel, Complex.exp_zero]

private theorem neg_one_two : phase (-(1 : ZMod 2)) = -1 := by
  have pr : phase (-(1:ZMod 2)) = phase (1:ZMod 2) := by congr 1
  rw [pr]
  have h : (phase (1:ZMod 2) - 1) * (phase (1:ZMod 2) + 1) = 0 := by
    rw [sub_mul, mul_add, ← phase_add, show (1:ZMod 2)+1=0 by decide]
    simp [phase]
    ring
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr phase_one_ne))

private theorem g_shift_two (z : ZMod 2) : g (z+1) = kappa 2 * phase (-z) * g z := by
    have c : z = 0 ∨ z = 1 := by revert z; decide
    rcases c with rfl | rfl
    · simp [g, kappa, phase]
    · simp only [g, kappa, show (1:ZMod 2)+1=0 by decide, if_neg (one_ne_zero : (1:ZMod 2) ≠ 0), neg_one_two]
      simp [Complex.I_mul_I]

theorem g_shift (z : ZMod p) : g (z+1) = kappa p * phase (-z) * g z := by
  by_cases hp : p = 2
  · subst p
    exact g_shift_two z
  · have two : (2 : ZMod p) ≠ 0 := by
      have nd : ¬ (p ∣ 2) := fun dv =>
        hp ((Nat.dvd_prime Nat.prime_two).mp dv |>.resolve_left (Fact.out : p.Prime).ne_one)
      simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp nd)
    simp only [g,kappa,if_neg hp,one_mul, ← phase_add]
    congr 1
    field_simp
    ring

theorem g_unit (z : ZMod p) : star (g z) * g z = 1 := by
  by_cases hp : p = 2
  · by_cases h : z = 0 <;> simp [g,hp,h,Complex.I_mul_I]
  · simp only [g, if_neg hp, phase_unit]

end GraphDiagonal

/- PathGraph.lean -/

/-!
# Quadratic graph amplitudes for all proper subfamilies

The spectator coordinate is held at zero. With one history omitted,
the part of the symmetric coefficient matrix already prescribed by
the retained rows can be completed by reflection. We use only the
strict upper triangle in the polynomial, so characteristic two works
without division. A separate one-variable phase supplies the diagonal.
-/

namespace PathGraph

open PathDeletion PathObstruction

variable {L p : ℕ} [Fact p.Prime]

section Algebra

variable {R : Type*} [CommRing R]

def coeff (lost : History L) (i j : Vertex L) : R :=
  PathDeletion.row (multiplier lost) i (some j) - logical lost j

def upper (lost : History L) (i j : Vertex L) : R :=
  if i.val < j.val then
    if some i = lost then coeff lost j i else coeff lost i j
  else 0

theorem prescribed (lost : History L) (i j : Vertex L)
    (hi : some i ≠ lost) (hj : some j ≠ lost) :
    coeff lost i j = (coeff lost j i : R) := by
  let S : Set (History L) := {a | a ≠ lost}
  have h := deletion (R := R) (S := S) lost (fun e => e rfl) (some i) hi (some j) hj
  simp only [entry] at h
  unfold coeff
  exact sub_eq_sub_iff_add_eq_add.mpr h

private theorem logical_product (lost : History L) (i j : Vertex L) (h : i.val ≠ j.val) :
    logical lost i * logical lost j = (0 : R) := by
  cases lost <;> simp only [logical] <;> (try split_ifs) <;> first | omega | simp

theorem complete (lost : History L) (i j : Vertex L) (hi : some i ≠ lost) :
    upper lost i j + upper lost j i =
      (coeff lost i j + logical lost i * logical lost j : R) := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · rw [logical_product lost i j h.ne]
    simp [upper, h, h.not_gt, hi]
  · have e := Fin.ext h
    subst j
    simp [upper, coeff, local_zero]
    cases lost <;> simp only [logical] <;> (try split_ifs) <;> simp
  · rw [logical_product lost i j h.ne']
    by_cases hj : some j = lost
    · simp [upper, h, h.not_gt, hj]
    · simp [upper, h, h.not_gt, hj, prescribed lost i j hi hj]

def lin (a : Vertex L → R) (x : Config L R) : R :=
  ∑ j : Vertex L, a j * x j

theorem lin_shift (a : Vertex L → R) (x : Config L R) (i : Vertex L) :
    lin a (shift x i.val) = lin a x + a i := by
  simp [lin, shift, mul_add, Finset.sum_add_distrib, Fin.val_inj]

def quad (lost : History L) (x : Config L R) : R :=
  ∑ i : Vertex L, lin (upper lost i) x * x i

private theorem quad_delta (lost : History L) (x : Config L R) (i : Vertex L) :
    quad lost (shift x i.val) =
      quad lost x + (lin (upper lost i) x + lin (fun j => upper lost j i) x) := by
  unfold quad
  simp_rw [lin_shift, add_mul]
  rw [Finset.sum_add_distrib]
  change lin (fun j => lin (upper lost j) x) (shift x i.val) +
    lin (fun j => upper lost j i) (shift x i.val) = _
  rw [lin_shift, lin_shift, show (upper lost i i : R) = 0 by simp [upper], add_zero, add_assoc]
  rfl

theorem quad_shift (lost : History L) (x : Config L R) (i : Vertex L)
    (hi : some i ≠ lost) :
    quad lost (shift x i.val) = quad lost x +
      ((∑ j : Vertex L, PathDeletion.row (multiplier lost) i (some j) * x j)
        - lin (logical lost) x + logical lost i * lin (logical lost) x) := by
  rw [quad_delta]
  congr 1
  simp only [lin, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← add_mul, complete lost i j hi]
  unfold coeff
  ring

end Algebra

noncomputable section

open GraphDiagonal

/-- Unnormalised auxiliary amplitude at input t. -/
def amplitude (lost : History L) (t : ZMod p) (x : Config L (ZMod p)) : ℂ :=
  phase (quad lost x + t * lin (logical lost) x) * g (lin (logical lost) x)

/-- Phase of the single logical step, independent of the auxiliary configuration. -/
def correction (lost : History L) (t : ZMod p) (i : Vertex L) : ℂ :=
  if (logical lost i : ZMod p) = 0 then 1 else kappa p * phase (t + 1)

private theorem unit_mul {a b : ℂ} (ha : star a * a = 1) (hb : star b * b = 1) :
    star (a*b) * (a*b) = 1 := by
  rw [star_mul, mul_assoc, ← mul_assoc (star a), ha, one_mul, hb]

theorem correction_unit (lost : History L) (t : ZMod p) (i : Vertex L) :
    star (correction lost t i) * correction lost t i = 1 := by
  unfold correction
  split
  · simp
  · refine unit_mul ?_ (phase_unit _)
    unfold kappa
    split <;> simp [Complex.I_mul_I]

theorem amplitude_unit (lost : History L) (t : ZMod p) (x : Config L (ZMod p)) :
    star (amplitude lost t x) * amplitude lost t x = 1 :=
  unit_mul (phase_unit _) (g_unit _)

private theorem phase_step_identity (q r z s t : ZMod p) (hs : s = 0 ∨ s = 1) :
    phase (q + (r - z + s * z) + (t + 1) * (z + s)) * g (z + s) =
      (if s = 0 then 1 else kappa p * phase (t + 1)) * phase r * (phase (q + t*z) * g z) := by
  rcases hs with rfl | rfl
  · rw [zero_mul, add_zero, add_zero, if_pos rfl, one_mul]
    rw [show q + (r - z) + (t + 1) * z = r + (q + t*z) by ring, phase_add, mul_assoc]
  · rw [if_neg one_ne_zero, g_shift]
    let w := q + (r - z + 1*z) + (t + 1) * (z + 1)
    calc
      _ = kappa p * (phase w * phase (-z)) * g z := by unfold w; ring
      _ = kappa p * phase ((t + 1) + (r + (q + t*z))) * g z := by
        rw [← phase_add, show w + -z = (t + 1) + (r + (q + t*z)) by unfold w; ring]
      _ = _ := by rw [phase_add, phase_add r]; ring

theorem amplitude_shift (lost : History L) (t : ZMod p) (x : Config L (ZMod p))
    (i : Vertex L) (hi : some i ≠ lost) :
    amplitude lost (t+1) (shift x i.val) = correction lost t i *
      phase (∑ j : Vertex L, PathDeletion.row (multiplier lost) i (some j) * x j) *
      amplitude lost t x := by
  unfold amplitude correction
  rw [lin_shift, quad_shift lost x i hi]
  apply phase_step_identity
  cases lost <;> simp only [logical] <;> (try split_ifs) <;> simp

theorem amplitude_anchor (lost : History L) (t : ZMod p) (x : Config L (ZMod p))
    (h : none ≠ lost) :
    amplitude lost (t+1) x = amplitude lost t x := by
  cases lost with
  | none => exact (h rfl).elim
  | some k => simp [amplitude, lin, logical]

end

end PathGraph

/- PathRow.lean -/

/-! The coordinates of each corrected clock reproduce the local row and drift. -/

namespace PathGraph

open PathDeletion PathObstruction

variable {L p : ℕ} [Fact p.Prime]

theorem sum_row (hL : 2 ≤ L) (m : Vertex L → ZMod p) (i : Vertex L)
    (x : Config L (ZMod p)) :
    (∑ j : Vertex L, PathDeletion.row m i (some j) * x j) =
      PathObstruction.drift x i + m i * PathObstruction.row x i := by
  have hd : (∑ j : Vertex L, theta i (some j) * x j) = drift x i := by
    by_cases he : i.val = L
    · let b : Vertex L := ⟨L - 1, by omega⟩
      have hy (j : Vertex L) : j.val + 1 = L ↔ j = b := by
        simp only [b, Fin.ext_iff]
        omega
      simp [theta, drift, he, hy, b]
    · simp [theta, drift, he]
  have hf : (∑ j : Vertex L, flag i (some j) * x j) = PathObstruction.row x i := by
    by_cases hz : i.val = 0
    · simp [flag, PathObstruction.row, hz, Finset.sum_filter]
    by_cases he : i.val = L
    · simp [flag, PathObstruction.row, he, show L ≠ 0 by omega]
    have hi : i.val < L := by omega
    let a : Vertex L := ⟨i.val - 1, by omega⟩
    let b : Vertex L := ⟨i.val + 1, by omega⟩
    have hy (j : Vertex L) : flag i (some j) * x j =
        (if j = a then x j else 0) + (if j = b then x j else 0) := by
      simp only [flag, if_neg hz, if_neg he, Fin.ext_iff, a, b]
      split_ifs <;> first | omega | simp
    simp only [hy, Finset.sum_add_distrib]
    simp [PathObstruction.row, hz, hi, a, b]
  simp only [PathDeletion.row, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, hd, hf]

end PathGraph
namespace PathBranches
open QW02.PathBranches QW02.PathJoint
open PathObstruction
open scoped Matrix
noncomputable section

section Kraus

variable {J F I : Type} [Fintype J] [Fintype F] [DecidableEq F] [Fintype I]

end Kraus

variable {L p : ℕ} [Fact p.Prime]

theorem translate_zero (u : Config L (Site p)) (i : Fin (L + 1)) : translate u i 0 = u := by
  funext j
  simp [translate]

theorem translate_one (u : Config L (Site p)) (i : Fin (L + 1)) :
    translate u i 1 = shift u i.val := rfl

/-- Apply the history to one encoder Kraus matrix, retaining the classical
label 'flag h b' and tracing out the branch index b = (d,u). -/
def branch (h : History L) (V : Encoding L p) (b : Env L p) : Block p :=
  Matrix.of fun t x =>
    match h with
    | none => V (b,t) x
    | some i => phase (-(t * drift b.2 i)) * V ((b.1, translate b.2 i t), t) x

def Exact {m : ℕ} (E : Fin m → Encoding L p) (h : History L) : Prop :=
  ∃ (n : ℕ) (D : Site p → Fin n → Block p), (∀ y, TP (D y)) ∧
    Recovers (fun z : Fin m × Env L p × Fin n =>
      D (flag h z.2.1) z.2.2 * branch h (E z.1) z.2.1)

end
end PathBranches
namespace PathRecovery
open QW02.PathBranches QW02.PathJoint
open PathObstruction PathBranches
open scoped Matrix
noncomputable section

abbrev State (L p : ℕ) := Config L (Site p)
abbrev Amplitude (L p : ℕ) := Site p → State L p → ℂ

variable {L p : ℕ} [Fact p.Prime]

def UnitTable (f : Amplitude L p) : Prop := ∀ t u, star (f t u) * f t u = 1

def Law (f : Amplitude L p) (h : History L) : Prop :=
  ∃ G : Site p → Site p → ℂ, (∀ y t, star (G y t) * G y t = 1) ∧
    ∀ (u : State L p) (t : Site p),
      (match h with
      | none => f t u
      | some i => phase (-(t * drift u i)) * f t (translate u i t)) =
        f 0 u * G (flag h (0,u)) t

theorem anchor_law (f : Amplitude L p) (h : ∀ t u, f t u = f 0 u) : Law f none := by
  exact ⟨fun _ _ => 1, by simp, by intro u t; simpa using h t u⟩

def normalizer (L p : ℕ) [Fact p.Prime] : ℂ :=
  (↑(Real.sqrt (Fintype.card (State L p))) : ℂ)⁻¹

theorem normalizer_sq :
    star (normalizer L p) * normalizer L p = (Fintype.card (State L p) : ℂ)⁻¹ := by
  unfold normalizer
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← pow_two,
    ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

def amplitude (f : Amplitude L p) (t : Site p) (b : Env L p) : ℂ :=
  if b.1 = 0 then normalizer L p * f t b.2 else 0

theorem normalized (f : Amplitude L p) (hu : UnitTable f) (t : Site p) :
    ∑ b, star (amplitude f t b) * amplitude f t b = 1 := by
  have h (u : State L p) : star (normalizer L p * f t u) * (normalizer L p * f t u) =
      (Fintype.card (State L p) : ℂ)⁻¹ := by
    rw [star_mul, mul_assoc, ← mul_assoc (star (normalizer L p)), normalizer_sq, mul_left_comm,
      hu, mul_one]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Site p)]
  · simp only [amplitude, ↓reduceIte, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · intro d _ hd
    simp [amplitude, hd]
  · simp

def encode (f : Amplitude L p) : Encoding L p :=
  Matrix.of fun r x => if r.2 = x then amplitude f r.2 r.1 else 0

theorem encode_iso (f : Amplitude L p) (hu : UnitTable f) :
    (encode f)ᴴ * encode f = 1 := by
  ext i j
  by_cases eq : i = j
  · subst j
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, encode, ite_mul, mul_ite] using
      normalized f hu i
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, encode, mul_ite, eq, Ne.symm eq]

def gate (G : Site p → Site p → ℂ) (y : Site p) : Block p := Matrix.diagonal (G y)

theorem gate_unit (G : Site p → Site p → ℂ) (un : ∀ y t, star (G y t) * G y t = 1)
    (y : Site p) : (gate G y)ᴴ * gate G y = 1 := by
  simp [gate, Matrix.diagonal_mul_diagonal]
  exact funext (un y)

theorem exact (f : Amplitude L p) (hu : UnitTable f) (h : History L) (law : Law f h) :
    Exact (fun _ : Fin 1 => encode f) h := by
  obtain ⟨G, un, hg⟩ := law
  have br (b : Env L p) :
      branch h (encode f) b = amplitude f 0 b • gate G (flag h b) := by
    obtain ⟨d,u⟩ := b
    ext t x
    have e := hg u t
    by_cases hd : d = 0
    · subst d
      by_cases ht : t = x
      · subst x
        cases h <;> simpa [branch, encode, amplitude, gate, mul_assoc, mul_left_comm,
          mul_comm] using congrArg (fun k : ℂ => normalizer L p * k) e
      · cases h <;> simp [branch, encode, amplitude, gate, ht]
    · cases h <;> simp [branch, encode, amplitude, hd]
  refine ⟨1, fun y _ => (gate G y)ᴴ, ?_, ?_⟩
  · intro y
    simpa [TP] using (mul_eq_one_comm.mp (gate_unit G un y))
  · intro X
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    calc
      _ = ∑ b, (star (amplitude f 0 b) * amplitude f 0 b) • X := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [br, Matrix.mul_smul, gate_unit G un]
        simp [smul_smul, mul_comm]
      _ = X := by rw [← Finset.sum_smul, normalized f hu, one_smul]

def Possible (p : ℕ) [Fact p.Prime] (S : Set (History L)) : Prop :=
  ∃ (m : ℕ) (E : Fin m → Encoding L p), TP E ∧ ∀ h ∈ S, Exact E h

theorem possible (f : Amplitude L p) (hu : UnitTable f)
    (S : Set (History L)) (law : ∀ h ∈ S, Law f h) : Possible p S :=
  ⟨1, fun _ => encode f, by simpa [TP] using encode_iso f hu,
    fun h hh => exact f hu h (law h hh)⟩

/- From unit translations to arbitrary logical values. -/

omit [Fact p.Prime] in
theorem phase_unit (x : Site p) : star (phase x) * phase x = 1 := by
  unfold phase
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_I, Complex.conj_ofReal,
    mul_neg, neg_mul, neg_div, neg_add_cancel, Complex.exp_zero]

theorem unit_mul {a b : ℂ} (ha : star a * a = 1) (hb : star b * b = 1) :
    star (a*b) * (a*b) = 1 := by
  rw [star_mul, mul_assoc, ← mul_assoc (star a), ha, one_mul, hb]

theorem anchor_step (f : Amplitude L p) (step : ∀ t u, f (t+1) u = f t u) :
    Law f none := by
  apply anchor_law
  intro t u
  have iter (n : ℕ) : f n u = f 0 u := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, step, ih]
  simpa using iter t.val

theorem translate_succ (u : State L p) (i : Fin (L+1)) (t : Site p) :
    translate u i (t+1) = shift (translate u i t) i.val := by
  funext j
  by_cases h : j.val = i.val <;> simp [translate, shift, h, add_assoc]

theorem drift_translate (hL : 2 ≤ L) (u : State L p) (i : Fin (L+1)) (t : Site p) :
    drift (translate u i t) i = drift u i := by
  by_cases h : i.val = L
  · simp [drift, translate, h, show L-1 ≠ L by omega]
  · simp [drift, h]

theorem row_translate (u : State L p) (i : Fin (L+1)) (t : Site p) :
    row (translate u i t) i = row u i := by
  by_cases h : i.val = 0
  · simp only [row, h, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    simp [translate, show j.val ≠ i.val by omega]
  · simp [row, h, translate, show i.val - 1 ≠ i.val by omega]

theorem flag_zero (hL : 2 ≤ L) (u : State L p) (i : Fin (L+1)) :
    flag (some i) (0,u) = row u i := by
  by_cases h : i.val = L
  · simp [flag, h, row, show L ≠ 0 by omega]
  · simp [flag, h]

/-- A correction depending on the logical time and the flag can be accumulated
along the integer representative of each logical label. -/
theorem vertex_step (hL : 2 ≤ L) (f : Amplitude L p) (i : Fin (L+1))
    (c : Site p → Site p → ℂ) (cu : ∀ t y, star (c t y) * c t y = 1)
    (step : ∀ t u, f (t+1) (shift u i.val) = c t (row u i) * phase (drift u i) * f t u) :
    Law f (some i) := by
  have iter (n : ℕ) : ∃ g : Site p → ℂ, (∀ y, star (g y) * g y = 1) ∧
      ∀ u, phase (-((n : Site p) * drift u i)) * f n (translate u i n) =
        f 0 u * g (row u i) := by
    induction n with
    | zero =>
      exact ⟨fun _ => 1, by simp, by intro u; simp [translate_zero, phase]⟩
    | succ n ih =>
      obtain ⟨g, gu, law⟩ := ih
      refine ⟨fun y => c n y * g y, fun y => unit_mul (cu n y) (gu y), ?_⟩
      intro u
      rw [Nat.cast_succ, translate_succ, step, row_translate, drift_translate hL,
        add_mul, one_mul, neg_add, phase_add]
      have inv : phase (-(drift u i)) * phase (drift u i) = 1 := by
        rw [← phase_add, neg_add_cancel]
        simp [phase]
      calc
        _ = c n (row u i) * (phase (-((n : Site p) * drift u i)) *
              f n (translate u i n)) * (phase (-(drift u i)) * phase (drift u i)) := by ring
        _ = _ := by rw [inv, mul_one, law]; ring
  choose G un law using iter
  refine ⟨fun y t => G t.val y, fun y t => un t.val y, ?_⟩
  intro u t
  rw [flag_zero hL]
  simpa using law t.val u

end
end PathRecovery
namespace PathJoint
open QW02.PathBranches QW02.PathJoint
open PathObstruction PathBranches
open scoped Matrix
noncomputable section

variable {L p : ℕ} [Fact p.Prime]

theorem put_pair (y z : Site p) : (put y)ᴴ * put z = if y = z then 1 else 0 := by
  ext a b
  by_cases eq : y = z
  · subst z
    simp [put, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  · simp [put, Matrix.mul_apply, eq, Ne.symm eq]

theorem put_all : (∑ y : Site p, put y * (put y)ᴴ) = 1 := by
  ext ⟨y,a⟩ ⟨z,b⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, put, ite_and, apply_ite (starRingEnd ℂ)]

theorem extract_mul (h : History L) (b : Env L p) (V : Encoding L p) :
    extract h b * V = branch h V b := by
  ext t x
  simp only [Matrix.mul_apply, extract, Matrix.of_apply, ite_mul, zero_mul, Fintype.sum_ite_eq]
  cases h <;> simp [branch, selected, factor]

variable {m : ℕ}
variable {n : ℕ}

def selective (D : Site p → Fin n → Block p) (z : Site p × Fin n) :
    Matrix (Site p) (Receiver p) ℂ := D z.1 z.2 * (put z.1)ᴴ

theorem selective_tp (D : Site p → Fin n → Block p) (tp : ∀ y, TP (D y)) :
    TP (selective D) := by
  unfold TP
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ put_all
  apply Finset.sum_congr rfl
  intro y _
  have he (j : Fin n) : (selective D (y,j))ᴴ * selective D (y,j) =
      put y * ((D y j)ᴴ * D y j) * (put y)ᴴ := by
    simp only [selective, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  simp only [he, ← Matrix.sum_mul, ← Matrix.mul_sum]
  rw [show _ = _ from tp y, Matrix.mul_one]

theorem selective_mul (D : Site p → Fin n → Block p) (h : History L) (V : Encoding L p)
    (b : Env L p) (y : Site p) (j : Fin n) :
    selective D (y,j) * channel h b * V =
      if y = flag h b then D (flag h b) j * branch h V b else 0 := by
  simp only [selective, channel, Matrix.mul_assoc, extract_mul]
  rw [← Matrix.mul_assoc (put _)ᴴ, put_pair]
  split_ifs with eq
  · rw [eq, Matrix.one_mul]
  · rw [Matrix.zero_mul, Matrix.mul_zero]

theorem joint_of_exact (E : Fin m → Encoding L p) (h : History L) :
    Exact E h → JointExact E h := by
  rintro ⟨n, D, tp, ok⟩
  let e := (Fintype.equivFin (Site p × Fin n)).symm
  refine ⟨_, fun j => selective D (e j), ?_, ?_⟩
  · unfold TP
    exact (e.sum_comp (fun z => (selective D z)ᴴ * selective D z)).trans (selective_tp D tp)
  · intro X
    refine Eq.trans ?_ (ok X)
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    let K := fun z => selective D z * channel h b * E a
    refine (e.sum_comp (fun z => K z * X * (K z)ᴴ)).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (flag h b)]
    · simp only [K, selective_mul, if_true]
    · intro y _ hy
      simp [K, selective_mul, hy]
    · simp

end
end PathJoint
namespace PathFamily
open QW02.PathBranches QW02.PathJoint
open PathObstruction PathBranches PathRecovery PathJoint
open scoped Matrix

variable {L p : ℕ} [Fact p.Prime]

theorem graph_law (hL : 2 ≤ L) (lost h : History L) (hh : h ≠ lost) :
    Law (p := p) (PathGraph.amplitude lost) h := by
  cases h with
  | none =>
    exact anchor_step _ (fun t u => PathGraph.amplitude_anchor lost t u hh)
  | some i =>
    let m := PathDeletion.multiplier (R := ZMod p) lost i
    apply vertex_step hL _ i (fun t y => PathGraph.correction lost t i * phase (m * y))
    · exact fun t y => unit_mul (PathGraph.correction_unit lost t i) (phase_unit _)
    · intro t u
      rw [PathGraph.amplitude_shift lost t u i hh, PathGraph.sum_row hL, phase_add]
      unfold m
      ring

theorem deletion_encoder (hL : 2 ≤ L) (lost : History L) :
    ∃ V : Encoding L p, Vᴴ * V = 1 ∧
      ∀ h, h ≠ lost → Exact (fun _ : Fin 1 => V) h := by
  refine ⟨encode (PathGraph.amplitude lost), encode_iso _ (PathGraph.amplitude_unit lost), ?_⟩
  exact fun h hh => PathRecovery.exact _ (PathGraph.amplitude_unit lost) h (graph_law hL lost h hh)

end PathFamily
end QW02.Build
open QW02.Build
open QW02.Build.PathJoint

open QW02 QW02.PathBranches QW02.PathJoint
open scoped Matrix

theorem solution (p L : ℕ) [Fact p.Prime] (hL : 2 ≤ L) (lost : History L) :
    ∃ V : Encoding L p, Vᴴ * V = 1 ∧
      ∀ h, h ≠ lost → JointExact (fun _ : Fin 1 => V) h := by
  obtain ⟨V,iso,recover⟩ := PathFamily.deletion_encoder (p := p) hL lost
  exact ⟨V,iso,fun h hh => joint_of_exact _ _ (recover h hh)⟩
