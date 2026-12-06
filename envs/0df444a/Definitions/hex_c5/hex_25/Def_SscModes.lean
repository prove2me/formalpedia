-- Prove2me | Definitions.hex_c5.hex_25.Def_SscModes
-- name    : SscModes
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:52:53.449824+00:00
-- url     : https://prove2.me/theorems/c525f12d-8c74-549e-9318-9392842a00df
-- title:
--   Target polynomials, source forms and child contractions
-- statement:
--   Each mode is indexed by a target and source group. The target specifies its exponent in a local monomial. A child value sums only the bits belonging to the corresponding source group.

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

namespace Ssc.D1

/-- A mode in the row polynomial at target t is indexed by its source group and its
index within the source-target pair. -/
abbrev Incoming {r : ℕ} (m : Fin r → Fin r → ℕ) (t : Fin r) := Σ s : Fin r, Fin (m t s)

abbrev Rows {R : Type} [CommSemiring R] {r : ℕ} (b : Fin r → ℕ) (m : Fin r → Fin r → ℕ) :=
  ∀ t, Fin (b t) → MvPolynomial (Incoming m t) R

abbrev SourceForms {R : Type} {r : ℕ} (b : Fin r → ℕ) (m : Fin r → Fin r → ℕ) :=
  ∀ t s, Fin (m t s) → Fin (b s) → R

noncomputable def possibleModes {R : Type} [CommSemiring R] {r : ℕ} {b : Fin r → ℕ}
    {m : Fin r → Fin r → ℕ} (P : Rows (R := R) b m) (t : Fin r) : Finset (Incoming m t →₀ ℕ) :=
  Finset.univ.biUnion (fun v => (P t v).support)

abbrev Tuple {R : Type} [CommSemiring R] {r : ℕ} {b : Fin r → ℕ}
    {m : Fin r → Fin r → ℕ} (P : Rows (R := R) b m) := ∀ t, ↥(possibleModes P t)

/-- Local bits are indexed together within each group. Their finite domains can represent
all of the row and column port assignments of one group. -/
noncomputable def groupsValue {R : Type} [CommSemiring R] {r : ℕ} {b : Fin r → ℕ}
    {m : Fin r → Fin r → ℕ} (P : Rows (R := R) b m) (L : SourceForms (R := R) b m) : R :=
  Finset.univ.sum (fun x : ∀ g, Fin (b g) => Finset.univ.prod (fun t =>
    MvPolynomial.eval (fun z : Incoming m t => L t z.1 z.2 (x z.1)) (P t (x t))))

/-- A child's target exponents select its row coefficient. Its source exponents evaluate
the forms using only the bits assigned to this same group. -/
noncomputable def childValue {R : Type} [CommSemiring R] {r : ℕ} {b : Fin r → ℕ}
    {m : Fin r → Fin r → ℕ} (P : Rows (R := R) b m) (L : SourceForms (R := R) b m)
    (β : Tuple P) (g : Fin r) : R :=
  Finset.univ.sum (fun v : Fin (b g) => (P g v).coeff (β g).val *
    Finset.univ.prod (fun t => Finset.univ.prod (fun z : Fin (m t g) =>
      (L t g z v) ^ ((β t).val ⟨g,z⟩))))

/-- Total weighted exponent contributed by modes whose source is group s. -/
noncomputable def sourceWeight {R : Type} [CommSemiring R] {r : ℕ} {b : Fin r → ℕ}
    {m : Fin r → Fin r → ℕ} {P : Rows (R := R) b m} (w : ∀ t s, Fin (m t s) → ℕ)
    (β : Tuple P) (s : Fin r) : ℕ :=
  Finset.univ.sum (fun t => Finset.univ.sum (fun z : Fin (m t s) => w t s z * (β t).val ⟨s,z⟩))

noncomputable def tupleWeight {R : Type} [CommSemiring R] {r : ℕ} {b : Fin r → ℕ}
    {m : Fin r → Fin r → ℕ} {P : Rows (R := R) b m} (w : ∀ t s, Fin (m t s) → ℕ)
    (β : Tuple P) : ℕ := Finset.univ.sum (sourceWeight w β)

end Ssc.D1


