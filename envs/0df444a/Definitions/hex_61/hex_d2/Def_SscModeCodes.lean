-- Prove2me | Definitions.hex_61.hex_d2.Def_SscModeCodes
-- name    : SscModeCodes
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:21.511506+00:00
-- url     : https://prove2.me/theorems/61d28cf5-0827-50c9-8c6c-c2e15fce95b2
-- title:
--   Bounded mode arrays independent of tensor entries
-- statement:
--   Each entry of a bounded code gives one exponent. Its child evaluation reads the coefficient selected at the target and the matching powers of the source forms.

import Definitions.hex_c5.hex_25.Def_SscModes

namespace Ssc.D1

/-- Finite exponent arrays available before any row entry is evaluated. -/
abbrev ModeCode {r : ℕ} (m : Fin r → Fin r → ℕ) (p : ℕ) := ∀ t, Incoming m t → Fin (p+1)

/-- Read successive exponents in the chosen order of the packet modes. -/
def readModeWord {r n : ℕ} {m : Fin r → Fin r → ℕ} (p : ℕ)
    (order : Fin n ≃ Σ t, Incoming m t) (xs : List ℕ) : ModeCode m p :=
  fun t z => Fin.ofNat (p+1) (xs[(order.symm ⟨t,z⟩).val]?.getD 0)

noncomputable def codeMonomial {r p : ℕ} {m : Fin r → Fin r → ℕ}
    (code : ModeCode m p) (t : Fin r) : Incoming m t →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun z => (code t z).val)

def codeWeight {r p : ℕ} {m : Fin r → Fin r → ℕ} (w : ∀ t s, Fin (m t s) → ℕ)
    (code : ModeCode m p) : ℕ :=
  Finset.univ.sum (fun s => Finset.univ.sum (fun t => Finset.univ.sum
    (fun z : Fin (m t s) => w t s z * (code t ⟨s,z⟩).val)))

noncomputable def codedChild {R : Type} [CommSemiring R] {r p : ℕ} {b : Fin r → ℕ}
    {m : Fin r → Fin r → ℕ} (P : Rows (R := R) b m) (L : SourceForms (R := R) b m)
    (code : ModeCode m p) (g : Fin r) : R :=
  Finset.univ.sum (fun v : Fin (b g) => (P g v).coeff (codeMonomial code g) *
    Finset.univ.prod (fun t => Finset.univ.prod (fun z : Fin (m t g) =>
      (L t g z v)^(code t ⟨g,z⟩).val)))

end Ssc.D1


