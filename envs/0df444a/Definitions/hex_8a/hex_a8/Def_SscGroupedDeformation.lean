-- Prove2me | Definitions.hex_8a.hex_a8.Def_SscGroupedDeformation
-- name    : SscGroupedDeformation
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:19.841853+00:00
-- url     : https://prove2.me/theorems/8aa8929a-9002-5fe1-a3b6-fcf27ff3102e
-- title:
--   Local tensor products and affine Cauchy row selectors
-- statement:
--   The multivariate polynomial of one group before the incoming modes are replaced by their weighted source forms.

import Definitions.hex_3c.hex_0b.Def_SscDeformation
import Definitions.hex_c5.hex_25.Def_SscModes

namespace Ssc.D1

/-- Group row factors before substituting the source forms. A local assignment indexes
the retained tensor entries, selector bits and the contribution of the local columns. -/
noncomputable def groupedRows {R : Type} [CommRing R] {r : ℕ}
    {b m} (rows : Fin r → ℕ) (entry : ∀ g, Fin (b g) → R)
    (readBit : ∀ g, Fin (rows g) → Fin (b g) → Bool)
    (localValue : ∀ g, Fin (rows g) → Fin (b g) → R)
    (coefficient : ∀ g, Fin (rows g) → Incoming m g → R) : Rows (R:=R) b m :=
  fun g v => MvPolynomial.C (entry g v) * ∏ h, selector (readBit g h v)
    (MvPolynomial.C (localValue g h v) +
      ∑ z, MvPolynomial.C (coefficient g h z) * MvPolynomial.X z)

end Ssc.D1


