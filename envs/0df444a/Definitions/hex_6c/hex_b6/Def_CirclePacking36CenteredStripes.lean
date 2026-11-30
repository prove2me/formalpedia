-- Prove2me | Definitions.hex_6c.hex_b6.Def_CirclePacking36CenteredStripes
-- name    : CirclePacking36CenteredStripes
-- status  : Definition
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:19:10.827768+00:00
-- url     : https://prove2.me/theorems/6cb644ef-aeed-5a74-948e-7e1337880bb6
-- title:
--   Centered stripe localization for 36 points in a square
-- statement:
--   Round each coordinate to the nearest point of the mesh with step $1/(60m)$. Each rounded label represents a centered interval clipped to the unit segment. The function gap gives the maximum distance between two such intervals in half-mesh units. The predicate localizesAt asks whether every 36-label family touching all four boundary lines and passing the exact integer gap test has at least six labels in each of six narrow strips in one of the two orientations. The strips are centered at $a/5$ for $a=0,\ldots,5$ and have half-width $1/26$.
-- source:
--   Alternate finite localization for https://prove2.me/theorems/147bdcc6-cfea-4ca8-99dc-9cfc2e63bded

import Mathlib

set_option autoImplicit false

namespace CirclePacking36CenteredStripes

/-- Largest gap between two clipped intervals, in units of half a lattice step. -/
def gap (N a b : ℕ) : ℤ :=
  2 * |(a : ℤ) - (b : ℤ)| + 2 -
    (if min a b = 0 then 1 else 0) - (if max a b = N then 1 else 0)

/-- Each target stripe has at least six labels whose rounding interval lies in it. -/
def counts (m : ℕ) (u : Fin 36 → Fin (60 * m + 1)) : Prop :=
  ∀ a : Fin 6, 6 ≤ (Finset.univ.filter fun i =>
    (26 : ℤ) * (2 * |((u i).val : ℤ) - 12 * (m : ℤ) * a.val| + 1) ≤
      120 * (m : ℤ)).card

/-- The centered finite configuration localizes in at least one axis orientation. -/
def localizesAt (m : ℕ) : Prop :=
  ∀ q : Fin 36 → Fin (60 * m + 1) × Fin (60 * m + 1),
    (∃ i, (q i).1.val = 0) →
    (∃ i, (q i).1.val = 60 * m) →
    (∃ i, (q i).2.val = 0) →
    (∃ i, (q i).2.val = 60 * m) →
    (∀ i j, i ≠ j → (24 * (m : ℤ)) ^ 2 <
      gap (60 * m) (q i).1.val (q j).1.val ^ 2 +
      gap (60 * m) (q i).2.val (q j).2.val ^ 2) →
    counts m (fun i => (q i).1) ∨ counts m (fun i => (q i).2)

end CirclePacking36CenteredStripes


