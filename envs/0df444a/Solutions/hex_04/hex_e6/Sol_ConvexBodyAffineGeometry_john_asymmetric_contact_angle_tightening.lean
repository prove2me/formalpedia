-- Prove2me | solution 1 for ConvexBodyAffineGeometry.john_asymmetric_contact_angle_tightening
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:44:41.027869+00:00
-- url     : https://prove2.me/submissions/0885fbe0-3236-4e12-b55e-bf3eb305b7db

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution
    (S mu r : Int) (pts : List (Int × Int))
    (hpts : ∀ p ∈ pts, 0 ≤ p.1 ∧ -(mu * r) ≤ S * p.2 ∧ p.2 ≤ S)
    (hbal : wsum pts (fun p => p.2) = 0)
    (hiso : wsum pts (fun p => p.2 ^ 2) = r ^ 2) :
    r * (S * mu * wsum pts (fun _ => 1) - S * r)
      = wsum pts (fun p => (S - p.2) * (mu * r + S * p.2)) ∧
    0 ≤ r * (S * mu * wsum pts (fun _ => 1) - S * r) := by
  have hgen :
      wsum pts (fun p => (S - p.2) * (mu * r + S * p.2))
        = S * mu * r * wsum pts (fun _ => 1)
          + (S ^ 2 - mu * r) * wsum pts (fun p => p.2)
          - S * wsum pts (fun p => p.2 ^ 2) ∧
      0 ≤ wsum pts (fun p => (S - p.2) * (mu * r + S * p.2)) := by
    clear hbal hiso
    induction pts with
    | nil => simp [wsum]
    | cons hd tl ih =>
      simp only [wsum]
      have hhd := hpts hd (List.mem_cons_self ..)
      have htl := ih (fun p hp => hpts p (List.mem_cons_of_mem hd hp))
      have hfac : 0 ≤ (S - hd.2) * (mu * r + S * hd.2) := Int.mul_nonneg (by omega) (by omega)
      have hterm : 0 ≤ hd.1 * ((S - hd.2) * (mu * r + S * hd.2)) := Int.mul_nonneg hhd.1 hfac
      have hid :
          hd.1 * ((S - hd.2) * (mu * r + S * hd.2))
            = S * mu * r * (hd.1 * 1) + (S ^ 2 - mu * r) * (hd.1 * hd.2) - S * (hd.1 * hd.2 ^ 2) := by
        grind
      have h1 : S * mu * r * (hd.1 * 1 + wsum tl (fun _ => 1))
                  = S * mu * r * (hd.1 * 1) + S * mu * r * wsum tl (fun _ => 1) := by grind
      have h2 : (S ^ 2 - mu * r) * (hd.1 * hd.2 + wsum tl (fun p => p.2))
                  = (S ^ 2 - mu * r) * (hd.1 * hd.2) + (S ^ 2 - mu * r) * wsum tl (fun p => p.2) := by grind
      have h3 : S * (hd.1 * hd.2 ^ 2 + wsum tl (fun p => p.2 ^ 2))
                  = S * (hd.1 * hd.2 ^ 2) + S * wsum tl (fun p => p.2 ^ 2) := by grind
      exact ⟨by omega, by omega⟩
  have h1 : r * (S * mu * wsum pts (fun _ => 1) - S * r)
              = S * mu * r * wsum pts (fun _ => 1) - S * r ^ 2 := by grind
  rw [hbal, hiso] at hgen
  have h2 : (S ^ 2 - mu * r) * 0 = 0 := by grind
  exact ⟨by omega, by omega⟩
