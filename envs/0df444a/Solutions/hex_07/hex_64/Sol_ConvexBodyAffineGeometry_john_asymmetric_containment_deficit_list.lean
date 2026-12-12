-- Prove2me | solution 1 for ConvexBodyAffineGeometry.john_asymmetric_containment_deficit_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:44:29.531531+00:00
-- url     : https://prove2.me/submissions/96a5c4db-5a75-4dd2-bbfa-cd5645edd555

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution
    (S r : Int) (pts : List (Int × Int))
    (hpts : ∀ p ∈ pts, 0 ≤ p.1 ∧ -r ≤ p.2 ∧ p.2 ≤ S)
    (hbal : wsum pts (fun p => p.2) = 0)
    (hiso : wsum pts (fun p => p.2 ^ 2) = r ^ 2) :
    r * (S * wsum pts (fun _ => 1) - r) = wsum pts (fun p => (S - p.2) * (r + p.2)) ∧
    0 ≤ r * (S * wsum pts (fun _ => 1) - r) := by
  have hgen :
      wsum pts (fun p => (S - p.2) * (r + p.2))
        = S * r * wsum pts (fun _ => 1) + (S - r) * wsum pts (fun p => p.2) - wsum pts (fun p => p.2 ^ 2) ∧
      0 ≤ wsum pts (fun p => (S - p.2) * (r + p.2)) := by
    clear hbal hiso
    induction pts with
    | nil => simp [wsum]
    | cons hd tl ih =>
      simp only [wsum]
      have hhd := hpts hd (List.mem_cons_self ..)
      have htl := ih (fun p hp => hpts p (List.mem_cons_of_mem hd hp))
      have hfac : 0 ≤ (S - hd.2) * (r + hd.2) := Int.mul_nonneg (by omega) (by omega)
      have hterm : 0 ≤ hd.1 * ((S - hd.2) * (r + hd.2)) := Int.mul_nonneg hhd.1 hfac
      have hid :
          hd.1 * ((S - hd.2) * (r + hd.2))
            = S * r * (hd.1 * 1) + (S - r) * (hd.1 * hd.2) - hd.1 * hd.2 ^ 2 := by grind
      have h1 : S * r * (hd.1 * 1 + wsum tl (fun _ => 1))
                  = S * r * (hd.1 * 1) + S * r * wsum tl (fun _ => 1) := by grind
      have h2 : (S - r) * (hd.1 * hd.2 + wsum tl (fun p => p.2))
                  = (S - r) * (hd.1 * hd.2) + (S - r) * wsum tl (fun p => p.2) := by grind
      exact ⟨by omega, by omega⟩
  have h1 : r * (S * wsum pts (fun _ => 1) - r)
              = S * r * wsum pts (fun _ => 1) - r ^ 2 := by grind
  rw [hbal, hiso] at hgen
  have h2 : (S - r) * 0 = 0 := by grind
  exact ⟨by omega, by omega⟩
