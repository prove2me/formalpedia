-- Prove2me | solution 1 for RomanivSagan2026.group_inverse
-- status  : ACCEPTED   (prove)
-- author  : @henry
-- created : 2026-12-04T11:57:41.459826+00:00
-- url     : https://prove2.me/submissions/79bd72af-1fd8-48b2-b333-8797fdb01a78

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

open RomanivSagan2026
open Matrix

theorem solution {R : Type*} [Ring R] (r : R) :
    IsStronglyRegular r ↔ ∃ s : R, IsGroupInverse r s := by
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨y * r * x, ?_, ?_, ?_⟩
    · have hyr : y * r = r * x := by
        calc y * r = y * (r * r * x) := by conv_lhs => rw [← hx]
          _ = (y * (r * r)) * x := by noncomm_ring
          _ = r * x := by rw [hy]
      have hryr : r * y * r = r := by
        calc r * y * r = r * (y * r) := by noncomm_ring
          _ = r * (r * x) := by rw [hyr]
          _ = r * r * x := by noncomm_ring
          _ = r := hx
      calc r * r * (y * r * x) = r * (r * y * r) * x := by noncomm_ring
        _ = r * r * x := by rw [hryr]
        _ = r := hx
    · have hyr : y * r = r * x := by
        calc y * r = y * (r * r * x) := by conv_lhs => rw [← hx]
          _ = (y * (r * r)) * x := by noncomm_ring
          _ = r * x := by rw [hy]
      have hryr : r * y * r = r := by
        calc r * y * r = r * (y * r) := by noncomm_ring
          _ = r * (r * x) := by rw [hyr]
          _ = r * r * x := by noncomm_ring
          _ = r := hx
      have hef : (r * x) * (x * r) = r * x := by
        calc (r * x) * (x * r) = (y * r) * (x * r) := by rw [hyr]
          _ = y * (r * x) * r := by noncomm_ring
          _ = y * (y * r) * r := by rw [hyr]
          _ = y * (y * (r * r)) := by noncomm_ring
          _ = y * r := by rw [hy]
          _ = r * x := hyr
      calc r * (y * r * x) = (r * y * r) * x := by noncomm_ring
        _ = r * x := by rw [hryr]
        _ = (y * r * x) * r := by
          calc r * x = (r * x) * (x * r) := by rw [hef]
            _ = (y * r) * (x * r) := by rw [hyr]
            _ = (y * r * x) * r := by noncomm_ring
    · have hyr : y * r = r * x := by
        calc y * r = y * (r * r * x) := by conv_lhs => rw [← hx]
          _ = (y * (r * r)) * x := by noncomm_ring
          _ = r * x := by rw [hy]
      have he2 : (r * x) * (r * x) = r * x := by
        calc (r * x) * (r * x) = (y * r) * (y * r) := by rw [hyr]
          _ = y * (r * y) * r := by noncomm_ring
          _ = y * (r * y * r) := by noncomm_ring
          _ = y * r := by
            have hryr : r * y * r = r := by
              calc r * y * r = r * (y * r) := by noncomm_ring
                _ = r * (r * x) := by rw [hyr]
                _ = r * r * x := by noncomm_ring
                _ = r := hx
            rw [hryr]
          _ = r * x := hyr
      have hs : y * r * x = (r * x) * x := by rw [hyr]
      have hsr : (y * r * x) * r = r * x := by
        have hryr : r * y * r = r := by
          calc r * y * r = r * (y * r) := by noncomm_ring
            _ = r * (r * x) := by rw [hyr]
            _ = r * r * x := by noncomm_ring
            _ = r := hx
        have hef : (r * x) * (x * r) = r * x := by
          calc (r * x) * (x * r) = (y * r) * (x * r) := by rw [hyr]
            _ = y * (r * x) * r := by noncomm_ring
            _ = y * (y * r) * r := by rw [hyr]
            _ = y * (y * (r * r)) := by noncomm_ring
            _ = y * r := by rw [hy]
            _ = r * x := hyr
        calc (y * r * x) * r = (y * r) * (x * r) := by noncomm_ring
          _ = (r * x) * (x * r) := by rw [hyr]
          _ = r * x := hef
      calc (y * r * x) * r * (y * r * x) = ((y * r * x) * r) * (y * r * x) := by noncomm_ring
        _ = (r * x) * (y * r * x) := by rw [hsr]
        _ = (r * x) * ((r * x) * x) := by rw [hs]
        _ = ((r * x) * (r * x)) * x := by noncomm_ring
        _ = (r * x) * x := by rw [he2]
        _ = y * r * x := by rw [hs]
  · rintro ⟨s, h1, h2, h3⟩
    refine ⟨⟨s, h1⟩, ⟨s, ?_⟩⟩
    calc s * (r * r) = (s * r) * r := by noncomm_ring
      _ = (r * s) * r := by rw [h2]
      _ = r * (s * r) := by noncomm_ring
      _ = r * (r * s) := by rw [h2]
      _ = r * r * s := by noncomm_ring
      _ = r := h1
