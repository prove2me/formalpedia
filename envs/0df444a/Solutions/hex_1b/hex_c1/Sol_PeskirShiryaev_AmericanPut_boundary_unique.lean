-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.boundary_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:16:02.515709+00:00
-- url     : https://prove2.me/submissions/9810a82a-cfb2-4514-b432-924fb3d8adaa

import Theorems.hex_c2.hex_dc.Thm_PeskirShiryaev_AmericanPut_candidate_boundary
import Theorems.hex_d8.hex_a4.Thm_PeskirShiryaev_AmericanPut_solves_boundary
import Theorems.hex_b5.hex_7d.Thm_PeskirShiryaev_AmericanPut_boundary_uniqueness

open PeskirShiryaev.AmericanPut

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) :
    M.Candidate M.boundary ∧ M.Solves M.boundary ∧
    ∀ c : ℝ → ℝ, M.Candidate c → M.Solves c →
      Set.EqOn c M.boundary (Set.Icc 0 M.T) :=
  ⟨candidate_boundary M, solves_boundary M, boundary_uniqueness M⟩
