-- Prove2me | solution 1 for QuantumWassersteinQEC.w3_primal_dual_exact_match
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:50:36.940532+00:00
-- url     : https://prove2.me/submissions/68d2f55c-dd85-46c8-8a07-8cbec6bd299d

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution :
    let al0 : QuadInt 33 := ⟨2, 0⟩
    let al3 : QuadInt 33 := ⟨2, 0⟩
    let bp1 : QuadInt 33 := ⟨14, 0⟩
    let bm1 : QuadInt 33 := ⟨4, 0⟩
    let bp2 : QuadInt 33 := ⟨-3, 1⟩
    let bm2 : QuadInt 33 := ⟨3, 1⟩
    let total := QuadInt.add (QuadInt.add (QuadInt.add al0 al3) (QuadInt.add bp1 bm1))
                             (QuadInt.add bp2 bm2)
    let gap : QuadInt 33 := ⟨-5, 1⟩
    QuadInt.isPos bp2 ∧
    QuadInt.isPos bm2 ∧
    QuadInt.scale 3 total = QuadInt.scale 6 ⟨11, 1⟩ ∧
    QuadInt.isPos gap := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Or.inr (Or.inr (Or.inr ⟨by decide, by decide, by decide⟩))
  · exact Or.inl ⟨by decide, by decide⟩
  · decide
  · exact Or.inr (Or.inr (Or.inr ⟨by decide, by decide, by decide⟩))
