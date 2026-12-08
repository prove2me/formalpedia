-- Prove2me | solution 1 for SignedGraphDnSNFCore.unbalanced_det_div_four
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:52:54.92136+00:00
-- url     : https://prove2.me/submissions/cad992c0-6129-4ca1-bee1-ec4678a85b15

theorem solution (g : Nat) : 4 ∣ 4 * g :=
  ⟨g, rfl⟩
