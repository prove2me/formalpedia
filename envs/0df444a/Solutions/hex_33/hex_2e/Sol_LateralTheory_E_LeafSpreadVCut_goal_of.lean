-- Prove2me | solution 1 for LateralTheory.E.LeafSpreadVCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:13.809609+00:00
-- url     : https://prove2.me/submissions/d64a8cf2-50de-4dad-89af-0d9b320831c8

import Definitions.hex_61.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeoVCut
import Definitions.hex_15.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadVCut
import Theorems.hex_f4.hex_a1.Thm_LateralTheory_E_LeafSpreadVCut_succ_le_of_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadVCut
namespace LateralTheory.E.LeafSpreadVCut
theorem _root_.solution (hD : LeafDescendV) (hB : LeafCloseB) (hE : LeafExtendY) : LateralTheory.E.LeafGeoVCut.LeafSpreadV := by
  intro k _ _ X _ p _ Ω _ _ _ hdim C0 c0 e hc0 he C1 C2 γ1 γ2 h1 h2 _ _
  obtain ⟨R, hR, D0, D1, D2, q, d1, d2, f, v0, v1, v2, pq, sq, pq1, sq1, pq2, sq2, hf, irr, dD, P0, P1, P2,
    c1, c2, ve⟩ := hD k p Ω c0 e hc0 he C1 C2 γ1 γ2 h1 h2
  have : Algebra.FiniteType k R := Subalgebra.fg_iff_finiteType R |>.mp hR
  obtain ⟨B, b, ι, iB, pb, oι, hι, dB⟩ := hB k R
  obtain ⟨Y0, Y1, Y2, π, g1, g2, h, w0, w1, w2, m0, m1, m2, f1, irrY, dY, Q0, Q1, Q2, e1, e2, we⟩ :=
    hE k p R B b ι hι D0 D1 D2 q d1 d2 f pq sq pq1 sq1 pq2 sq2 hf irr
  have hR' : ringKrullDim R < topologicalKrullDim X := hdim R hR
  obtain ⟨hle, hlt⟩ := succ_le_of_lt hR'
  have := hc0.1
  obtain ⟨x⟩ : Nonempty C0 := inferInstance
  refine ⟨B, Y0, Y1, Y2, b, ι.opensRange, π, g1, g2, h, Spec.map (CommRingCat.ofHom (algebraMap R Ω)) ≫ ι,
    v0 ≫ w0, v1 ≫ w1, v2 ≫ w2, iB, pb, ?_, m0, m1, m2, f1, lt_of_le_of_lt dB hR', irrY, dY.trans (dD.trans hle),
    lt_of_le_of_lt (dY.trans dD) hlt, ⟨(v0 ≫ w0) x, ?_⟩, P0.paste_horiz Q0, P1.paste_horiz Q1, P2.paste_horiz Q2, ?_, ?_,
    by rw [Category.assoc, we, ve]⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨_, rfl⟩
  · show π ((v0 ≫ w0) x) ∈ Set.range ι
    rw [← Scheme.Hom.comp_apply, Category.assoc, Q0.w, ← Category.assoc, P0.w]
    exact ⟨_, rfl⟩
  · rw [← Category.assoc, c1, Category.assoc, Category.assoc, e1]
  · rw [← Category.assoc, c2, Category.assoc, Category.assoc, e2]
end LateralTheory.E.LeafSpreadVCut
