-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.Good.mk_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:43:44.36758+00:00
-- url     : https://prove2.me/submissions/0363da72-cc22-4957-8d25-de20bb87bfb3

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_f4.hex_e1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDeltaPf
import Theorems.hex_9c.hex_7f.Thm_P2M_LateralTheory_CohomologicalPurity_Bd_pb___bf516b2d9ea0
import Theorems.hex_2e.hex_93.Thm_LateralTheory_CohomologicalPurity_Bd_pb_sub
import Theorems.hex_59.hex_5b.Thm_LateralTheory_CohomologicalPurity_Bd_pb_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
variable {R : Type} [CommRing R] {A B D : Cx R} {i : A ⟶ B} {l r : B ⟶ D} {I : Cx R}
namespace LateralTheory.CohomologicalPurity.Bd
namespace Good
theorem _root_.solution (hG : Good i l r I) {n : ℤ} {a : Cocycle A I n} {c : Cochain B I n} {b : Cocycle D I (n + 1)}
    (h : Tri i l r a c b) (ha : a ∈ coboundaries A I n) : CohomologyClass.mk b = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨f, hf⟩ := (mem_coboundaries_iff a (n - 1) (by omega)).1 ha
  obtain ⟨g, hg⟩ := hG.surj (n - 1) f
  obtain ⟨e, he1, he2⟩ := hG.glue n (c - δ (n - 1) n g) 0 (by
    rw [pb_sub, pb_δ, hg, hf, h1, sub_self, pb_zero])
  rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff b n rfl]
  refine ⟨e, hG.ext (n + 1) _ _ ?_ ?_⟩
  · rw [pb_δ, he1, h2, δ_sub, δ_δ, sub_zero]
  · rw [pb_δ, he2, h3, δ_zero]
end Good
end LateralTheory.CohomologicalPurity.Bd
