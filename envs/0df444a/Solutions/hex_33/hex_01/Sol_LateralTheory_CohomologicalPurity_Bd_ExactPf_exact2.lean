-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.ExactPf.exact2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:44:11.136199+00:00
-- url     : https://prove2.me/submissions/9867d0be-821c-4c22-bff8-d1f9c267fd54

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
import Theorems.hex_d9.hex_8a.Thm_P2M_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb___2b67ff057045
import Theorems.hex_26.hex_91.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb_sub
import Theorems.hex_72.hex_e9.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb_add
import Theorems.hex_08.hex_5e.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb_zero
import Theorems.hex_f5.hex_04.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb_w
import Theorems.hex_db.hex_88.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_zpb_coe
import Theorems.hex_ae.hex_33.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_hpb_mk
import Theorems.hex_31.hex_96.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_zero_iff
import Theorems.hex_c8.hex_98.Thm_LateralTheory_CohomologicalPurity_Bd_Good_tri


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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd LateralTheory.CohomologicalPurity.Bd.ExactPf
variable {R : Type} [CommRing R] {A B D I : Cx R}
namespace LateralTheory.CohomologicalPurity.Bd.ExactPf
theorem _root_.solution {i : A ⟶ B} {l r : B ⟶ D} (h : Good i l r I) (n : ℤ) (d) (hd : IsDelta i l r I n d) :
    Function.Exact (hpb i I n) d := by
  intro y
  obtain ⟨a, rfl⟩ := y.mk_surjective
  constructor
  · intro h0
    obtain ⟨c, b, ht⟩ := h.tri a
    have hb : CohomologyClass.mk b = 0 := by rw [← hd a c b ht, h0]; rfl
    rw [zero_iff n rfl] at hb
    obtain ⟨e, he⟩ := hb
    obtain ⟨h1, h2, h3⟩ := ht
    let c' : Cocycle B I n := Cocycle.mk (c - pb l e + pb r e) (n + 1) rfl (by
      rw [δ_add, δ_sub, pb_δ, pb_δ, he, h2, h3]; abel)
    refine ⟨CohomologyClass.mk c', ?_⟩
    rw [hpb_mk]
    congr 1
    apply Cocycle.ext
    rw [zpb_coe]
    change pb i (c - pb l e + pb r e) = a.1
    rw [pb_add, pb_sub, pb_w h.w, h1]; abel
  · rintro ⟨y, hy⟩
    obtain ⟨β, rfl⟩ := y.mk_surjective
    rw [← hy]
    have := hd (zpb i β) β.1 0 ⟨rfl, by rw [Cocycle.δ_eq_zero]; exact pb_zero l, pb_zero r⟩
    exact Subtype.ext (this.trans (CohomologyClass.mk_zero _ _ _))
end LateralTheory.CohomologicalPurity.Bd.ExactPf
