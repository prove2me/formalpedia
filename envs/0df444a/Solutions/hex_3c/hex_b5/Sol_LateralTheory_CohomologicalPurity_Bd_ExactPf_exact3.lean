-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.ExactPf.exact3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:52:00.77091+00:00
-- url     : https://prove2.me/submissions/eb1b7b27-9183-4d5e-a015-5c6fe5be947a

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
import Theorems.hex_d9.hex_8a.Thm_P2M_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb___2b67ff057045
import Theorems.hex_26.hex_91.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb_sub
import Theorems.hex_f5.hex_04.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_pb_w
import Theorems.hex_db.hex_88.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_zpb_coe
import Theorems.hex_ae.hex_33.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_hpb_mk
import Theorems.hex_31.hex_96.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_zero_iff
import Theorems.hex_74.hex_31.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_mk_eq_of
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
    Function.Exact d ((hpb l I (n + 1)).comp (hpb r I (n + 1)).ker.subtype) := by
  rintro ⟨x, hx⟩
  obtain ⟨b, rfl⟩ := x.mk_surjective
  show hpb l I (n + 1) (CohomologyClass.mk b) = 0 ↔ _
  constructor
  · intro hl
    rw [AddMonoidHom.mem_ker, hpb_mk, zero_iff n rfl] at hx
    rw [hpb_mk, zero_iff n rfl] at hl
    obtain ⟨e₁, he₁⟩ := hl
    obtain ⟨e₂, he₂⟩ := hx
    obtain ⟨g, hg₁, hg₂⟩ := h.glue n e₂ e₂ rfl
    let b' : Cocycle D I (n + 1) := Cocycle.mk (b.1 - δ n (n + 1) g) (n + 1 + 1) rfl (by
      rw [δ_sub, δ_δ, Cocycle.δ_eq_zero, sub_zero])
    let a : Cocycle A I n := Cocycle.mk (pb i (e₁ - e₂)) (n + 1) rfl (by
      rw [pb_δ, δ_sub, he₁, he₂, zpb_coe, zpb_coe, pb_sub, pb_w h.w, sub_self])
    have ht : Tri i l r a (e₁ - e₂) b' := by
      refine ⟨rfl, ?_, ?_⟩
      · change pb l (b.1 - δ n (n + 1) g) = _
        rw [pb_sub, ← pb_δ, hg₁, δ_sub, he₁, zpb_coe]
      · change pb r (b.1 - δ n (n + 1) g) = _
        rw [pb_sub, ← pb_δ, hg₂, he₂, zpb_coe, sub_self]
    refine ⟨CohomologyClass.mk a, Subtype.ext ((hd a _ b' ht).trans ?_)⟩
    exact mk_eq_of n rfl _ _ (-g) (by change (b.1 - δ n (n + 1) g) - b.1 = _; rw [δ_neg]; abel)
  · rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := y.mk_surjective
    obtain ⟨c, b0, ht⟩ := h.tri a
    have hb : CohomologyClass.mk b = CohomologyClass.mk b0 := by
      rw [← hd a c b0 ht, hy]
    rw [hb, hpb_mk, zero_iff n rfl]
    exact ⟨c, ht.2.1.symm⟩
end LateralTheory.CohomologicalPurity.Bd.ExactPf
