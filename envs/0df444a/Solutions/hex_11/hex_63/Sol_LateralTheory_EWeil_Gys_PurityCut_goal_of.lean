-- Prove2me | solution 1 for LateralTheory.EWeil.Gys.PurityCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:42:40.635758+00:00
-- url     : https://prove2.me/submissions/0c720998-61fc-4772-a944-5ec961266384

import Definitions.hex_9b.hex_ab.Def_Development_EtaleCohomology_WeilConjectures_GysinSeqCut
import Definitions.hex_0c.hex_1c.Def_Development_EtaleCohomology_WeilConjectures_PurityCut
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.Gys LateralTheory.EWeil.Gys.PurityCut
open LateralTheory.EWeil.Gys
namespace LateralTheory.EWeil.Gys.PurityCut
theorem _root_.solution (hS : SuppSeq) (hE : EmptyVan) (hC : Compare) : Purity := by
  intro hB l _ r
  obtain ⟨o, bd, hex, hnat, hred⟩ := hS
  obtain ⟨θ, hθn, hθr⟩ := hC hB l r
  have bij : ∀ (q : ℕ) (i : ℤ) (Z : Scheme.{0}) (n : ℤ), Function.Bijective (o q i (initial.to Z) n) := by
    intro q i Z n
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
      obtain ⟨z, rfl⟩ := ((hex q i (initial.to Z) m).2.2 x).1 hx
      have := hE q m i
      rw [Subsingleton.elim z 0, map_zero]
    · haveI := hE q n i
      exact ((hex q i (initial.to Z) n).1 y).1 (Subsingleton.elim _ _)
  let e : ∀ (q : ℕ) (i : ℤ) (Z : Scheme.{0}) (n : ℤ), HZ q i (initial.to Z) n ≃+ Ht q (sch.obj Z) n i :=
    fun q i Z n => AddEquiv.ofBijective (o q i (initial.to Z) n) (bij q i Z n)
  have he : ∀ q i Z n x, e q i Z n x = o q i (initial.to Z) n x := fun _ _ _ _ _ => rfl
  refine ⟨fun P c i a b h => (e (l ^ c) i P.Z a).symm.trans (θ P c i a b h), ?_, ?_⟩
  · intro P' P f c i a b h x
    simp only [AddEquiv.trans_apply]
    rw [← hθn]
    congr 1
    apply (e (l ^ c) i P'.Z a).injective
    rw [AddEquiv.apply_symm_apply, he, (hnat (l ^ c) i (initial.to P.Z) (initial.to P'.Z) f.fZ (𝟙 _)
      (initial.hom_ext _ _) a).1, ← he, AddEquiv.apply_symm_apply]
  · intro P c i a b h x
    simp only [AddEquiv.trans_apply]
    rw [← hθr]
    congr 1
    apply (e (l ^ c) i P.Z a).injective
    rw [AddEquiv.apply_symm_apply, he, (hred (l ^ (c + 1)) (l ^ c) i (initial.to P.Z) a).1, ← he,
      AddEquiv.apply_symm_apply]
end LateralTheory.EWeil.Gys.PurityCut
