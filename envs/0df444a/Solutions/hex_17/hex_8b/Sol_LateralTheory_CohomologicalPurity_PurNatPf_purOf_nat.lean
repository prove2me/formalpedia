-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.PurNatPf.purOf_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:41.387082+00:00
-- url     : https://prove2.me/submissions/2542029d-82af-4717-860f-739df0e32991

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_62.hex_85.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurNatPf
import Theorems.hex_94.hex_f4.Thm_LateralTheory_CohomologicalPurity_PurNatPf_act_pull
import Theorems.hex_e3.hex_67.Thm_LateralTheory_CohomologicalPurity_PurNatPf_pull_pull
import Theorems.hex_d5.hex_57.Thm_LateralTheory_CohomologicalPurity_PurNatPf_purOf_char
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.PurNatPf
open PurPf
namespace LateralTheory.CohomologicalPurity.PurNatPf
theorem _root_.solution (hN : DivisorNaturality) {d : ℕ} (hC : IsCl d (fcl d)) {P' P : SP d} (φ : P'.Hom P) (t : Tube P) (t' : Tube P')
    (b : t'.E ⟶ t.E) (hb : b ≫ t.π = t'.π ≫ sch.map φ.f) (q : ℕ) [NeZero q] (hq : IsUnit (q : Γ(P.X, ⊤)))
    (n i : ℤ) (x : Ht q (sch.obj P.Z) n i) :
    Hs.pull q (opnMap φ.f _ _ φ.le) _ _ (purOf t q hq n i x) =
      purOf t' q (unit_of φ q hq) n i (pull _ (sch.map φ.g) _ _ x) := by
  symm

  set e := (AddEquiv.ofBijective _ ((t.ok q hq).1 i n)).symm (pull _ (pullback.snd t.π (sch.map P.ι)) (tw q i) n x)
    with he_def
  have he : pull _ (pullback.fst t.π (sch.map P.ι)) (tw q i) n e = pull _ (pullback.snd t.π (sch.map P.ι)) (tw q i) n x :=
    (AddEquiv.ofBijective _ ((t.ok q hq).1 i n)).apply_symm_apply _
  have hy : Hs.pull q (abvMap P.U t.π) _ _ (purOf t q hq n i x) =
      Hs.act q (P := abv P.U t.π) e (Hs.pull q (abvMap P.U t.π) _ _ (fcl d q P)) :=
    (AddEquiv.ofBijective _ ((t.ok q hq).2.2.1 (n + 2 * d) (i + d))).apply_symm_apply _

  have hw : (pullback.fst t'.π (sch.map P'.ι) ≫ b) ≫ t.π = (pullback.snd t'.π (sch.map P'.ι) ≫ sch.map φ.g) ≫ sch.map P.ι := by
    rw [Category.assoc, hb, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, φ.cart.w]
  let c : pullback t'.π (sch.map P'.ι) ⟶ pullback t.π (sch.map P.ι) := pullback.lift _ _ hw

  have hw2 : (pullback.fst t'.π (sch.map P'.U.ι) ≫ b) ≫ t.π =
      (pullback.snd t'.π (sch.map P'.U.ι) ≫ sch.map (φ.f.resLE P.U P'.U φ.le)) ≫ sch.map P.U.ι := by
    rw [Category.assoc, hb, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, Scheme.Hom.resLE_comp_ι]
  let ψ : abv P'.U t'.π ⟶ abv P.U t.π := Arrow.homMk (pullback.lift _ _ hw2) b (by simp only [abv, Arrow.mk_hom]; exact pullback.lift_fst _ _ _)
  have hsq : abvMap P'.U t'.π ≫ opnMap φ.f _ _ φ.le = ψ ≫ abvMap P.U t.π := by
    apply Arrow.hom_ext
    · simp only [Arrow.comp_left, abvMap, opnMap, ψ, Arrow.homMk_left]; exact (pullback.lift_snd _ _ _).symm
    · simp only [Arrow.comp_right, abvMap, opnMap, ψ, Arrow.homMk_right]; exact hb.symm
  apply purOf_char t' q _ n i _ _ (pull _ b _ _ e)
  · rw [← pull_comp, ← pull_comp, show pullback.fst t'.π (sch.map P'.ι) ≫ b = c ≫ pullback.fst t.π (sch.map P.ι) from (pullback.lift_fst _ _ hw).symm,
      show pullback.snd t'.π (sch.map P'.ι) ≫ sch.map φ.g = c ≫ pullback.snd t.π (sch.map P.ι) from (pullback.lift_snd _ _ hw).symm,
      pull_comp, pull_comp, he]
  · rw [pull_pull, hsq, ← pull_pull, hy]
    refine (act_pull hN q ψ (P := abv P.U t.π) e _).trans ?_
    congr 1
    rw [pull_pull, ← hsq, ← pull_pull, (hC q).2.1 P' P φ hq]
end LateralTheory.CohomologicalPurity.PurNatPf
