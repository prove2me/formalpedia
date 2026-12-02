-- Prove2me | Definitions.hex_7a.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_EqvOfCompRight
-- name    : Development_EtaleCohomology_EtaleSheaves_EqvOfCompRight
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T09:41:13.71023+00:00
-- url     : https://prove2.me/theorems/7a5d6179-9b60-553f-983d-1a6495380aad
-- title:
--   Eqv Of Comp Right
-- statement:
--   Definitions and structural lemmas for Eqv Of Comp Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EqvOfCompRight.lean

import Definitions.hex_4b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_ZariskiLocalCech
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.CechSigmaProof
abbrev cov {X : Scheme.{0}} (O : X.Opens) {ι : Type} (V : ι → X.Opens) (hV : ∀ j, V j ≤ O) :
    (∐ fun j => (V j).toScheme) ⟶ O.toScheme :=
  Sigma.desc fun j => X.homOfLE (hV j)
theorem pre_le {Y X : Scheme.{0}} (g : Y ⟶ X) {A B : X.Opens} (h : A ≤ B) : g ⁻¹ᵁ A ≤ g ⁻¹ᵁ B :=
  fun _ hx => h hx
theorem sq_cov {Y X : Scheme.{0}} (g : Y ⟶ X) (O : X.Opens) {ι : Type} (V : ι → X.Opens) (hV : ∀ j, V j ≤ O) :
    Limits.Sigma.map (fun j => g ∣_ V j) ≫ cov O V hV = cov (g ⁻¹ᵁ O) (fun j => g ⁻¹ᵁ V j) (fun j => pre_le g (hV j)) ≫ g ∣_ O := by
  refine Sigma.hom_ext _ _ fun j => ?_
  rw [← cancel_mono O.ι]
  simp [cov, morphismRestrict_ι]
instance cov_smooth {X : Scheme.{0}} (O : X.Opens) {ι : Type} (V : ι → X.Opens) (hV : ∀ j, V j ≤ O) :
    Smooth (cov O V hV) :=
  haveI : IsZariskiLocalAtSource @Smooth.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0}) (Q := RingHom.Smooth)
  IsZariskiLocalAtSource.sigmaDesc (P := @Smooth.{0}) fun _ => inferInstance
def arr {Y X : Scheme.{0}} (g : Y ⟶ X) (O : X.Opens) {ι : Type} (V : ι → X.Opens) (hV : ∀ j, V j ≤ O) :
    Arrow.mk (yoneda.map (cov (g ⁻¹ᵁ O) (fun j => g ⁻¹ᵁ V j) (fun j => pre_le g (hV j)))) ⟶
      Arrow.mk (yoneda.map (cov O V hV)) :=
  Arrow.homMk (yoneda.map (Limits.Sigma.map fun j => g ∣_ V j)) (yoneda.map (g ∣_ O))
    (by simp only [Arrow.mk_hom]; rw [← Functor.map_comp, ← Functor.map_comp, sq_cov g O V hV])
def LevelIso : Prop := ∀ {Y X : Scheme.{0}} (g : Y ⟶ X) (O : X.Opens) {ι : Type} (V : ι → X.Opens) (hV : ∀ j, V j ≤ O)
  (n : ℕ), Nonempty (Arrow.mk ((Arrow.mapCechNerve (arr g O V hV)).app (op (SimplexCategory.mk n))) ≅
    Arrow.mk (yoneda.map (Limits.Sigma.map fun j : Fin (n + 1) → ι => g ∣_ (⨅ k, V (j k)))))
section
variable {R : Type} [CommRing R] {F : Shv R}
end
end LateralTheory.E.CechSigmaProof


