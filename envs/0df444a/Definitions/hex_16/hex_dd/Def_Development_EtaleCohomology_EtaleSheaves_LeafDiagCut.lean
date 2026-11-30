-- Prove2me | Definitions.hex_16.hex_dd.Def_Development_EtaleCohomology_EtaleSheaves_LeafDiagCut
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafDiagCut
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:30:51.927287+00:00
-- url     : https://prove2.me/theorems/16dd1823-37e5-5935-adf9-3968c3047897
-- title:
--   Leaf Diag Cut
-- statement:
--   Definitions and structural lemmas for Leaf Diag Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDiagCut.lean

import Definitions.hex_ad.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_CupUnitChernKummerLaws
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.E.LeafDiagCut
def LeafConeExact : Prop := ∀ (R : Type) [CommRing R] {K L : Cx R} (φ : K ⟶ L) (F : Shv R) (n : ℤ) (x : HK R L F n),
  HK.pull R φ F n x = 0 ↔ ∃ r : HK R (mappingCone φ) F n, HK.pull R (mappingCone.inr φ) F n r = x
def LeafThomRel : Prop := E8.Base → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) →
  ∀ {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (d : ℕ) [SmoothOfRelativeDimension d p]
  (W : (pullback p p).Opens), (W : Set ↥(pullback p p)) = (Set.range (pullback.diagonal p))ᶜ →
  ∃ θ : Hrel (ZMod q) (sch.map W.ι) (tw q d) (2 * d),
    ∀ (x : Spec (CommRingCat.of k) ⟶ X) (hx : x ≫ p = 𝟙 _) (U : X.Opens), (U : Set X) = (Set.range x)ᶜ →
      ∃ (g : U.toScheme ⟶ W.toScheme) (hg : g ≫ W.ι = U.ι ≫ pullback.lift (p ≫ x) (𝟙 X) (by simp [hx])),
        ∀ r : Hrel (ZMod q) (sch.map U.ι) (tw q d) (2 * d), ∃ m : ℤ, r = m • HK.pull (ZMod q)
          (mappingCone.map ((chains _).map (sch.map U.ι)) ((chains _).map (sch.map W.ι)) ((chains _).map (sch.map g))
            ((chains _).map (sch.map (pullback.lift (p ≫ x) (𝟙 X) (by simp [hx]))))
            (by rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hg]))
          (tw q d) (2 * d) θ
end LateralTheory.E.LeafDiagCut


