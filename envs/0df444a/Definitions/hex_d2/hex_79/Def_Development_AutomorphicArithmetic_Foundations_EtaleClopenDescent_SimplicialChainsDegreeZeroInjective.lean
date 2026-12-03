-- Prove2me | Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_SimplicialChainsDegreeZeroInjective
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_SimplicialChainsDegreeZeroInjective
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:17.648092+00:00
-- url     : https://prove2.me/theorems/d2792ec0-1c1e-58c5-83fc-1ee250b84d4d
-- title:
--   Simplicial Chains Degree Zero Injective
-- statement:
--   Definitions and structural lemmas for Simplicial Chains Degree Zero Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/SimplicialChainsDegreeZeroInjective.lean

import Mathlib
import Definitions.hex_4d.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_FiltrationLevelBase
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
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
namespace UpperTheory.Cb.ConeApexLifts
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
def top (K : CochainComplex C ℤ) (k : ℤ) (hK : IsZero (K.X (k + 1))) :
    (singleFunctor C k).obj (K.X k) ⟶ K :=
  HomologicalComplex.mkHomFromSingle (𝟙 _) (fun j hj => by
    obtain rfl : j = k + 1 := by simpa using hj.symm
    exact hK.eq_of_tgt _ _)
lemma top_f (K : CochainComplex C ℤ) (k : ℤ) (hK : IsZero (K.X (k + 1))) :
    (top K k hK).f k = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k (K.X k)).hom := by
  simp only [top, HomologicalComplex.mkHomFromSingle_f, Category.comp_id]
  rfl
lemma top_comm {K L : CochainComplex C ℤ} (φ : K ⟶ L) (k : ℤ) (hK : IsZero (K.X (k + 1)))
    (hL : IsZero (L.X (k + 1))) :
    (singleFunctor C k).map (φ.f k) ≫ top L k hL = top K k hK ≫ φ := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, top_f, top_f]
  change ((HomologicalComplex.single C (ComplexShape.up ℤ) k).map (φ.f k)).f k ≫ _ = _
  simp only [HomologicalComplex.single_map_f_self, Category.assoc, Iso.cancel_iso_hom_left]
  simp
  rfl
def coneTop {K L : CochainComplex C ℤ} (φ : K ⟶ L) (k : ℤ) (hK : IsZero (K.X (k + 1)))
    (hL : IsZero (L.X (k + 1))) :
    mappingCone ((singleFunctor C k).map (φ.f k)) ⟶ mappingCone φ :=
  mappingCone.map _ _ (top K k hK) (top L k hL) (top_comm φ k hK hL)
section Host
open AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC LateralTheory.E.DiscLvlPf
variable (R : Type) [CommRing R]
def lvl {Z : PSh} {X : Spc} (a : disc.obj Z ⟶ X) : (free R).obj Z ⟶ ((chains R).obj X).X 0 :=
  (e0d R Z).inv ≫ ((chains R).map a).f 0
end Host
end UpperTheory.Cb.ConeApexLifts


