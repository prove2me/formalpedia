-- Prove2me | Definitions.hex_18.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_TransferCocycles_TransferCocycle
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_TransferCocycles_TransferCocycle
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:37:54.619331+00:00
-- url     : https://prove2.me/theorems/189406b4-ee91-5e07-9893-9cacc566cb4a
-- title:
--   Transfer Cocycle
-- statement:
--   Definitions and structural lemmas for Transfer Cocycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/TransferCocycles/TransferCocycle.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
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
open scoped TensorProduct
namespace PositivityTheory.AutomorphicGaloisHodgeTate.Tr
section Transfer
variable (R : Type) [CommRing R]
def IsTransferC {Z X : Scheme.{0}} (f : Z ⟶ X) (t : (free R).obj (yoneda.obj X) ⟶ (free R).obj (yoneda.obj Z)) : Prop :=
  ∀ (S : Scheme.{0}) (x : S ⟶ X) (m : ℕ) (s : Fin m → (S ⟶ Z)) (hs : ∀ j, s j ≫ f = x),
    IsIso (Sigma.desc (fun j => pullback.lift (s j) (𝟙 S) (by rw [hs j, Category.id_comp])) :
      ∐ (fun _ : Fin m => S) ⟶ pullback f x) →
    (free R).map (yoneda.map x) ≫ t = ∑ j, (free R).map (yoneda.map (s j))
def transferSimp {Z X : Scheme.{0}} (t : (free R).obj (yoneda.obj X) ⟶ (free R).obj (yoneda.obj Z)) :
    ((SimplicialObject.whiskering _ _).obj (free R)).obj (sch.obj X) ⟶
      ((SimplicialObject.whiskering _ _).obj (free R)).obj (sch.obj Z) where
  app _ := t
  naturality _ _ _ := by
    simp [sch]
    exact (Category.id_comp t).trans (Category.comp_id t).symm
def transferHom {Z X : Scheme.{0}} (t : (free R).obj (yoneda.obj X) ⟶ (free R).obj (yoneda.obj Z)) :
    (chains R).obj (sch.obj X) ⟶ (chains R).obj (sch.obj Z) :=
  (ComplexShape.embeddingDownNat.extendFunctor (Shv R)).map
    ((AlgebraicTopology.alternatingFaceMapComplex (Shv R)).map (transferSimp R t))
def transferCocycle {Z X : Scheme.{0}} (t : (free R).obj (yoneda.obj X) ⟶ (free R).obj (yoneda.obj Z)) :
    Cocycle ((chains R).obj (sch.obj X)) ((chains R).obj (sch.obj Z)) 0 :=
  Cocycle.ofHom (transferHom R t)
def pushH {Z X : Scheme.{0}} (t : (free R).obj (yoneda.obj X) ⟶ (free R).obj (yoneda.obj Z)) (F : Shv R) (n : ℤ) :
    H R (sch.obj Z) F n →+ H R (sch.obj X) F n :=
  HK.pre R (transferCocycle R t) F n n (by simp)
def trC {Z X : Scheme.{0}} (f : Z ⟶ X) : (free R).obj (yoneda.obj X) ⟶ (free R).obj (yoneda.obj Z) :=
  pick (IsTransferC R f)
end Transfer
def pushHt (q : ℕ) {Z X : Scheme.{0}} (f : Z ⟶ X) (n i : ℤ) : Ht q (sch.obj Z) n i →+ Ht q (sch.obj X) n i :=
  pushH (ZMod q) (trC (ZMod q) f) (tw q i) n
section Adic
variable (l : ℕ) [Fact l.Prime]
def pushFam {Z X : Scheme.{0}} (f : Z ⟶ X) (n i : ℤ) (a : Hl l (sch.obj Z) n i) : ∀ k, HtL l k (sch.obj X) n i :=
  fun k => (pushHt (l ^ k) f n i (a.1 k) : HtL l k (sch.obj X) n i)
def pushHQ {Z X : Scheme.{0}} (f : Z ⟶ X) (n i : ℤ) : HQ l (sch.obj Z) n i →ₗ[ℚ_[l]] HQ l (sch.obj X) n i :=
  pick fun L => ∀ (a : Hl l (sch.obj Z) n i) (h : pushFam l f n i a ∈ HlSub l (sch.obj X) n i),
    L ((1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] a) = (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (⟨pushFam l f n i a, h⟩ : Hl l (sch.obj X) n i)
section Geom
variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] {Z X : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of k)} {p' : Z ⟶ Spec (CommRingCat.of k)}
def pushGeom (f : Z ⟶ X) (hf : f ≫ p = p') (n i : ℤ) :
    HQ l (sch.obj (GlobalTheory.Et.geom Ω p')) n i →ₗ[ℚ_[l]] HQ l (sch.obj (GlobalTheory.Et.geom Ω p)) n i :=
  pushHQ l (GlobalTheory.Et.geomMap Ω p' f hf) n i
def pullGeom (f : Z ⟶ X) (hf : f ≫ p = p') (n i : ℤ) :
    HQ l (sch.obj (GlobalTheory.Et.geom Ω p)) n i →ₗ[ℚ_[l]] HQ l (sch.obj (GlobalTheory.Et.geom Ω p')) n i :=
  pullHQ l (sch.map (GlobalTheory.Et.geomMap Ω p' f hf)) n i
end Geom
end Adic
end PositivityTheory.AutomorphicGaloisHodgeTate.Tr
end


