-- Prove2me | solution 1 for GlobalTheory.T.pull_eq_of_nat_trans
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:39:58.06348+00:00
-- url     : https://prove2.me/submissions/0766c698-f281-4c62-bd2c-d3d4ba892f84

import Mathlib
import Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_da.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTransStatement
import Theorems.hex_79.hex_3b.Thm_GlobalTheory_CompanionTheory_CatPrism_hd_eq
import Theorems.hex_f4.hex_32.Thm_GlobalTheory_CompanionTheory_CatPrism_htpy_spec_zero
import Theorems.hex_1e.hex_65.Thm_GlobalTheory_CompanionTheory_CatPrism_htpy_zero
import Theorems.hex_3b.hex_4e.Thm_GlobalTheory_CompanionTheory_CatPrism_pa_skip
import Theorems.hex_e7.hex_59.Thm_GlobalTheory_CompanionTheory_CatPrism_prism_cancel
import Theorems.hex_ce.hex_c4.Thm_GlobalTheory_CompanionTheory_CatPrism_pt_skip
import Theorems.hex_db.hex_8c.Thm_GlobalTheory_CompanionTheory_CatPrism_val_congr
import Theorems.hex_6d.hex_6e.Thm_GlobalTheory_CompanionTheory_CatPrism_val_face
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison
open GlobalTheory.CatH (face toLast)
universe w w' v u v' u'
namespace GlobalTheory.CompanionTheory.CatPrism
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
variable {n p : ℕ}
variable (m₂ : CH.Mor F F' σ) {G₁ : C' ⥤ C} (α : G₁ ⟶ m₂.G)
section Prism
end Prism
end GlobalTheory.CompanionTheory.CatPrism
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison
open GlobalTheory.CatH (face toLast)
universe w w' v u v' u'
namespace GlobalTheory.CompanionTheory.CatPrism
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
variable {n p : ℕ}
variable (m₂ : CH.Mor F F' σ) {G₁ : C' ⥤ C} (α : G₁ ⟶ m₂.G)
section Prism
end Prism
end GlobalTheory.CompanionTheory.CatPrism
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison
open GlobalTheory.CatH (face toLast)
universe w w' v u v' u'
namespace GlobalTheory.CompanionTheory.CatPrism
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
variable {n p : ℕ}
variable (m₂ : CH.Mor F F' σ) {G₁ : C' ⥤ C} (α : G₁ ⟶ m₂.G)
section Prism
end Prism
end GlobalTheory.CompanionTheory.CatPrism
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison
open GlobalTheory.CatH (face toLast)
universe w w' v u v' u'
namespace GlobalTheory.CompanionTheory.CatPrism
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
variable {n p : ℕ}
variable (m₂ : CH.Mor F F' σ) {G₁ : C' ⥤ C} (α : G₁ ⟶ m₂.G)
theorem dh_eq (s : ComposableArrows C' (n + 1)) (f : CH.Cn F (n + 1)) :
    CH.d F' n (htpy m₂ α n f) s = ∑ j : Fin (n + 2), ∑ l : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • (-1 : ℤ) ^ (l : ℕ) •
      val m₂ α s f (pa_mono l) ((sa_mono j).comp (pt_mono l)) := by
  change ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • (F'.map (toLast j s)).hom
    (∑ l : Fin (n + 1), (-1 : ℤ) ^ (l : ℕ) • val m₂ α (face j s) f (pa_mono l) (pt_mono l)) = _
  simp only [map_sum, map_zsmul, val_face, Finset.smul_sum]
end GlobalTheory.CompanionTheory.CatPrism
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison
open GlobalTheory.CatH (face toLast)
universe w w' v u v' u'
namespace GlobalTheory.CompanionTheory.CatPrism
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
variable {n p : ℕ}
variable (m₂ : CH.Mor F F' σ) {G₁ : C' ⥤ C} (α : G₁ ⟶ m₂.G)
theorem htpy_spec (m₁ : CH.Mor F F' σ) (α : m₁.G ⟶ m₂.G)
    (hτ : ∀ (T : C') (x : F.obj (m₁.G.obj T)), m₂.τ T ((F.map (α.app T)).hom x) = m₁.τ T x)
    (f : CH.Cn F (n + 1)) :
    htpy m₂ α (n + 1) (CH.d F (n + 1) f) + CH.d F' n (htpy m₂ α n f) = m₂.pullC (n + 1) f - m₁.pullC (n + 1) f := by
  funext s
  change htpy m₂ α (n + 1) (CH.d F (n + 1) f) s + CH.d F' n (htpy m₂ α n f) s = m₂.pullC (n + 1) f s - m₁.pullC (n + 1) f s
  rw [hd_eq m₂ m₁ α hτ, dh_eq]
  exact (add_assoc _ _ _).trans ((congrArg _ (prism_cancel n (fun i l => xv m₂ α s f i (skip i l))
    (fun j l => val m₂ α s f (pa_mono l) ((sa_mono j).comp (pt_mono l)))
    (fun i l => val_congr m₂ α s f _ _ _ _ (pa_skip i l) (pt_skip i l)))).trans (add_zero _))
end GlobalTheory.CompanionTheory.CatPrism
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison
open GlobalTheory.CatH (face toLast)
universe w w' v u v' u'
namespace GlobalTheory.CompanionTheory.CatPrism
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
variable {n p : ℕ}
variable (m₂ : CH.Mor F F' σ) {G₁ : C' ⥤ C} (α : G₁ ⟶ m₂.G)
theorem pull_eq_of_natTrans (m₁ : CH.Mor F F' σ) (α : m₁.G ⟶ m₂.G)
    (hτ : ∀ (T : C') (x : F.obj (m₁.G.obj T)), m₂.τ T ((F.map (α.app T)).hom x) = m₁.τ T x) (j : ℕ) :
    m₁.pull j = m₂.pull j := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (m₁.hom.mapZ j z) = Submodule.Quotient.mk (m₂.hom.mapZ j z)
  rw [Submodule.Quotient.eq]
  change m₁.pullC j z.1 - m₂.pullC j z.1 ∈ (CH.cx F').B j
  have hz : CH.d F j z.1 = 0 := z.2
  cases j with
  | zero =>
    have h := htpy_spec_zero m₂ m₁ α hτ z.1
    rw [hz, htpy_zero] at h
    have h' : m₁.pullC 0 z.1 - m₂.pullC 0 z.1 = 0 := by
      rw [← neg_sub, ← h, neg_zero]
    rw [h']
    exact Submodule.zero_mem _
  | succ n =>
    have h := htpy_spec m₂ m₁ α hτ z.1
    rw [hz, htpy_zero, zero_add] at h
    refine ⟨-htpy m₂ α n z.1, ?_⟩
    change CH.d F' n (-htpy m₂ α n z.1) = _
    rw [map_neg, h, neg_sub]
end GlobalTheory.CompanionTheory.CatPrism
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison
open GlobalTheory.CatH (face toLast)
universe w w' v u v' u'
namespace GlobalTheory.CompanionTheory.CatPrism
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
variable {n p : ℕ}
variable (m₂ : CH.Mor F F' σ) {G₁ : C' ⥤ C} (α : G₁ ⟶ m₂.G)
theorem pull_eq_target : ∀ (R : Type) [CommRing R] (C C' : Type 1) [Category.{0} C] [Category.{0} C'] (F : C ⥤ ModuleCat.{0} R) (F' : C' ⥤ ModuleCat.{0} R) (m₁ m₂ : CH.Mor F F' (RingHom.id R)) (α : m₁.G ⟶ m₂.G), (∀ (T : C') (x : F.obj (m₁.G.obj T)), m₂.τ T ((F.map (α.app T)).hom x) = m₁.τ T x) → ∀ j, m₁.pull j = m₂.pull j :=
  fun _ _ _ _ _ _ _ _ m₁ m₂ α h j => pull_eq_of_natTrans m₂ m₁ α h j
end GlobalTheory.CompanionTheory.CatPrism
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
set_option maxHeartbeats 1000000
theorem solution : ∀ (R : Type) [CommRing R] (C C' : Type 1) [Category.{0} C] [Category.{0} C'] (F : C ⥤ ModuleCat.{0} R) (F' : C' ⥤ ModuleCat.{0} R) (m₁ m₂ : CH.Mor F F' (RingHom.id R)) (α : m₁.G ⟶ m₂.G), (∀ (T : C') (x : F.obj (m₁.G.obj T)), m₂.τ T ((F.map (α.app T)).hom x) = m₁.τ T x) → ∀ j, m₁.pull j = m₂.pull j := by
  first | exact @GlobalTheory.CompanionTheory.CatPrism.pull_eq_target | exact GlobalTheory.CompanionTheory.CatPrism.pull_eq_target | (intros; apply GlobalTheory.CompanionTheory.CatPrism.pull_eq_target <;> assumption)
