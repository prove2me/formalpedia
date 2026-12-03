-- Prove2me | Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:09:36.14014+00:00
-- url     : https://prove2.me/theorems/721933cb-36fe-5327-a5b1-3984cbab75e7
-- title:
--   FCech Loc
-- statement:
--   Definitions and structural lemmas for FCech Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
namespace CrystallineSemistableComparison.B
section CechLoc
variable {R : Type} [CommRing R] {A : Type} [CommRing A]
def clAct {D : Type u} [Category.{v} D] (H : D ⥤ ModuleCat.{w} R) (ρ : ∀ X, A →+* Module.End R (H.obj X)) (p : ℕ) :
    A →+* Module.End R (Cn H p) where
  toFun a := LinearMap.pi fun s => (ρ _ a) ∘ₗ LinearMap.proj s
  map_one' := LinearMap.ext fun f => funext fun s => by simp
  map_mul' a b := LinearMap.ext fun f => funext fun s => by simp [Module.End.mul_apply]
  map_zero' := LinearMap.ext fun f => funext fun s => by simp
  map_add' a b := LinearMap.ext fun f => funext fun s => by simp
instance cl_finite {m p : ℕ} : Finite (ComposableArrows {S : Finset (Fin m) // S.Nonempty} p) :=
  Finite.of_injective (fun s : ComposableArrows {S : Finset (Fin m) // S.Nonempty} p => s.obj)
    (fun s t (h : s.obj = t.obj) => CategoryTheory.Functor.ext (fun x => congrFun h x)
    (fun _ _ _ => Subsingleton.elim _ _))
end CechLoc
end CrystallineSemistableComparison.B
namespace CrystallineSemistableComparison.B
section CechLoc2
variable {R : Type} [CommRing R] {A : Type} [CommRing A]
abbrev NE (m : ℕ) := {S : Finset (Fin m) // S.Nonempty}
abbrev Kin (m : ℕ) (k : Fin m) := {S : Finset (Fin m) // k ∈ S}
def ins {m : ℕ} (k : Fin m) (S : NE m) : NE m := ⟨insert k S.1, Finset.insert_nonempty _ _⟩
def sng {m : ℕ} (k : Fin m) : NE m := ⟨{k}, Finset.singleton_nonempty k⟩
def leIns {m : ℕ} (k : Fin m) (S : NE m) : S ⟶ ins k S := homOfLE (Finset.subset_insert k S.1)
def sngLe {m : ℕ} (k : Fin m) (S : NE m) : sng k ⟶ ins k S :=
  homOfLE (Finset.singleton_subset_iff.2 (Finset.mem_insert_self k S.1))
theorem cl_gc {m : ℕ} (k : Fin m) :
    GaloisConnection (fun S : NE m => (⟨insert k S.1, Finset.mem_insert_self _ _⟩ : Kin m k))
      (fun T : Kin m k => (⟨T.1, ⟨k, T.2⟩⟩ : NE m)) := fun S T => by
  show insert k S.1 ⊆ T.1 ↔ S.1 ⊆ T.1
  rw [Finset.insert_subset_iff]
  exact and_iff_right T.2
def clL {m : ℕ} (k : Fin m) : NE m ⥤ Kin m k := (cl_gc k).monotone_l.functor
def clU {m : ℕ} (k : Fin m) : Kin m k ⥤ NE m := (cl_gc k).monotone_u.functor
def clInit {m : ℕ} (k : Fin m) : Limits.IsInitial (⟨{k}, Finset.mem_singleton_self k⟩ : Kin m k) :=
  Limits.IsInitial.ofUniqueHom (fun T => homOfLE (Finset.singleton_subset_iff.2 T.2)) (fun _ _ => Subsingleton.elim _ _)
variable {m : ℕ} (G : NE m ⥤ ModuleCat.{w} R)
def clNat (k : Fin m) : G ⟶ clL k ⋙ clU k ⋙ G where
  app S := G.map (leIns k S)
  naturality S S' h := by
    simp only [Functor.comp_map]
    rw [← G.map_comp, ← G.map_comp]
    exact congrArg G.map (Subsingleton.elim _ _)
def clα (k : Fin m) (p : ℕ) : Cn G p →ₗ[R] Cn (clL k ⋙ clU k ⋙ G) p := (Mor.ofNatTrans (clNat G k)).hom.f p
structure ClD (M : Type w') [AddCommGroup M] [Module R M] (A : Type) [CommRing A] where
  ε : ∀ S, M →ₗ[R] G.obj S
  hε : ∀ S S' (h : S ⟶ S') x, (G.map h).hom (ε S x) = ε S' x
  f : Fin m → A
  span : Ideal.span (Set.range f) = ⊤
  ρ₀ : A →+* Module.End R M
  ρ : ∀ S, A →+* Module.End R (G.obj S)
  hρ : ∀ {S S' : NE m} (h : S ⟶ S') a x, (G.map h).hom (ρ S a x) = ρ S' a ((G.map h).hom x)
  ερ : ∀ S a x, ε S (ρ₀ a x) = ρ S a (ε S x)
  unit : ∀ S : NE m, ∀ k ∈ S.1, Function.Bijective (ρ S (f k))
  surj : ∀ (S : NE m) y, ∃ (n : ℕ) (x : M), ρ S ((∏ k ∈ S.1, f k) ^ n) y = ε S x
  ker : ∀ (S : NE m) x, ε S x = 0 → ∃ n : ℕ, ρ₀ ((∏ k ∈ S.1, f k) ^ n) x = 0
variable {G} {M : Type w'} [AddCommGroup M] [Module R M]
namespace ClD
variable (D : ClD G M A)
end ClD
end CechLoc2
end CrystallineSemistableComparison.B
namespace CrystallineSemistableComparison.B
namespace ClD
variable {R : Type} [CommRing R] {A : Type} [CommRing A] {m : ℕ} {G : NE m ⥤ ModuleCat.{w} R}
  {M : Type w'} [AddCommGroup M] [Module R M] (D : ClD G M A)
end ClD
end CrystallineSemistableComparison.B
namespace CrystallineSemistableComparison.B
section CechLoc3
variable {R : Type} [CommRing R] {A : Type} [CommRing A]
def conjR {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R) {X Y : C} (h : X = Y)
    (ρ : A →+* Module.End R (F.obj Y)) : A →+* Module.End R (F.obj X) := by
  subst h; exact ρ
end CechLoc3
end CrystallineSemistableComparison.B


