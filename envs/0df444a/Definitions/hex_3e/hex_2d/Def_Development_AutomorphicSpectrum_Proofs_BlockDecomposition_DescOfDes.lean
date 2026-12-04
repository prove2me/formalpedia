-- Prove2me | Definitions.hex_3e.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DescOfDes
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DescOfDes
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:08:36.53178+00:00
-- url     : https://prove2.me/theorems/3e2d003b-14d9-53f8-958d-ef4d4d5570be
-- title:
--   Desc Of Des
-- statement:
--   Definitions and structural lemmas for Desc Of Des, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DescOfDes.lean

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_42.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementProperties
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
universe w v u t
noncomputable section
namespace GlobalTheory.CompanionTheory.DescTest
section Generic
variable {𝓐 : Type u} [Category.{v} 𝓐] (W : ObjectProperty 𝓐) (P : 𝓐 ⥤ Type t)
def jG : (W.ι ⋙ P).Elements ⥤ P.Elements where
  obj T := ⟨T.1.obj, T.2⟩
  map f := ⟨f.1.hom, f.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl
def toPts (T : P.Elements) : StructuredArrow T (jG W P) ⥤ (pts W.ι T.1).Elements where
  obj x := ⟨x.right.1, x.hom.1⟩
  map {x x'} f := ⟨f.right.1, congrArg Subtype.val (StructuredArrow.w f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl
instance (T : P.Elements) : (toPts W P T).Faithful :=
  ⟨fun {x x'} {f g} h => StructuredArrow.hom_ext _ _ (Subtype.ext
    (congrArg (fun z : (toPts W P T).obj x ⟶ (toPts W P T).obj x' => z.1) h))⟩
instance (T : P.Elements) : (toPts W P T).Full :=
  ⟨fun {x x'} g => by
    have hw : x.hom.1 ≫ g.1.hom = x'.hom.1 := g.2
    have a : P.map x.hom.1 T.2 = x.right.2 := x.hom.2
    have a' : P.map x'.hom.1 T.2 = x'.right.2 := x'.hom.2
    have h2 : P.map g.1.hom x.right.2 = x'.right.2 := by
      rw [← a, ← a', ← hw, Functor.map_comp_apply]
      rfl
    refine ⟨StructuredArrow.homMk ⟨g.1, h2⟩ (Subtype.ext hw), rfl⟩⟩
def ptOf (T : P.Elements) (e : (pts W.ι T.1).Elements) : (W.ι ⋙ P).Elements := ⟨e.1, P.map e.2 T.2⟩
instance (T : P.Elements) : (toPts W P T).EssSurj :=
  ⟨fun e => ⟨StructuredArrow.mk (Y := ptOf W P T e) ⟨e.2, rfl⟩, ⟨Iso.refl _⟩⟩⟩
instance (T : P.Elements) : (toPts W P T).IsEquivalence := { }
variable {R : Type} [CommRing R] (Ff : 𝓐 ⥤ ModuleCat.{w} R) (Gf : P.Elements ⥤ ModuleCat.{w} R)
  (θ : ∀ T : P.Elements, Ff.obj T.1 ≃ₗ[R] Gf.obj T)
  (hθ : ∀ {T T' : P.Elements} (f : T ⟶ T') (x : Ff.obj T.1),
    θ T' ((Ff.map f.1).hom x) = (Gf.map f).hom (θ T x))
def mor (T : P.Elements) :
    Mor (elF (pts W.ι T.1) (W.ι ⋙ Ff)) (StructuredArrow.proj T (jG W P) ⋙ jG W P ⋙ Gf) (RingHom.id R) where
  G := toPts W P T
  τ x := (θ ((jG W P).obj x.right)).toLinearMap
  nat {x x'} φ y := hθ ((jG W P).map φ.right) y
end Generic
section Steps
variable {𝓐 : Type u} [Category.{v} 𝓐] (W : ObjectProperty 𝓐) (P : 𝓐 ⥤ Type t)
  {b : Base} {L : b.Fun} {Λ : Type} [CommRing Λ] (c : Λ →+* b.R)
  (gG : P.Elements ⥤ Thick L) (Ff : 𝓐 ⥤ ModuleCat.{0} Λ)
  (ρ : ℕ → ℕ) (hρ : Slow ρ) (μ : Λ) (hμ : c μ ∈ b.I) (r : ℕ)
  (v : ∀ T : P.Elements, Ff.obj T.1 → (gG.obj T).B)
  (v_add : ∀ T x y, v T (x + y) = v T x + v T y)
  (v_smul : ∀ T (a : Λ) x, v T (a • x) = (gG.obj T).i (c a) * v T x)
  (v_inj : ∀ T, Function.Injective (v T))
  (v_mem : ∀ T (y : (gG.obj T).B), y ∈ (gG.obj T).pdPow (ρ r) ↔ ∃ x, v T x = y)
def stepLin (T : P.Elements) :
    Ff.obj T.1 →ₗ[Λ] (((pdFlt L c ρ hρ μ hμ).comap gG).S r).fn.obj T where
  toFun x := (⟨v T x, (v_mem T _).2 ⟨x, rfl⟩⟩ : (((pdFlt L c ρ hρ μ hμ).comap gG).S r).S T)
  map_add' x y := Subtype.ext (v_add T x y)
  map_smul' a x := Subtype.ext (v_smul T a x)
def stepEquiv (T : P.Elements) :
    Ff.obj T.1 ≃ₗ[Λ] (((pdFlt L c ρ hρ μ hμ).comap gG).S r).fn.obj T :=
  LinearEquiv.ofBijective (stepLin P c gG Ff ρ hρ μ hμ r v v_add v_smul v_mem T)
    ⟨fun x y h => v_inj T (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := (v_mem T _).1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩
end Steps
section Concrete
variable {l : ℕ} [Fact l.Prime]
def fv {A : PAlg l} {n m : ℕ} (x : (FilF l n m).obj A) : A.Acr n := (show (FilS l n m).S A from x).1
def fmk {A : PAlg l} {n m : ℕ} (y : A.Acr n) (h : y ∈ A.Fil n m) : (FilF l n m).obj A :=
  (⟨y, (Submodule.restrictScalars_mem (Acris l) (A.Fil n m) y).2 h⟩ : (FilS l n m).S A)
end Concrete
section Main
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l)
end Main
end GlobalTheory.CompanionTheory.DescTest


