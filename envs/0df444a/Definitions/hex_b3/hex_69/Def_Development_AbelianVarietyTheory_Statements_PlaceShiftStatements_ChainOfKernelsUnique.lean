-- Prove2me | Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
-- name    : Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:18:01.917265+00:00
-- url     : https://prove2.me/theorems/b36946d9-fafc-58dc-b1d5-0bc45efba946
-- title:
--   Chain Of Kernels Unique
-- statement:
--   Definitions and structural lemmas for Chain Of Kernels Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/ChainOfKernelsUnique.lean

import Mathlib
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CompEqOneIffPush
import Definitions.hex_a2.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Subsingleton
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.IwLevel
def QuotGlobal : Prop :=
  ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (A : Over S) [GrpObj A] (H : Over S) [GrpObj H] (i : H ⟶ A),
    IsAbelianScheme A → IsMonHom i → Mono i → IsFinite H.hom → Flat H.hom →
    ∃ (B : Over S) (_ : GrpObj B) (q : A ⟶ B), IsAbelianScheme B ∧ IsMonHom q ∧ IsFinite q.left ∧
      Flat q.left ∧ Surjective q.left ∧ IsPullback ((fst H A ≫ i) * snd H A) (snd H A) q q
def IsStable {S : Scheme.{0}} {O : Type} [Ring O] {A K : Over S} [GrpObj A] (ρ : RingAct A O) (i : K ⟶ A) : Prop :=
  ∀ a : O, ∃ g : K ⟶ K, g ≫ i = i ≫ ρ.act a
def InSub {S : Scheme.{0}} {A K T : Over S} (i : K ⟶ A) (x : T ⟶ A) : Prop :=
  ∃ y : T ⟶ K, y ≫ i = x
def ChainOfKernels : Prop :=
  ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (O : Type) [Ring O] (A : Over S) [GrpObj A] [IsCommMonObj A]
    (ρ : RingAct A O) (𝔴 : Ideal O) (d n : ℕ) (K : Fin (n + 1) → Over S) (_ : ∀ j, GrpObj (K j))
    (i : ∀ j, K j ⟶ A), IsAbelianScheme A → (∀ j, IsMonHom (i j)) → (∀ j, Mono (i j)) →
    (∀ j, IsIsogDeg (toUnit (K j)) (d ^ (j : ℕ))) → (∀ j, IsStable ρ (i j)) →
    (∀ (j : Fin n) (T : Over S) (x : T ⟶ A), InSub (i j.castSucc) x → InSub (i j.succ) x) →
    (∀ (T : Over S) (x : T ⟶ A), InSub (i (Fin.last n)) x ↔ KilledBy ρ 𝔴 x) →
    ∃ C : Chain ρ 𝔴 d n, ∀ (j : Fin (n + 1)) (T : Over S) (x : T ⟶ A), x ≫ C.π j = 1 ↔ InSub (i j) x
def ChainOfKernelsUnique : Prop :=
  ∀ (S : Scheme.{0}) (O : Type) [Ring O] (A : Over S) [GrpObj A] [IsCommMonObj A] (ρ : RingAct A O)
    (𝔴 : Ideal O) (d n : ℕ) (C C' : Chain ρ 𝔴 d n),
    (∀ (j : Fin (n + 1)) (T : Over S) (x : T ⟶ A), x ≫ C.π j = 1 ↔ x ≫ C'.π j = 1) →
    Nonempty (ChainMap C' C (𝟙 S) (𝟙 A.left))
def KernelsOfChain : Prop :=
  ∀ (S : Scheme.{0}) (O : Type) [Ring O] (A : Over S) [GrpObj A] [IsCommMonObj A] (ρ : RingAct A O)
    (𝔴 : Ideal O) (d n : ℕ) (C : Chain ρ 𝔴 d n) (j : Fin (n + 1)),
    ∃ (K : Over S) (_ : GrpObj K) (i : K ⟶ A), IsMonHom i ∧ Mono i ∧ IsIsogDeg (toUnit K) (d ^ (j : ℕ)) ∧
      IsStable ρ i ∧ ∀ (T : Over S) (x : T ⟶ A), x ≫ C.π j = 1 ↔ InSub i x
def ChainFunctorRep : Prop :=
  ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (O : Type) [Ring O] (A : Over S) [GrpObj A] [IsCommMonObj A]
    (ρ : RingAct A O) (𝔴 : Ideal O) (d n : ℕ) (K : Over S) (_ : GrpObj K) (i : K ⟶ A), IsAbelianScheme A →
    IsMonHom i → Mono i → IsIsogDeg (toUnit K) (d ^ n) →
    (∀ (T : Over S) (x : T ⟶ A), InSub i x ↔ KilledBy ρ 𝔴 x) →
    ∃ (Y : Scheme.{0}) (g : Y ⟶ S) (C : Chain (actPull ρ g) 𝔴 d n), IsProper g ∧
      ∀ (T : Scheme.{0}) (t : T ⟶ S) (C' : Chain (actPull ρ t) 𝔴 d n),
        ∃! f : T ⟶ Y, f ≫ g = t ∧ ∃ u : ((Over.pullback t).obj A).left ⟶ ((Over.pullback g).obj A).left,
          u ≫ pullback.fst A.hom g = pullback.fst A.hom t ∧ Nonempty (ChainMap C' C f u)
end GlobalTheory.IwLevel


