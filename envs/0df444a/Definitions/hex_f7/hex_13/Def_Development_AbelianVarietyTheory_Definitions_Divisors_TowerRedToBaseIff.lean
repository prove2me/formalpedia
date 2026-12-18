-- Prove2me | Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TowerRedToBaseIff
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_TowerRedToBaseIff
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T02:59:27.808999+00:00
-- url     : https://prove2.me/theorems/f713cfbe-38a2-5e70-aa69-72abd5b676e3
-- title:
--   Tower Red To Base Iff
-- statement:
--   Definitions and structural lemmas for Tower Red To Base Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TowerRedToBaseIff.lean

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_de.hex_fa.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_BaseChangeMapRingAct
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB)
open ReciprocityTheory.ChartRestriction.G.Out (RelAmple)
open GlobalTheory.PDiv GlobalTheory.PDivGroup
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SerreTate
abbrev IsRed {R : Type} [CommRing R] (I : Ideal R) (A₀ : Over (Sp (R ⧸ I))) [GrpObj A₀] (A : Over (Sp R))
    [GrpObj A] (φ : A₀.left ⟶ A.left) : Prop :=
  IsGrpPullback A₀ A (spMap (algebraMap R (R ⧸ I))) φ
def TowerRed {p : ℕ} {R : Type} [CommRing R] {I : Ideal R} {A₀ : Over (Sp (R ⧸ I))} [GrpObj A₀] {A : Over (Sp R)}
    [GrpObj A] (φ : A₀.left ⟶ A.left) {G : PDivGroup p R} {G₀ : PDivGroup p (R ⧸ I)}
    (s : SemiHom (algebraMap R (R ⧸ I)) G₀ G) (t : G.TorsionTower A) (t₀ : G₀.TorsionTower A₀) : Prop :=
  ∀ n, spMap (s.app n).toRingHom ≫ (t.y n).left = (t₀.y n).left ≫ φ
def HomLift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (I : Ideal R), IsNilpotent (p : R) → IsNilpotent I →
    ∀ (A B : Over (Sp R)) [GrpObj A] [GrpObj B] (A₀ B₀ : Over (Sp (R ⧸ I))) [GrpObj A₀] [GrpObj B₀]
      (φA : A₀.left ⟶ A.left) (φB : B₀.left ⟶ B.left), IsAbelianScheme A → IsAbelianScheme B →
      IsRed I A₀ A φA → IsRed I B₀ B φB →
    ∀ (G H : PDivGroup p R) (G₀ H₀ : PDivGroup p (R ⧸ I)) (tA : G.TorsionTower A) (tB : H.TorsionTower B)
      (tA₀ : G₀.TorsionTower A₀) (tB₀ : H₀.TorsionTower B₀) (sG : SemiHom (algebraMap R (R ⧸ I)) G₀ G)
      (sH : SemiHom (algebraMap R (R ⧸ I)) H₀ H), TowerRed φA sG tA tA₀ → TowerRed φB sH tB tB₀ →
    ∀ (f₀ : A₀ ⟶ B₀) [IsMonHom f₀] (g : G ⟶ H),
      (∀ n a, sG.app n (g.app n a) = (tA₀.map tB₀ f₀).app n (sH.app n a)) →
      ∃! f : A ⟶ B, ∃ _ : IsMonHom f, φA ≫ f.left = f₀.left ≫ φB ∧ tA.map tB f = g
def LiftAny : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (I : Ideal R), IsNilpotent (p : R) → IsNilpotent I →
    ∀ (A₀ : Over (Sp (R ⧸ I))) [GrpObj A₀], IsAbelianScheme A₀ →
    ∀ (G₀ : PDivGroup p (R ⧸ I)) (t₀ : G₀.TorsionTower A₀) (G : PDivGroup p R)
      (s : SemiHom (algebraMap R (R ⧸ I)) G₀ G), IsIso s.lift →
      ∃ (A : Over (Sp R)) (_ : GrpObj A) (φ : A₀.left ⟶ A.left) (t : G.TorsionTower A),
        IsAbelianScheme A ∧ IsRed I A₀ A φ ∧ TowerRed φ s t t₀ ∧
          ∀ d : ℕ, SmoothOfRelativeDimension d A₀.hom → SmoothOfRelativeDimension d A.hom
def Lift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (I : Ideal R), IsNilpotent (p : R) → IsNilpotent I →
    ∀ (A₀ : Over (Sp (R ⧸ I))) [GrpObj A₀], IsAbelianScheme A₀ →
    ∀ (A' : Over (Sp R)) [GrpObj A'] (φ' : A₀.left ⟶ A'.left) (L' : LB A'.left),
      IsAbelianScheme A' → IsRed I A₀ A' φ' → L'.IsLB → RelAmple A' L' →
    ∀ (G₀ : PDivGroup p (R ⧸ I)) (t₀ : G₀.TorsionTower A₀) (G : PDivGroup p R)
      (s : SemiHom (algebraMap R (R ⧸ I)) G₀ G), IsIso s.lift →
      ∃ (A : Over (Sp R)) (_ : GrpObj A) (φ : A₀.left ⟶ A.left) (t : G.TorsionTower A) (L : LB A.left),
        IsAbelianScheme A ∧ IsRed I A₀ A φ ∧ TowerRed φ s t t₀ ∧ L.IsLB ∧ RelAmple A L ∧
          ∀ d : ℕ, SmoothOfRelativeDimension d A₀.hom → SmoothOfRelativeDimension d A.hom
def SerreTate : Prop := HomLift ∧ Lift
def LiftAmple : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (I : Ideal R), IsNilpotent (p : R) → IsNilpotent I →
    ∀ (A : Over (Sp R)) [GrpObj A] (A₀ : Over (Sp (R ⧸ I))) [GrpObj A₀] (φ : A₀.left ⟶ A.left),
      IsAbelianScheme A → IsRed I A₀ A φ →
    ∀ L₀ : LB A₀.left, L₀.IsLB → RelAmple A₀ L₀ → ∃ L : LB A.left, L.IsLB ∧ RelAmple A L
def LiftProj : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (I : Ideal R), IsNilpotent (p : R) → IsNilpotent I →
    ∀ (A₀ : Over (Sp (R ⧸ I))) [GrpObj A₀] (L₀ : LB A₀.left), IsAbelianScheme A₀ → L₀.IsLB → RelAmple A₀ L₀ →
    ∀ (G₀ : PDivGroup p (R ⧸ I)) (t₀ : G₀.TorsionTower A₀) (G : PDivGroup p R)
      (s : SemiHom (algebraMap R (R ⧸ I)) G₀ G), IsIso s.lift →
      ∃ (A : Over (Sp R)) (_ : GrpObj A) (φ : A₀.left ⟶ A.left) (t : G.TorsionTower A) (L : LB A.left),
        IsAbelianScheme A ∧ IsRed I A₀ A φ ∧ TowerRed φ s t t₀ ∧ L.IsLB ∧ RelAmple A L
section Relation
variable {p : ℕ} {R : Type} [CommRing R] {I : Ideal R}
variable [Fact p.Prime]
end Relation
section Inhabitant
open GlobalTheory.SerreTateDef (Zmod4 elliptic_hyps)
example : SerreTate ↔ HomLift ∧ Lift := Iff.rfl
end Inhabitant
end GlobalTheory.SerreTate


