-- Prove2me | Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:23:36.772173+00:00
-- url     : https://prove2.me/theorems/d049a7ce-211e-50dc-b926-90d05d78a372
-- title:
--   St Cocycle
-- statement:
--   Definitions and structural lemmas for St Cocycle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StCocycle.lean

import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
namespace GlobalTheory.CompanionTheory.GrForm
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
def wz {d j : ℕ} (u : Fin d → ∀ T : C, Φ.A.obj T) (I : Fin j → Fin d) (s : ComposableArrows C j) :
    Φ.A.obj (s.obj (Fin.last j)) :=
  ∏ k : Fin j, (Φ.A.map (s.map (homOfLE (Fin.le_last k.succ)))).hom
    (u (I k) (s.obj k.succ) -
      (Φ.A.map (s.map (homOfLE (Fin.castSucc_lt_succ (i := k)).le))).hom (u (I k) (s.obj k.castSucc)))
variable {O : Type} [CommRing O] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O))
abbrev LL : (nlBase O ⊥ (dividedPowersBot O) 0).Fun := nlFun (dividedPowersBot O) 0 X q (Ideal.Quotient.mk ⊥)
abbrev GF (r : ℕ) : Thick (LL q) ⥤ ModuleCat.{0} O := sq (thFil (LL q) r) (thFil (LL q) ((r : ℤ) + 1))
abbrev SS (l s : ℕ) (W : X.Opens) : ObjectProperty (Thick (LL q)) :=
  St (γ := dividedPowersBot O) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) (TF l s) {W}
variable {q}
open Classical in

def lft (W : X.Opens) (T : Thick (LL q)) (f : Γ(X, W)) : T.B :=
  if h : InU W T then Function.surjInv Ideal.Quotient.mk_surjective (ev T h f) else 0
def IsLift (W : X.Opens) {d : ℕ} (t : Fin d → Γ(X, W)) (u : Fin d → ∀ T : Thick (LL q), T.B) : Prop :=
  ∀ i (T : Thick (LL q)) (h : InU W T), Ideal.Quotient.mk T.J (u i T) = ev T h (t i)
def Rp {W : X.Opens} (P : ObjectProperty (Thick (LL q))) {d r : ℕ} (u : Fin d → ∀ T : Thick (LL q), T.B)
    (x : Idx r d → Γ(X, W)) (c : HU (GF q r) P r) : Prop :=
  CrystallineSemistableComparison.Pb.Rep (sFil P r) (sFil P ((r : ℤ) + 1)) (fun s => ∑ I : Idx r d,
    wz (Φ := sP P) (fun i T => u i T.obj) I.1 s *
      (show (sP P).A.obj (s.obj (Fin.last r)) from lft W (s.obj (Fin.last r)).obj (x I))) c
end GlobalTheory.CompanionTheory.GrForm
noncomputable section
namespace GlobalTheory.CompanionTheory.GrForm
def StCocycle : Prop := ∀ {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}
    (hF : IsFil Φ Fil) {d j : ℕ} (u : Fin d → ∀ T : C, Φ.A.obj T)
    (hu : ∀ i {T T' : C} (φ : T ⟶ T'), u i T' - (Φ.A.map φ).hom (u i T) ∈ Φ.J.S T')
    (y : ∀ T : C, Φ.A.obj T) (hy : ∀ {T T' : C} (φ : T ⟶ T'), y T' - (Φ.A.map φ).hom (y T) ∈ Φ.J.S T')
    (I : Fin j → Fin d),
    ∃ f : CH.Cn (sq (Fil j) (Fil ((j : ℤ) + 1))) j, CH.d _ j f = 0 ∧
      ∀ s, (show sqM (Fil j) (Fil ((j : ℤ) + 1)) _ from f s).1 = Ideal.Quotient.mk _ (wz u I s * y _)
def StExists : Prop := ∀ {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} (W : X.Opens) {d : ℕ}
    (t : Fin d → Γ(X, W)) (u : Fin d → ∀ T : Thick (LL q), T.B) (hu : IsLift W t u)
    (P : ObjectProperty (Thick (LL q))) (hP : ∀ T, P T → InU W T) (r : ℕ) (x : Idx r d → Γ(X, W)),
    ∃ c, Rp (W := W) P u x c
def StAdd : Prop := ∀ {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} (W : X.Opens) {d : ℕ}
    (t : Fin d → Γ(X, W)) (u : Fin d → ∀ T : Thick (LL q), T.B) (hu : IsLift W t u)
    (P : ObjectProperty (Thick (LL q))) (hP : ∀ T, P T → InU W T) (r : ℕ) (x x' : Idx r d → Γ(X, W))
    (c c' : HU (GF q r) P r), Rp (W := W) P u x c → Rp (W := W) P u x' c' →
      Rp (W := W) P u (x + x') (c + c') ∧ Rp (W := W) P u (-x) (-c)
def StSmul : Prop := ∀ {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} (W : X.Opens) {d : ℕ}
    (t : Fin d → Γ(X, W)) (u : Fin d → ∀ T : Thick (LL q), T.B) (hu : IsLift W t u)
    (P : ObjectProperty (Thick (LL q))) (hP : ∀ T, P T → InU W T) (r : ℕ) (x : Idx r d → Γ(X, W))
    (c : HU (GF q r) P r) (a : O), Rp (W := W) P u x c → Rp (W := W) P u (fun I => strV q W a * x I) (a • c)
def StRes : Prop := ∀ {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} (W W' : X.Opens) (hW : W' ≤ W)
    {d : ℕ} (t : Fin d → Γ(X, W)) (u : Fin d → ∀ T : Thick (LL q), T.B) (hu : IsLift W t u)
    (P P' : ObjectProperty (Thick (LL q))) (hPP : P' ≤ P) (hP : ∀ T, P T → InU W T) (hP' : ∀ T, P' T → InU W' T)
    (r : ℕ) (x : Idx r d → Γ(X, W)) (c : HU (GF q r) P r), Rp (W := W) P u x c →
      Rp (W := W') P' u (fun I => rs hW (x I)) ((resU (GF q r) hPP).pull r c)
def StAct : Prop := ∀ {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} (W : X.Opens)
    (P : ObjectProperty (Thick (LL q))) (hP : ∀ T, P T → InU W T) (r : ℕ) (z : Γ(X, W)),
    ∃ m : HU (GF q r) P r →+ HU (GF q r) P r, ∀ {d : ℕ} (t : Fin d → Γ(X, W)) (u : Fin d → ∀ T : Thick (LL q), T.B),
      IsLift W t u → ∀ (x : Idx r d → Γ(X, W)) (c : HU (GF q r) P r), Rp (W := W) P u x c →
        Rp (W := W) P u (fun I => z * x I) (m c)
def StFrame : Prop := ∀ {O : Type} [CommRing O] (l s : ℕ) (hb : TFBase (dividedPowersBot O) l s) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) {W : X.Opens} {d : ℕ} (c : Coord q W d)
    (u : Fin d → ∀ T : Thick (LL q), T.B) (hu : IsLift W c.t u),
    ∃ (E : Frame (sP (SS q l s W)) d) (σ : ∀ T, E.D ⟶ T) (θ : Γ(X, W) ≃+* (sP (SS q l s W)).A.obj E.D),
      E.GrConst (sFil (SS q l s W)) ∧ (∀ n : ℕ, n ≠ 0 → (sFil (SS q l s W) n).S E.D = ⊥) ∧
      E.Coords (fun i => θ (c.t i)) ∧
      (∀ i T, ((sP (SS q l s W)).A.map (σ T)).hom (θ (c.t i)) = u i T.obj) ∧
      ∀ (T : (SS q l s W).FullSubcategory) (h : InU W T.obj) (f : Γ(X, W)),
        Ideal.Quotient.mk T.obj.J (show T.obj.B from ((sP (SS q l s W)).A.map (σ T)).hom (θ f)) = ev T.obj h f
def StLoc : Prop := ∀ {O : Type} [CommRing O] (l s : ℕ) (hb : TFBase (dividedPowersBot O) l s) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) {W : X.Opens} {d : ℕ} (c : Coord q W d)
    (u : Fin d → ∀ T : Thick (LL q), T.B) (hu : IsLift W c.t u) (r : ℕ) (hr : r < s),
    (∀ cl : HU (GF q r) (SS q l s W) r, ∃ x, Rp (W := W) (SS q l s W) u x cl) ∧
      ∀ x : Idx r d → Γ(X, W), Rp (W := W) (SS q l s W) u x 0 → x = 0
def StVan : Prop := ∀ {O : Type} [CommRing O] (l s : ℕ) (hb : TFBase (dividedPowersBot O) l s) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) {W : X.Opens} {d : ℕ} (c : Coord q W d) (r j : ℕ), r < s → j ≠ r →
    Subsingleton (HU (GF q r) (SS q l s W) j)
def StVB : Prop := ∀ {O : Type} [CommRing O] (l s : ℕ) (hb : TFBase (dividedPowersBot O) l s) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) {ι : Type} [Fintype ι] (U : ι → X.Opens) (d : ι → ℕ)
    (c : ∀ α, Coord q (U α) (d α)) (ha : ∀ n (i : Fin (n + 1) → ι), IsAffineOpen (capO U i)) (r : ℕ), r < s →
    Nonempty (VB (strV q) U (CrystallineSemistableComparison.Pb.cechH (GF q r) (fun α => SS q l s (U α)) r))
def StCover : Prop := ∀ {O : Type} [CommRing O] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) [Smooth q]
    (V : X.Opens), IsAffineOpen V → ∃ (ι : Type) (_ : Fintype ι) (U : ι → X.Opens) (d : ι → ℕ)
      (_ : ∀ α, Coord q (U α) (d α)), (⨆ α, U α) = V ∧ ∀ n (i : Fin (n + 1) → ι), IsAffineOpen (capO U i)
end GlobalTheory.CompanionTheory.GrForm


