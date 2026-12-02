-- Prove2me | Definitions.hex_fd.hex_51.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PushWithIsTranspose
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PushWithIsTranspose
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T10:23:40.821159+00:00
-- url     : https://prove2.me/theorems/fd513db9-fa53-5db1-9a00-bf74ba7654e9
-- title:
--   Push With Is Transpose
-- statement:
--   Definitions and structural lemmas for Push With Is Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PushWithIsTranspose.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint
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
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace GlobalTheory.EtC.Gysin
open GlobalTheory.EtC
theorem Ht.cast_add {q : ℕ} {E : Spc} {n i n' i' : ℤ} (hn : n = n') (hi : i = i') (x y : Ht q E n i) :
    (x + y).cast hn hi = x.cast hn hi + y.cast hn hi := by
  subst hn; subst hi; rfl
theorem Ht.cast_zero {q : ℕ} {E : Spc} {n i n' i' : ℤ} (hn : n = n') (hi : i = i') :
    (0 : Ht q E n i).cast hn hi = 0 := by
  subst hn; subst hi; rfl
def pairing (q : ℕ) {X : Scheme.{0}} (d : ℕ) (t : Ht q (sch.obj X) (2 * d) d →+ ZMod q) {n i : ℤ}
    (a : Ht q (sch.obj X) n i) (b : Ht q (sch.obj X) (2 * d - n) (d - i)) : ZMod q :=
  t ((cup q a b).cast (by ring) (by ring))
def IsPerfect (q : ℕ) {X : Scheme.{0}} (d : ℕ) (t : Ht q (sch.obj X) (2 * d) d →+ ZMod q) : Prop :=
  ∀ (n i : ℤ) (φ : Ht q (sch.obj X) (2 * d - n) (d - i) →+ ZMod q),
    ∃! a : Ht q (sch.obj X) n i, ∀ b, φ b = pairing q d t a b
def IsTranspose (q : ℕ) {Z X : Scheme.{0}} (f : Z ⟶ X) (dZ dX : ℕ) (tZ : Ht q (sch.obj Z) (2 * dZ) dZ →+ ZMod q)
    (tX : Ht q (sch.obj X) (2 * dX) dX →+ ZMod q) (b i : ℤ)
    (γ : Ht q (sch.obj Z) b i →+ Ht q (sch.obj X) (b + 2 * ((dX : ℤ) - dZ)) (i + ((dX : ℤ) - dZ))) : Prop :=
  ∀ (a : Ht q (sch.obj Z) b i) (y : Ht q (sch.obj X) (2 * dZ - b) (dZ - i)),
    tX ((cup q (γ a) y).cast (by ring) (by ring)) = tZ ((cup q a (pull _ (sch.map f) _ _ y)).cast (by ring) (by ring))
def pushWith (q : ℕ) {Z X : Scheme.{0}} (f : Z ⟶ X) (dZ dX : ℕ) (tZ : Ht q (sch.obj Z) (2 * dZ) dZ →+ ZMod q)
    (tX : Ht q (sch.obj X) (2 * dX) dX →+ ZMod q) (b i : ℤ) :
    Ht q (sch.obj Z) b i →+ Ht q (sch.obj X) (b + 2 * ((dX : ℤ) - dZ)) (i + ((dX : ℤ) - dZ)) :=
  pick (IsTranspose q f dZ dX tZ tX b i)
abbrev TrFam : Type 1 := ∀ (q : ℕ) (X : Scheme.{0}) (d : ℕ), Ht q (sch.obj X) (2 * d) d →+ ZMod q
def one0 (q : ℕ) (X : Scheme.{0}) : Ht q (sch.obj X) (2 * ((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) :=
  (one q (sch.obj X)).cast (by simp) (by simp)
def IsSection {Y X : Scheme.{0}} (f : Y ⟶ X) (L : cech f ⟶ ofCat (glCat 1)) (s : Γ(Y, ⊤)) : Prop :=
  ∀ (U : Scheme.{0}) (x : U ⟶ X) (a b : U ⟶ Y) (h : ∀ j, ![a, b] j ≫ f = x),
    b.appTop.hom s = (lineUnit L (cechPt f 1 x ![a, b] h) : Γ(U, ⊤)) * a.appTop.hom s
def IsZeroScheme {D Y X : Scheme.{0}} (ι : D ⟶ X) (f : Y ⟶ X) (s : Γ(Y, ⊤)) : Prop :=
  ∀ (U : Scheme.{0}) (g : U ⟶ Y), (∃ h : U ⟶ D, h ≫ ι = g ≫ f) ↔ g.appTop.hom s = 0
def IsTraceFam (T : TrFam) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k],
    (∀ (q : ℕ) [NeZero q], IsUnit (q : k) → ∀ {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p]
      (d : ℕ) [SmoothOfRelativeDimension d p], IsPerfect q d (T q X d)) ∧
    (∀ (q : ℕ) [NeZero q], IsUnit (q : k) → ∀ {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) [IsIso p],
      T q X 0 (one0 q X) = 1) ∧
    (∀ (q : ℕ) [NeZero q], IsUnit (q : k) → ∀ {X X₁ X₂ : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p]
      (d : ℕ) [SmoothOfRelativeDimension d p] (j₁ : X₁ ⟶ X) (j₂ : X₂ ⟶ X), IsIso (coprod.desc j₁ j₂) →
      ∀ y, T q X d y = T q X₁ d (pull _ (sch.map j₁) _ _ y) + T q X₂ d (pull _ (sch.map j₂) _ _ y)) ∧
    (∀ (q : ℕ) [NeZero q], IsUnit (q : k) → ∀ {X D Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p]
      (d : ℕ) [SmoothOfRelativeDimension (d + 1) p] (ι : D ⟶ X) [IsClosedImmersion ι]
      [SmoothOfRelativeDimension d (ι ≫ p)] (f : Y ⟶ X) [Etale f] [Surjective f] (L : cech f ⟶ ofCat (glCat 1))
      (s : Γ(Y, ⊤)), IsSection f L s → IsZeroScheme ι f s → ∀ c : Ht q (sch.obj X) 2 1,
      pull _ (cechAug f) _ _ c = c1 q L → ∀ y : Ht q (sch.obj X) (2 * d) d,
      T q X (d + 1) ((cup q c y).cast (by push_cast; ring) (by push_cast; ring)) = T q D d (pull _ (sch.map ι) _ _ y)) ∧
    (∀ (Q q : ℕ) [NeZero Q] [NeZero q] (hqQ : q ∣ Q), IsUnit (Q : k) → ∀ {X : Scheme.{0}}
      (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (d : ℕ) [SmoothOfRelativeDimension d p]
      (y : Ht Q (sch.obj X) (2 * d) d), T q X d (red Q q (sch.obj X) _ _ y) = ZMod.castHom hqQ (ZMod q) (T Q X d y))
def tr : TrFam := pick IsTraceFam
def gysin (q : ℕ) {Z X : Scheme.{0}} (f : Z ⟶ X) (dZ dX : ℕ) (b i : ℤ) :
    Ht q (sch.obj Z) b i →+ Ht q (sch.obj X) (b + 2 * ((dX : ℤ) - dZ)) (i + ((dX : ℤ) - dZ)) :=
  pushWith q f dZ dX (tr q Z dZ) (tr q X dX) b i
section API
variable {q : ℕ}
def Ht.castHom {E : Spc} {n i n' i' : ℤ} (hn : n = n') (hi : i = i') : Ht q E n i →+ Ht q E n' i' where
  toFun x := x.cast hn hi
  map_zero' := Ht.cast_zero hn hi
  map_add' := Ht.cast_add hn hi
variable {Z X : Scheme.{0}} (f : Z ⟶ X) (dZ dX : ℕ) (tZ : Ht q (sch.obj Z) (2 * dZ) dZ →+ ZMod q)
  (tX : Ht q (sch.obj X) (2 * dX) dX →+ ZMod q) (b i : ℤ)
theorem hm : 2 * (dX : ℤ) - (b + 2 * ((dX : ℤ) - dZ)) = 2 * dZ - b := by ring
theorem hj : (dX : ℤ) - (i + ((dX : ℤ) - dZ)) = dZ - i := by ring
def form (a : Ht q (sch.obj Z) b i) :
    Ht q (sch.obj X) (2 * dX - (b + 2 * ((dX : ℤ) - dZ))) (dX - (i + ((dX : ℤ) - dZ))) →+ ZMod q :=
  ((tZ.comp (Ht.castHom (by ring) (by ring))).comp (cup q a)).comp
    ((pull _ (sch.map f) _ _).comp (Ht.castHom (hm dZ dX b) (hj dZ dX i)))
variable {f dZ dX tZ tX b i}
end API
example : ¬ IsTraceFam 0 := by
  intro h
  have h2 : IsUnit ((2 : ℕ) : AlgebraicClosure ℚ) := isUnit_iff_ne_zero.2 (by norm_num)
  have := (h (AlgebraicClosure ℚ)).2.1 2 h2 (𝟙 (Spec (CommRingCat.of (AlgebraicClosure ℚ))))
  simp at this
section Adic
variable (l : ℕ) [Fact l.Prime]
def gysinHl {Z X : Scheme.{0}} (f : Z ⟶ X) (dZ dX : ℕ) (b i : ℤ) :
    Hl l (sch.obj Z) b i →ₗ[ℤ_[l]] Hl l (sch.obj X) (b + 2 * ((dX : ℤ) - dZ)) (i + ((dX : ℤ) - dZ)) :=
  pick fun g => ∀ (x : Hl l (sch.obj Z) b i) (k : ℕ), (g x).1 k = gysin (l ^ k) f dZ dX b i (x.1 k)
def gysinHQ {Z X : Scheme.{0}} (f : Z ⟶ X) (dZ dX : ℕ) (b i : ℤ) :
    HQ l (sch.obj Z) b i →ₗ[ℚ_[l]] HQ l (sch.obj X) (b + 2 * ((dX : ℤ) - dZ)) (i + ((dX : ℤ) - dZ)) :=
  (gysinHl l f dZ dX b i).baseChange ℚ_[l]
example {ι : Type} [LinearOrder ι] {X : Scheme.{0}} (I : ι → X.IdealSheafData) (s : ℕ) (j : Fin (s + 2)) (d : ℕ)
    (hs : s + 1 ≤ d) (b i : ℤ) :
    Ht (l ^ 2) (sch.obj (GlobalTheory.Strata.Ystr I (s + 1))) b i →+ Ht (l ^ 2) (sch.obj (GlobalTheory.Strata.Ystr I s)) (b + 2) (i + 1) :=
  (Ht.castHom (by push_cast [Nat.cast_sub hs, Nat.cast_sub (Nat.le_of_succ_le hs)]; ring)
      (by push_cast [Nat.cast_sub hs, Nat.cast_sub (Nat.le_of_succ_le hs)]; ring)).comp
    (gysin (l ^ 2) (GlobalTheory.Strata.δ I s j) (d - (s + 1)) (d - s) b i)
end Adic
end GlobalTheory.EtC.Gysin
end


