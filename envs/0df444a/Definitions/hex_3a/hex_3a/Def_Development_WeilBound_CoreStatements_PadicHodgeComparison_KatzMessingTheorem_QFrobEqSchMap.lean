-- Prove2me | Definitions.hex_3a.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_QFrobEqSchMap
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_QFrobEqSchMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:50:44.941485+00:00
-- url     : https://prove2.me/theorems/3a3a3e2e-01fe-5f98-9e44-d1154f44dc1b
-- title:
--   QFrob Eq Sch Map
-- statement:
--   Definitions and structural lemmas for QFrob Eq Sch Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/KatzMessingTheorem/QFrobEqSchMap.lean

import Definitions.hex_08.hex_ae.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_KatzMessingT
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison
namespace CompanionTheory.KM.Cris
variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
abbrev DX {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of k)) (n : ℕ) : Type 1 :=
  Wc.D p (B.schFn q) (RingHom.id k) n
abbrev Dcr (Y : Var k) (n : ℕ) : Type 1 := DX p Y.s n
def pullX {X X' : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of k)} {q' : X' ⟶ Spec (CommRingCat.of k)} (u : X ⟶ X')
    (hu : u ≫ q' = q) (n : ℕ) : DX p q' n →ₗ[Wc.K₀ p k] DX p q n :=
  Wc.pullD p (RingHom.id k) (B.schMap u hu) n
omit [Fact p.Prime] [Fintype k] in

theorem p_zero {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of k)) {B₀ : CommRingCat.{0}} (y : Spec B₀ ⟶ X) :
    ((p : ℕ) : B₀) = 0 := by
  let g : k →+* B₀ := (Scheme.ΓSpecIso B₀).hom.hom.comp
    (((y ≫ q).appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)
  rw [← map_natCast g, CharP.cast_eq_zero, map_zero]
def frbq (f : ℕ) {B₀ : Type} [CommRing B₀] (h : ((p : ℕ) : B₀) = 0) : B₀ →+* B₀ := Wc.frb (l := p) h ^ f
theorem frbq_apply (f : ℕ) {B₀ : Type} [CommRing B₀] (h : ((p : ℕ) : B₀) = 0) (x : B₀) : frbq p f h x = x ^ p ^ f := by
  induction f generalizing x with
  | zero =>
    unfold frbq
    rw [pow_zero, pow_zero, pow_one]
    rfl
  | succ n ih =>
    have e : frbq p (n + 1) h x = frbq p n h (Wc.frb h x) := by
      unfold frbq
      rw [pow_succ]
      rfl
    rw [e, ih]
    change (x ^ p) ^ p ^ n = _
    rw [← pow_mul, ← pow_succ']
variable {p}
def qFrob {f : ℕ} (hq : Fintype.card k = p ^ f) {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of k)) :
    B.Fn.Map (B.schFn q) (B.schFn q) where
  u := { app := fun B₀ => TypeCat.ofHom fun (y : Spec B₀ ⟶ X) =>
            Spec.map (CommRingCat.ofHom (frbq p f (p_zero p q y))) ≫ y
         naturality := fun B₀ B₁ φ => by
           ext y
           change Spec.map (CommRingCat.ofHom (frbq p f (p_zero p q (Spec.map φ ≫ y)))) ≫ (Spec.map φ ≫ y) =
             Spec.map φ ≫ (Spec.map (CommRingCat.ofHom (frbq p f (p_zero p q y))) ≫ y)
           rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
           congr 2
           ext x
           simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, frbq_apply, map_pow] }
  ov {B₀ y g} h := by
    change (Spec.map (CommRingCat.ofHom (frbq p f (p_zero p q y))) ≫ y) ≫ q = Spec.map (CommRingCat.ofHom g)
    rw [Category.assoc, h, ← Spec.map_comp]
    congr 2
    ext x
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, frbq_apply, ← map_pow, ← hq,
      FiniteField.pow_card]
variable (p)
def frobD {f : ℕ} (hq : Fintype.card k = p ^ f) {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of k)) (n : ℕ) :
    DX p q n →ₗ[Wc.K₀ p k] DX p q n :=
  Wc.pullD p (RingHom.id k) (qFrob hq q) n
variable (k)
def FrobPhi : Prop :=
  ∀ {f : ℕ} (hq : Fintype.card k = p ^ f) {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of k)) (n : ℕ) (x : DX p q n),
    frobD p hq q n x = (Wc.phiD p (B.schFn q) (RingHom.id k) n)^[f] x
def PullFrob : Prop :=
  ∀ {f : ℕ} (hq : Fintype.card k = p ^ f) {X X' : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of k))
    (q' : X' ⟶ Spec (CommRingCat.of k)) (u : X ⟶ X') (hu : u ≫ q' = q) (n : ℕ) (x : DX p q' n),
    pullX p u hu n (frobD p hq q' n x) = frobD p hq q n (pullX p u hu n x)
def PullComp : Prop :=
  ∀ {X X' X'' : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of k)) (q' : X' ⟶ Spec (CommRingCat.of k))
    (q'' : X'' ⟶ Spec (CommRingCat.of k)) (u : X ⟶ X') (v : X' ⟶ X'') (hu : u ≫ q' = q) (hv : v ≫ q'' = q') (n : ℕ)
    (x : DX p q'' n), pullX p u hu n (pullX p v hv n x) = pullX p (u ≫ v) (by rw [Category.assoc, hv, hu]) n x
abbrev Push : Type 1 :=
  ∀ {X X' : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of k)} {q' : X' ⟶ Spec (CommRingCat.of k)} (g : X ⟶ X')
    (_ : g ≫ q' = q), IsFinite g → Etale g → ∀ n : ℕ, DX p q n →ₗ[Wc.K₀ p k] DX p q' n
variable {k}
def PushFrob (push : Push p k) : Prop :=
  ∀ {f : ℕ} (hq : Fintype.card k = p ^ f) {X X' : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of k))
    (q' : X' ⟶ Spec (CommRingCat.of k)) (g : X ⟶ X') (hg : g ≫ q' = q) (hfin : IsFinite g) (het : Etale g) (n : ℕ)
    (x : DX p q n), push g hg hfin het n (frobD p hq q n x) = frobD p hq q' n (push g hg hfin het n x)
def actD (push : Push p k) {Y : Var k} (c : Corr Y) (n : ℕ) : Dcr p Y n →ₗ[Wc.K₀ p k] Dcr p Y n :=
  push c.c₂ c.base.symm c.fin₂ c.et₂ n ∘ₗ pullX p c.c₁ rfl n
variable (k)
class FinDim : Prop where
  fin : ∀ (Y : Var k) (n : ℕ), FiniteDimensional (Wc.K₀ p k) (Dcr p Y n)
def Vanish : Prop := ∀ Y : Var k, ∃ N : ℕ, ∀ n, N < n → Subsingleton (Dcr p Y n)
variable {k}
instance [h : FinDim p k] (Y : Var k) (n : ℕ) : FiniteDimensional (Wc.K₀ p k) (Dcr p Y n) := h.fin Y n
instance [FinDim p k] (Y : Var k) (n : ℕ) : Small.{0} (Dcr p Y n) := Module.Finite.small.{0} (Wc.K₀ p k) _
abbrev HS [FinDim p k] (Y : Var k) (n : ℕ) : Type := Shrink.{0} (Dcr p Y n)
def eS [FinDim p k] (Y : Var k) (n : ℕ) : HS p Y n ≃ₗ[Wc.K₀ p k] Dcr p Y n := Shrink.linearEquiv (Wc.K₀ p k) (Dcr p Y n)
def conjS [FinDim p k] {Y : Var k} {n : ℕ} (L : Dcr p Y n →ₗ[Wc.K₀ p k] Dcr p Y n) : HS p Y n →ₗ[Wc.K₀ p k] HS p Y n :=
  (eS p Y n).symm.toLinearMap ∘ₗ L ∘ₗ (eS p Y n).toLinearMap
theorem conjS_comp [FinDim p k] {Y : Var k} {n : ℕ} (L M : Dcr p Y n →ₗ[Wc.K₀ p k] Dcr p Y n) :
    conjS p L ∘ₗ conjS p M = conjS p (L ∘ₗ M) := by
  ext x
  simp [conjS]
def model [FinDim p k] {f : ℕ} (hq : Fintype.card k = p ^ f) (push : Push p k) (hV : Vanish p k) (hP : PullFrob p k)
    (hT : PushFrob p push) : CohModel (k := k) (Wc.K₀ p k) where
  H Y n := HS p Y n
  top Y := Classical.choose (hV Y)
  vanish Y n hn := by
    have := Classical.choose_spec (hV Y) n hn
    exact (eS p Y n).toEquiv.subsingleton
  frob Y n := conjS p (frobD p hq Y.s n)
  act c n := conjS p (actD p push c n)
  comm c n := by
    rw [conjS_comp, conjS_comp]
    congr 1
    ext x
    simp only [actD, LinearMap.comp_apply]
    rw [hP hq _ _ c.c₁ rfl n x, hT hq _ _ c.c₂ c.base.symm c.fin₂ c.et₂ n]
end CompanionTheory.KM.Cris


