-- Prove2me | Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:50:12.257941+00:00
-- url     : https://prove2.me/theorems/6adc3cee-9e88-5f94-8ed3-f4fa83f3d57d
-- title:
--   Mem BOf Sub
-- statement:
--   Definitions and structural lemmas for Mem BOf Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBOfSub.lean

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
namespace GlobalTheory.CompanionTheory.ConeKillC
universe w
variable {R : Type} [CommRing R]
section Basic
variable {K L : Cx.{w} R}
structure AD (K L : Cx.{w} R) where
  r : ∀ n, K.X n →ₗ[R] L.X (n + 1)
  anti : ∀ n x, L.d (n + 1) (r n x) + r (n + 1) (K.d n x) = 0
structure NH (t : AD K L) where
  h : ∀ n, K.X n →ₗ[R] L.X n
  eq : ∀ n x, L.d n (h n x) - h (n + 1) (K.d n x) = t.r n x
def AD.ofH (h : ∀ n, K.X n →ₗ[R] L.X n) : AD K L where
  r n := (L.d n).comp (h n) - (h (n + 1)).comp (K.d n)
  anti n x := by
    change L.d (n + 1) (L.d n (h n x) - h (n + 1) (K.d n x)) +
      (L.d (n + 1) (h (n + 1) (K.d n x)) - h (n + 2) (K.d (n + 1) (K.d n x))) = 0
    rw [map_sub, L.dd, K.dd, map_zero]
    abel
def NH.ofH (h : ∀ n, K.X n →ₗ[R] L.X n) : NH (AD.ofH h) := ⟨h, fun n x => rfl⟩
def altCx (R : Type) [CommRing R] : Cx.{0} R where
  X _ := R
  d n := if Even n then LinearMap.id else 0
  dd n x := by
    by_cases h : Even n
    · have h' : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
      simp [h, h']
    · simp [h]
def exH (R : Type) [CommRing R] : ∀ n, (altCx R).X n →ₗ[R] (altCx R).X n :=
  fun n => if n = 0 then LinearMap.id else 0
def cone (t : AD K L) : Cx.{w} R where
  X n := L.X n × K.X n
  d n := ((L.d n).comp (LinearMap.fst R _ _) + (t.r n).comp (LinearMap.snd R _ _)).prod ((K.d n).comp (LinearMap.snd R _ _))
  dd n x := by
    refine Prod.ext ?_ (K.dd n x.2)
    change L.d (n + 1) (L.d n x.1 + t.r n x.2) + t.r (n + 1) (K.d n x.2) = 0
    rw [map_add, L.dd, zero_add, t.anti]
def inc (t : AD K L) : Cx.Hom L (cone t) (RingHom.id R) where
  f n := LinearMap.inl R _ _
  comm n x := by
    refine Prod.ext ?_ ?_
    · change L.d n x + t.r n 0 = L.d n x
      rw [map_zero, add_zero]
    · change K.d n 0 = 0
      rw [map_zero]
def pr (t : AD K L) : Cx.Hom (cone t) K (RingHom.id R) where
  f n := LinearMap.snd R _ _
  comm n x := rfl
def sec {t : AD K L} (u : NH t) : Cx.Hom K (cone t) (RingHom.id R) where
  f n := (-(u.h n)).prod LinearMap.id
  comm n x := by
    refine Prod.ext ?_ rfl
    change L.d n (-(u.h n x)) + t.r n x = -(u.h (n + 1) (K.d n x))
    rw [← u.eq n x, map_neg]
    abel
def secM (t : AD K L) (u : NH t) (c : ℕ) (l : K.H c →ₗ[R] L.H c) : K.H c →ₗ[R] (cone t).H c :=
  (sec u).mapH c + ((inc t).mapH c).comp l
variable {K' L' : Cx.{w} R}
def coneHom (t : AD K L) (t' : AD K' L') (f : Cx.Hom K K' (RingHom.id R)) (g : Cx.Hom L L' (RingHom.id R))
    (hc : ∀ n x, t'.r n (f.f n x) = g.f (n + 1) (t.r n x)) : Cx.Hom (cone t) (cone t') (RingHom.id R) where
  f n := (g.f n).prodMap (f.f n)
  comm n x := by
    refine Prod.ext ?_ (f.comm n x.2)
    change L'.d n (g.f n x.1) + t'.r n (f.f n x.2) = g.f (n + 1) (L.d n x.1 + t.r n x.2)
    rw [hc, g.comm, map_add]
end Basic
section Shift
def shX (A : Cx.{w} R) : ℕ → Type w
  | 0 => PUnit.{w + 1}
  | n + 1 => A.X n
instance shAb (A : Cx.{w} R) : ∀ n, AddCommGroup (shX A n)
  | 0 => (inferInstance : AddCommGroup PUnit.{w + 1})
  | n + 1 => (inferInstance : AddCommGroup (A.X n))
instance shMd (A : Cx.{w} R) : ∀ n, Module R (shX A n)
  | 0 => (inferInstance : Module R PUnit.{w + 1})
  | n + 1 => (inferInstance : Module R (A.X n))
def shD (A : Cx.{w} R) : ∀ n, shX A n →ₗ[R] shX A (n + 1)
  | 0 => 0
  | n + 1 => (-(A.d n) : A.X n →ₗ[R] A.X (n + 1))
def sh (A : Cx.{w} R) : Cx.{w} R where
  X := shX A
  d := shD A
  dd n x := by
    cases n with
    | zero => exact map_zero (shD A 1)
    | succ n =>
      change -(A.d (n + 1)) (-(A.d n x)) = 0
      rw [map_neg, A.dd, neg_zero, neg_zero]
variable {A A' : Cx.{w} R}
def shFf (φ : Cx.Hom A A' (RingHom.id R)) : ∀ n, shX A n →ₗ[R] shX A' n
  | 0 => 0
  | n + 1 => φ.f n
def shF (φ : Cx.Hom A A' (RingHom.id R)) : Cx.Hom (sh A) (sh A') (RingHom.id R) where
  f := shFf φ
  comm n x := by
    cases n with
    | zero => exact (map_zero (shFf φ 1)).symm
    | succ n =>
      change -(A'.d n (φ.f n x)) = φ.f (n + 1) (-(A.d n x))
      rw [map_neg, φ.comm]
theorem mem_B_sh {n : ℕ} (x : (sh A).X (n + 1)) (h : x ∈ (sh A).B (n + 1)) : (show A.X n from x) ∈ A.B n := by
  cases n with
  | zero =>
    obtain ⟨y, rfl⟩ := h
    exact Submodule.zero_mem (A.B 0)
  | succ n =>
    obtain ⟨y, rfl⟩ := h
    refine ⟨-(show A.X n from y), ?_⟩
    change A.d n (-y) = -(A.d n y)
    rw [map_neg]
theorem sh_cocycle {n : ℕ} (x : (sh A).X (n + 1)) (h : (sh A).d (n + 1) x = 0) : A.d n (show A.X n from x) = 0 :=
  neg_eq_zero.1 h
def eZ (A : Cx.{w} R) (n : ℕ) : (sh A).Z (n + 1) →ₗ[R] A.Z n :=
  LinearMap.codRestrict (A.Z n) ((show (sh A).X (n + 1) →ₗ[R] A.X n from LinearMap.id).comp ((sh A).Z (n + 1)).subtype)
    fun z => sh_cocycle z.1 z.2
def eH (A : Cx.{w} R) (n : ℕ) : (sh A).H (n + 1) →ₗ[R] A.H n :=
  Submodule.mapQ _ _ (eZ A n) fun z hz => mem_B_sh z.1 hz
variable {B B' : Cx.{w} R}
def shRf (ρ : ∀ n, A.X n →ₗ[R] B.X (n + 2)) : ∀ n, shX A n →ₗ[R] B.X (n + 1)
  | 0 => 0
  | n + 1 => ρ n
def shR (ρ : ∀ n, A.X n →ₗ[R] B.X (n + 2)) (hρ : ∀ n x, B.d (n + 2) (ρ n x) = ρ (n + 1) (A.d n x)) : AD (sh A) B where
  r := shRf ρ
  anti n x := by
    cases n with
    | zero =>
      change B.d 1 0 + ρ 0 0 = 0
      rw [map_zero, map_zero, add_zero]
    | succ n =>
      change B.d (n + 2) (ρ n x) + ρ (n + 1) (-(A.d n x)) = 0
      rw [hρ, map_neg, add_neg_cancel]
def shHf (η : ∀ n, A.X n →ₗ[R] B.X (n + 1)) : ∀ n, shX A n →ₗ[R] B.X n
  | 0 => 0
  | n + 1 => η n
def shN (ρ : ∀ n, A.X n →ₗ[R] B.X (n + 2)) (hρ : ∀ n x, B.d (n + 2) (ρ n x) = ρ (n + 1) (A.d n x))
    (η : ∀ n, A.X n →ₗ[R] B.X (n + 1)) (hη : ∀ n x, B.d (n + 1) (η n x) + η (n + 1) (A.d n x) = ρ n x) :
    NH (shR ρ hρ) where
  h := shHf η
  eq n x := by
    cases n with
    | zero =>
      change B.d 0 0 - η 0 0 = 0
      rw [map_zero, map_zero, sub_zero]
    | succ n =>
      change B.d (n + 1) (η n x) - η (n + 1) (-(A.d n x)) = ρ n x
      rw [map_neg, sub_neg_eq_add, hη]
end Shift
section Sys
variable {ι : Type} [DecidableEq ι]
def prodP (P Q : PM.{w} R ι) : PM.{w} R ι where
  M S := P.M S × Q.M S
  res h := (P.res h).prodMap (Q.res h)
  res_id S h x := Prod.ext (P.res_id S h x.1) (Q.res_id S h x.2)
  res_comp h h' x := Prod.ext (P.res_comp h h' x.1) (Q.res_comp h h' x.2)
def shSy (A : Sy.{w} R ι) : Sy.{w} R ι where
  K S := sh (A.K S)
  res h := shF (A.res h)
  res_id S h n x := by
    cases n with
    | zero => exact Subsingleton.elim (α := PUnit.{w + 1}) _ _
    | succ n => exact A.res_id S h n x
  res_comp h h' n x := by
    cases n with
    | zero => exact Subsingleton.elim (α := PUnit.{w + 1}) _ _
    | succ n => exact A.res_comp h h' n x
structure Dat (A B : Sy.{w} R ι) where
  ρ : ∀ S n, (A.K S).X n →ₗ[R] (B.K S).X (n + 2)
  hρ : ∀ S n x, (B.K S).d (n + 2) (ρ S n x) = ρ S (n + 1) ((A.K S).d n x)
  hn : ∀ {S T : Finset ι} (h : S ⊆ T) n x, ρ T n ((A.res h).f n x) = (B.res h).f _ (ρ S n x)
def flatCx (R : Type) [CommRing R] : Cx.{0} R where
  X _ := R
  d _ := 0
  dd _ _ := rfl
def flatSy (R : Type) [CommRing R] (ι : Type) : Sy.{0} R ι where
  K _ := flatCx R
  res _ := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
  res_id _ _ _ _ := rfl
  res_comp _ _ _ _ := rfl
def exDat (R : Type) [CommRing R] (ι : Type) [DecidableEq ι] : Dat (flatSy R ι) (flatSy R ι) where
  ρ _ _ := LinearMap.id
  hρ _ _ _ := rfl
  hn _ _ _ := rfl
variable {A B : Sy.{w} R ι}
def Dat.ad (D : Dat A B) (S : Finset ι) : AD (sh (A.K S)) (B.K S) := shR (D.ρ S) (D.hρ S)
theorem Dat.compat (D : Dat A B) {S T : Finset ι} (h : S ⊆ T) (n : ℕ) (x : (sh (A.K S)).X n) :
    (D.ad T).r n ((shF (A.res h)).f n x) = (B.res h).f (n + 1) ((D.ad S).r n x) := by
  cases n with
  | zero => exact (map_zero ((B.res h).f 1)).symm
  | succ n => exact D.hn h n x
def Dat.sy (D : Dat A B) : Sy.{w} R ι where
  K S := cone (D.ad S)
  res h := coneHom _ _ (shF (A.res h)) (B.res h) (D.compat h)
  res_id S h n x := Prod.ext (B.res_id S h n x.1) ((shSy A).res_id S h n x.2)
  res_comp h h' n x := Prod.ext (B.res_comp h h' n x.1) ((shSy A).res_comp h h' n x.2)
def Dat.m (D : Dat A B) : D.sy.Hom (shSy A) where
  φ S := pr (D.ad S)
  nat h n x := rfl
end Sys
end GlobalTheory.CompanionTheory.ConeKillC


