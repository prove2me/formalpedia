-- Prove2me | Definitions.hex_7d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcObjIsAbelianScheme
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcObjIsAbelianScheme
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T09:06:05.010614+00:00
-- url     : https://prove2.me/theorems/7dbae6a3-fe35-5d01-b1e0-34a54090aa09
-- title:
--   Bc Obj Is Abelian Scheme
-- statement:
--   Definitions and structural lemmas for Bc Obj Is Abelian Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BcObjIsAbelianScheme.lean

import Mathlib
import Definitions.hex_1d.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DeRhamVectorExtension_93df79d54dfc125a
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_b7.hex_da.Thm_GlobalTheory_isAbelianScheme_pullback_obj
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsGrpPullback isGrpPullback_pullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme)
open GlobalTheory.Cris (dp0)
open GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.DeRhamCpl
open GlobalTheory.PDiv (ModPow)
section Rings
variable (p : ℕ) (O : Type) [CommRing O]
def modPowTr (N : ℕ) : ModPow p O (N + 1) →+* ModPow p O N :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ N.le_succ))
theorem isNilpotent_modPow (N : ℕ) : IsNilpotent (p : ModPow p O N) :=
  ⟨N, by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : O) ^ N})), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _⟩
end Rings
section BaseChange
variable {O O' B B' : Type} [CommRing O] [CommRing O'] [CommRing B] [CommRing B']
abbrev bcObj (a : O →+* B) (A : Over (Sp O)) : Over (Sp B) := (Over.pullback (spMap a)).obj A
instance bcObj.instGrpObj (a : O →+* B) (A : Over (Sp O)) [GrpObj A] : GrpObj (bcObj a A) :=
  Functor.grpObjObj
theorem bcObj_isGrpPullback (a : O →+* B) (A : Over (Sp O)) [GrpObj A] :
    IsGrpPullback (bcObj a A) A (spMap a) (pullback.fst _ _) :=
  isGrpPullback_pullback A (spMap a)
theorem bcObj_isAbelianScheme (a : O →+* B) {A : Over (Sp O)} [GrpObj A] (hA : IsAbelianScheme A) :
    IsAbelianScheme (bcObj a A) :=
  GlobalTheory.isAbelianScheme_pullback_obj _ A hA
def bcHom {σ : O →+* O'} {a : O →+* B} {a' : O' →+* B'} {τ : B →+* B'} (h : a'.comp σ = τ.comp a)
    {A : Over (Sp O)} {A' : Over (Sp O')} {φ : A'.left ⟶ A.left} (hφ : φ ≫ A.hom = A'.hom ≫ spMap σ) :
    (bcObj a' A').left ⟶ (bcObj a A).left :=
  pullback.lift (pullback.fst _ _ ≫ φ) (pullback.snd _ _ ≫ spMap τ) (by
    rw [Category.assoc, hφ, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
      ← Cris.spMap_comp, ← Cris.spMap_comp, h])
end BaseChange
section Levels
variable (p : ℕ) {O : Type} [CommRing O]
abbrev lev (A : Over (Sp O)) (N : ℕ) : Over (Sp (ModPow p O N)) :=
  bcObj (algebraMap O (ModPow p O N)) A
variable {p} {A : Over (Sp O)} [GrpObj A]
theorem lev_isAbelianScheme (hA : IsAbelianScheme A) (N : ℕ) : IsAbelianScheme (lev p A N) :=
  bcObj_isAbelianScheme _ hA
def levTower {G : PDivGroup p O} (t : G.TorsionTower A) (N : ℕ) :
    (G.baseChange (ModPow p O N)).TorsionTower (lev p A N) :=
  t.baseChange (bcObj_isGrpPullback _ A)
variable (p A) in

def levPull (N : ℕ) : primDR A →ₛₗ[algebraMap O (ModPow p O N)] primDR (lev p A N) :=
  (PDiv.grpMor_of_isGrpPullback (bcObj_isGrpPullback (algebraMap O (ModPow p O N)) A)).pull
end Levels
abbrev Family (p : ℕ) : Type 1 :=
  ∀ ⦃R : Type⦄ [CommRing R], IsAdicComplete (Ideal.span {(p : R)}) R → ∀ ⦃A : Over (Sp R)⦄ [GrpObj A],
    IsAbelianScheme A → (∃ g : ℕ, SmoothOfRelativeDimension g A.hom) →
    ∀ ⦃G : PDivGroup p R⦄, G.TorsionTower A → (primDR A ≃ₗ[R] G.RigExt)
variable {p : ℕ} (E : Family p)
def Family.Natural : Prop :=
  ∀ ⦃R R' : Type⦄ [CommRing R] [CommRing R'] (hR : IsAdicComplete (Ideal.span {(p : R)}) R)
    (hR' : IsAdicComplete (Ideal.span {(p : R')}) R')
    ⦃A : Over (Sp R)⦄ [GrpObj A] ⦃A' : Over (Sp R')⦄ [GrpObj A']
    (hA : IsAbelianScheme A) (hA' : IsAbelianScheme A')
    (hg : ∃ g : ℕ, SmoothOfRelativeDimension g A.hom) (hg' : ∃ g : ℕ, SmoothOfRelativeDimension g A'.hom)
    ⦃G : PDivGroup p R⦄ ⦃G' : PDivGroup p R'⦄ (t : G.TorsionTower A) (t' : G'.TorsionTower A')
    ⦃σ : R →+* R'⦄ ⦃φ : A'.left ⟶ A.left⦄
    (m : GrpMor (dp0 R) (𝟙 _) A (dp0 R') (𝟙 _) A' σ (spMap σ) φ) (c : primDR A),
    E hR' hA' hg' t' (m.pull c) = (t'.semiHom t m).rig (E hR hA hg t c)
def Family.Filtered : Prop :=
  ∀ ⦃R : Type⦄ [CommRing R] (hR : IsAdicComplete (Ideal.span {(p : R)}) R) ⦃A : Over (Sp R)⦄
    [GrpObj A] (hA : IsAbelianScheme A) (hg : ∃ g : ℕ, SmoothOfRelativeDimension g A.hom)
    ⦃G : PDivGroup p R⦄ (t : G.TorsionTower A),
    (PrimitiveSubmodule A).map (E hR hA hg t).toLinearMap = LinearMap.range G.rigOfOmega
def Family.Tangent : Prop :=
  ∀ ⦃R : Type⦄ [CommRing R] (hR : IsAdicComplete (Ideal.span {(p : R)}) R) ⦃A : Over (Sp R)⦄
    [GrpObj A] (hA : IsAbelianScheme A) (hg : ∃ g : ℕ, SmoothOfRelativeDimension g A.hom)
    ⦃G : PDivGroup p R⦄ (t : G.TorsionTower A) (h : HdR A) (v : epsR R ⟶ A),
    IsLieImage h v ↔ t.LieCorr (G.lieUnivToLie ((E hR hA hg t).symm.dualMap h)) v
def Family.IsLimitOf (e : GlobalTheory.Published.DeRhamVectorExtension.Family p) : Prop :=
  ∀ ⦃R : Type⦄ [CommRing R] (hR : IsAdicComplete (Ideal.span {(p : R)}) R) ⦃A : Over (Sp R)⦄
    [GrpObj A] (hA : IsAbelianScheme A) (hg : ∃ g : ℕ, SmoothOfRelativeDimension g A.hom)
    ⦃G : PDivGroup p R⦄ (t : G.TorsionTower A) (N : ℕ) (c : primDR A),
    (G.toBase (ModPow p R N)).rig (E hR hA hg t c) =
      e (isNilpotent_modPow p R N) (lev_isAbelianScheme hA N) (levTower t N) (levPull p A N c)
end GlobalTheory.DeRhamCpl


