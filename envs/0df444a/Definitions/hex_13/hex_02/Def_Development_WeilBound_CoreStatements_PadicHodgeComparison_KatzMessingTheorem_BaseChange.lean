-- Prove2me | Definitions.hex_13.hex_02.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_BaseChange
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_BaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:23:06.284503+00:00
-- url     : https://prove2.me/theorems/1302ac9e-a133-5658-83a9-c2ec28b5c9b5
-- title:
--   Base Change
-- statement:
--   Definitions and structural lemmas for Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/KatzMessingTheorem/BaseChange.lean

import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.B DividedPowers
namespace CompanionTheory.KM.G4
variable (k : Type) [Field k]
structure SmV where
  X : Scheme.{0}
  q : X ⟶ Spec (CommRingCat.of k)
  d : ℕ
  smooth : SmoothOfRelativeDimension d q
  proper : IsProper q
variable {k} (b : Base) (ht : b.t = 1) (κ : k →+* b.R ⧸ b.I)
abbrev OY (Y : SmV k) : Thick ((schFn Y.q).cr b ht κ) ⥤ CommAlgCat.{0} b.R := OA _ (RingHom.id b.R)
abbrev Hc (Y : SmV k) (n : ℕ) : Type 1 := CH.H (CH.modF (OY b ht κ Y)) n
def schPt {Y Y' : SmV k} (u : Y'.X ⟶ Y.X) (hu : u ≫ Y.q = Y'.q) : (schFn Y'.q).ptK κ ⟶ (schFn Y.q).ptK κ where
  app B := TypeCat.ofHom fun z => ⟨(z.1.1, z.1.2 ≫ u), by
    obtain ⟨⟨f, y⟩, h⟩ := z
    change y ≫ Y'.q = _ at h
    change (y ≫ u) ≫ Y.q = _
    exact (Category.assoc y u Y.q).trans ((congrArg (fun t => y ≫ t) hu).trans h)⟩
  naturality B B' φ := by
    ext z
    refine Subtype.ext (Prod.ext rfl ?_)
    exact Category.assoc _ _ _
def crPull {Y Y' : SmV k} (u : Y'.X ⟶ Y.X) (hu : u ≫ Y.q = Y'.q) :
    GlobalTheory.LogCris.Mor ((schFn Y.q).cr b ht κ) ((schFn Y'.q).cr b ht κ) (RingHom.id b.R) :=
  crMor (RingHom.id b.R) rfl ⟨by rw [Ideal.map_id], fun _ _ => rfl⟩ (schPt b κ u hu) (fun _ _ _ => rfl)
def pull {Y Y' : SmV k} (u : Y'.X ⟶ Y.X) (hu : u ≫ Y.q = Y'.q) (n : ℕ) : Hc b ht κ Y n →ₗ[b.R] Hc b ht κ Y' n :=
  (omMor (crPull b ht κ u hu) (RingHom.id b.R) (fun _ => rfl)).pull n
def cup {Y : SmV k} {p q : ℕ} (x : Hc b ht κ Y p) (y : Hc b ht κ Y q) : Hc b ht κ Y (p + q) :=
  (CH.mulP (OY b ht κ Y)).cup rfl x y
def one (Y : SmV k) : Hc b ht κ Y 0 := CH.oneH (OY b ht κ Y)
def basePt {b' : Base} {κ' : k →+* b'.R ⧸ b'.I} (σ : b.R →+* b'.R) (hI : b.I.map σ ≤ b'.I)
    (hκ : ∀ a, κ' a = Ideal.quotientMap b'.I σ (Ideal.map_le_iff_le_comap.1 hI) (κ a)) (Y : SmV k) :
    (schFn Y.q).ptK κ' ⟶ (schFn Y.q).ptK κ where
  app B := TypeCat.ofHom fun z => ⟨(z.1.1.comp (Ideal.quotientMap b'.I σ (Ideal.map_le_iff_le_comap.1 hI)), z.1.2), by
    obtain ⟨⟨f, y⟩, h⟩ := z
    change y ≫ Y.q = _ at h
    change y ≫ Y.q = _
    rw [h]
    congr 2
    ext a
    simp [hκ]⟩
  naturality B B' φ := by
    ext z
    rfl
def baseChange {b' : Base} {ht' : b'.t = 1} {κ' : k →+* b'.R ⧸ b'.I} (σ : b.R →+* b'.R) (hp : b.p = b'.p)
    (hD : IsDPMorphism b.γ b'.γ σ) (hκ : ∀ a, κ' a = Ideal.quotientMap b'.I σ (Ideal.map_le_iff_le_comap.1 hD.1) (κ a))
    (Y : SmV k) (n : ℕ) : Hc b ht κ Y n →ₛₗ[σ] Hc b' ht' κ' Y n :=
  (omMor (crMor (ht := ht) (ht' := ht') σ hp hD (basePt b κ σ hD.1 hκ Y) (fun _ _ _ => rfl)) σ (fun _ => rfl)).pull n
omit [Field k] in

def degZ [Field k] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of k)) : ℕ :=
  letI : Algebra k Γ(Z, ⊤) := ((f.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
  Module.finrank k Γ(Z, ⊤)
def GysinAx (cl : ∀ (Y : SmV k) (Z : Scheme.{0}) (_ : Z ⟶ Y.X) (c : ℕ), Hc b ht κ Y (2 * c))
    (tr : ∀ Y : SmV k, Hc b ht κ Y (2 * Y.d) →ₗ[b.R] b.R) : Prop :=

  (∀ Y : SmV k, cl Y Y.X (𝟙 _) 0 = one b ht κ Y) ∧

  (∀ (Y Y' : SmV k) (u : Y'.X ⟶ Y.X) (hu : u ≫ Y.q = Y'.q) (Z Z' : Scheme.{0}) (i : Z ⟶ Y.X) (i' : Z' ⟶ Y'.X)
      (u' : Z' ⟶ Z) (c : ℕ), IsClosedImmersion i → c ≤ Y.d → SmoothOfRelativeDimension (Y.d - c) (i ≫ Y.q) →
      IsPullback u' i' i u → c ≤ Y'.d → SmoothOfRelativeDimension (Y'.d - c) (i' ≫ Y'.q) →
      pull b ht κ u hu (2 * c) (cl Y Z i c) = cl Y' Z' i' c) ∧

  (∀ (Y : SmV k) (Z Z' W : Scheme.{0}) (i : Z ⟶ Y.X) (i' : Z' ⟶ Y.X) (j : W ⟶ Y.X) (a : W ⟶ Z) (a' : W ⟶ Z') (c c' : ℕ),
      IsClosedImmersion i → IsClosedImmersion i' → c + c' ≤ Y.d →
      SmoothOfRelativeDimension (Y.d - c) (i ≫ Y.q) → SmoothOfRelativeDimension (Y.d - c') (i' ≫ Y.q) →
      IsPullback a a' i i' → j = a ≫ i → SmoothOfRelativeDimension (Y.d - (c + c')) (j ≫ Y.q) →
      cup b ht κ (cl Y Z i c) (cl Y Z' i' c') = ((show 2 * (c + c') = 2 * c + 2 * c' by ring) ▸ cl Y W j (c + c'))) ∧

  (∀ (Y : SmV k) (Z : Scheme.{0}) (i : Z ⟶ Y.X), IsClosedImmersion i → IsFinite (i ≫ Y.q) → Etale (i ≫ Y.q) →
      tr Y (cl Y Z i Y.d) = (degZ (i ≫ Y.q) : b.R))
def admitted (b : Base) (κ : k →+* b.R ⧸ b.I) : Prop :=
  Function.Bijective κ ∧ b.p.Prime ∧ IsNilpotent (b.p : b.R)
def G4 : Prop := ∀ (k : Type) [Field k] [Finite k],
  ∃ (cl : ∀ (b : Base) (ht : b.t = 1) (κ : k →+* b.R ⧸ b.I) (Y : SmV k) (Z : Scheme.{0}) (_ : Z ⟶ Y.X) (c : ℕ),
      Hc b ht κ Y (2 * c))
    (tr : ∀ (b : Base) (ht : b.t = 1) (κ : k →+* b.R ⧸ b.I) (Y : SmV k), Hc b ht κ Y (2 * Y.d) →ₗ[b.R] b.R),
    (∀ (b : Base) (ht : b.t = 1) (κ : k →+* b.R ⧸ b.I), admitted b κ → GysinAx (k := k) b ht κ (cl b ht κ) (tr b ht κ)) ∧
    (∀ (b b' : Base) (ht : b.t = 1) (ht' : b'.t = 1) (κ : k →+* b.R ⧸ b.I) (κ' : k →+* b'.R ⧸ b'.I), admitted b κ → admitted b' κ' →
      ∀ (σ : b.R →+* b'.R) (hp : b.p = b'.p) (hD : IsDPMorphism b.γ b'.γ σ)
        (hκ : ∀ a, κ' a = Ideal.quotientMap b'.I σ (Ideal.map_le_iff_le_comap.1 hD.1) (κ a)) (Y : SmV k)
        (x : Hc b ht κ Y (2 * Y.d)), tr b' ht' κ' Y (baseChange b ht κ σ hp hD hκ Y (2 * Y.d) x) = σ (tr b ht κ Y x)) ∧
    (∀ (b b' : Base) (ht : b.t = 1) (ht' : b'.t = 1) (κ : k →+* b.R ⧸ b.I) (κ' : k →+* b'.R ⧸ b'.I), admitted b κ → admitted b' κ' →
      ∀ (σ : b.R →+* b'.R) (hp : b.p = b'.p) (hD : IsDPMorphism b.γ b'.γ σ)
        (hκ : ∀ a, κ' a = Ideal.quotientMap b'.I σ (Ideal.map_le_iff_le_comap.1 hD.1) (κ a))
        (Y : SmV k) (Z : Scheme.{0}) (i : Z ⟶ Y.X) (c : ℕ), IsClosedImmersion i → c ≤ Y.d →
        SmoothOfRelativeDimension (Y.d - c) (i ≫ Y.q) →
        baseChange b ht κ σ hp hD hκ Y (2 * c) (cl b ht κ Y Z i c) = cl b' ht' κ' Y Z i c)
end CompanionTheory.KM.G4


