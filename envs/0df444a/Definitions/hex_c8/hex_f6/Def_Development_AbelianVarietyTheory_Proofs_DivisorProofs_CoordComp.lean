-- Prove2me | Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T10:23:08.187583+00:00
-- url     : https://prove2.me/theorems/c8f6ff28-0df9-4a7b-9c84-2cc45283cbac
-- title:
--   Coord Comp
-- statement:
--   Definitions and structural lemmas for Coord Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordComp.lean

import Mathlib
import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_24.hex_30.Thm_GlobalTheory_EndLoc_IsRAct_toOAct_act
import Theorems.hex_2e.hex_dc.Thm_GlobalTheory_EndLoc_IsRAct_toRingAct_act
import Theorems.hex_ac.hex_d7.Thm_GlobalTheory_HomFixMat_IsPullD_comp
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toOAct_act
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toRingAct_act


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
noncomputable section
namespace GlobalTheory.HomFixUniv
variable {A₀ B₀ X T : Scheme.{0}} {N : LB A₀} {H : LB B₀} {mA mB : ℕ}
def comb (a : Fin mA → LB.Sec N) (φ : X ⟶ A₀) (p : X ⟶ T) (c : Fin mA → Fin mB → Γ(T, ⊤)) (z : X) (q : N.ι)
    (j : Fin mB) : X.presheaf.stalk z :=
  ∑ i, gs p z ⊤ (c i j) * gs φ z (N.U q) ((a i).f q)
def Generates (a : Fin mA → LB.Sec N) (φ : X ⟶ A₀) (p : X ⟶ T) (c : Fin mA → Fin mB → Γ(T, ⊤)) : Prop :=
  ∀ z q, φ z ∈ N.U q → ∃ j, IsUnit (comb a φ p c z q j)
def Proport (a : Fin mA → LB.Sec N) (b : Fin mB → LB.Sec H) (φ : X ⟶ A₀) (p : X ⟶ T) (Ψ : X ⟶ B₀)
    (c : Fin mA → Fin mB → Γ(T, ⊤)) : Prop :=
  ∀ z q k, φ z ∈ N.U q → Ψ z ∈ H.U k → ∀ j j',
    gs Ψ z (H.U k) ((b j).f k) * comb a φ p c z q j' = gs Ψ z (H.U k) ((b j').f k) * comb a φ p c z q j
def gc {R : Type} [CommRing R] (f : X ⟶ Sp R) (z : X) : R →+* X.presheaf.stalk z :=
  (X.presheaf.germ ⊤ z trivial).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)
def Kills {R : Type} [CommRing R] (fB : B₀ ⟶ Sp R) (b : Fin mB → LB.Sec H) (F : MvPolynomial (Fin mB) R) : Prop :=
  ∀ k, MvPolynomial.eval₂Hom (GlobalTheory.AbLaw.cst fB (H.U k)) (fun j => (b j).f k) F = 0
def FormsOK {R : Type} [CommRing R] (a : Fin mA → LB.Sec N) (fB : B₀ ⟶ Sp R) (b : Fin mB → LB.Sec H) (φ : X ⟶ A₀)
    (p : X ⟶ T) (t : T ⟶ Sp R) (c : Fin mA → Fin mB → Γ(T, ⊤)) : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin mB) R), F.IsHomogeneous d → Kills fB b F →
    ∀ z q, φ z ∈ N.U q → MvPolynomial.eval₂Hom (gc (p ≫ t) z) (comb a φ p c z q) F = 0
def IsVal {S : Scheme.{0}} (e : S ⟶ A₀) (u : ∀ z : S, N.ι → (S.presheaf.stalk z)ˣ) (s : LB.Sec N) (α : Γ(S, ⊤)) :
    Prop :=
  ∀ z q, e z ∈ N.U q → gs e z (N.U q) (s.f q) = gs (𝟙 S) z ⊤ α * (u z q).val
def Normal {S : Scheme.{0}} (t : T ⟶ S) (c : Fin mA → Fin mB → Γ(T, ⊤)) (α : Fin mA → Γ(S, ⊤)) (β : Fin mB → Γ(S, ⊤)) :
    Prop :=
  ∀ j, t.appTop (β j) = ∑ i, c i j * t.appTop (α i)
def θ {Rg : Type} [CommRing Rg] (A : Over (Sp Rg)) : A.left ⟶ (topS Rg ⊗ A).left :=
  (lift (Over.homMk (A.hom ≫ (Sp Rg).topIso.inv) (by simp) : A ⟶ topS Rg) (𝟙 A)).left
abbrev fA {Rg : Type} [CommRing Rg] (A : Over (Sp Rg)) : (topS Rg ⊗ A).left ⟶ Sp Rg := (topS Rg ⊗ A).hom
def uFr {Rg : Type} [CommRing Rg] (A : Over (Sp Rg)) [GrpObj A] (L : LB A.left) (k : ℕ)
    (eA : LB.Gen (L.pull (eSec A))) (z : (𝟙_ (Over (Sp Rg))).left) (q : (LPow A L (k : ℤ) (topS Rg)).ι) :
    ((𝟙_ (Over (Sp Rg))).left.presheaf.stalk z)ˣ :=
  (gm (𝟙 _) z _ (eA.s fun _ => q 0)) ^ k
end GlobalTheory.HomFixUniv


