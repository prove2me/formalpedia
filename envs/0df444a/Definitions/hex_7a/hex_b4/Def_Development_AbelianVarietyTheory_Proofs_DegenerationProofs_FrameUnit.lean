-- Prove2me | Definitions.hex_7a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FrameUnit
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FrameUnit
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:20:59.007098+00:00
-- url     : https://prove2.me/theorems/7ab4d679-ad52-5213-addb-9277726a7fa5
-- title:
--   Frame Unit
-- statement:
--   Definitions and structural lemmas for Frame Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/FrameUnit.lean

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.ZH.ZHPre
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω} {U₀ : M.Z.Opens} (Q : ZHPre ρ M U₀)
abbrev LOne : LB Q.G.left := LB.LinComb Q.L.L (K := Fin 1) (fun _ => 𝟙 Q.G.left) (fun _ => 1)
abbrev SecFam (N : M.Z.Opens) : Type := ∀ j, Γ(Q.G.left, Q.G.hom ⁻¹ᵁ N ⊓ Q.LOne.U j)
abbrev ThMul (c : Ω) (N : M.Z.Opens) (σ : Q.SecFam N) : Prop :=
  GenVal ρ M U₀ Q.u₀ Q.G Q.φ Q.L.L Q.w 1 (fun _ : Unit => ρ.th₁) (fun _ => c) _ σ
abbrev FibNe (N : M.Z.Opens) (σ : Q.SecFam N) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ M.Z), Set.range x ⊆ N →
    ∃ (g : Sp K ⟶ Q.G.left) (j : _), g ≫ Q.G.hom = x ∧ valF g _ (σ j) ≠ 0
abbrev ExtPt (a : S.Gam) (W : M.Z.Opens) (h : W.toScheme ⟶ Q.G.left) : Prop :=
  h ≫ Q.G.hom = W.ι ∧
  ∀ (x : Sp Ω ⟶ W.toScheme) (x' : Sp Ω ⟶ pullback ρ.P.A.hom Q.u₀), x ≫ W.ι = M.pt → x' ≫ Q.φ ≫ Q.G.hom = M.pt →
    x' ≫ pullback.fst _ _ = spMap S.R.val.toRingHom ≫ (ρ.pt a).left → x ≫ h = x' ≫ Q.φ
def MulRel (n : ℕ)
    (α : LB.Gen (LB.LinComb ρ.P.L (K := Fin 2) ![𝟙 ρ.P.A.left, (mulA ρ.P.A n).left] ![(n : ℤ) ^ 2, -1]))
    (κ : LB.Gen (LB.LinComb Q.L.L (K := Fin 2) ![𝟙 Q.G.left, (mulA Q.G n).left] ![(n : ℤ) ^ 2, -1])) : Prop :=
  ∀ (K : Type) [Field K] (g g' : Sp K ⟶ pullback ρ.P.A.hom Q.u₀) (jP jP' : ρ.P.L.ι) (jL jL' : Q.L.L.ι),
    g' ≫ pullback.fst _ _ = g ≫ pullback.fst _ _ ≫ (mulA ρ.P.A n).left →
    g' ≫ pullback.snd _ _ = g ≫ pullback.snd _ _ →
    Set.range (g ≫ pullback.fst ρ.P.A.hom Q.u₀) ⊆ ρ.P.L.U jP → Set.range (g ≫ Q.φ) ⊆ Q.L.L.U jL →
    Set.range (g' ≫ pullback.fst ρ.P.A.hom Q.u₀) ⊆ ρ.P.L.U jP' → Set.range (g' ≫ Q.φ) ⊆ Q.L.L.U jL' →
    valF (g ≫ pullback.fst ρ.P.A.hom Q.u₀) _ (α.s ![jP, jP']).val *
        valF g' _ (Q.w.s (fun _ => jP', fun _ => jL')).val =
      valF g _ (Q.w.s (fun _ => jP, fun _ => jL)).val ^ (n ^ 2) * valF (g ≫ Q.φ) _ (κ.s ![jL, jL']).val
def FrameUnit (a : S.Gam) (W : M.Z.Opens) (h : W.toScheme ⟶ Q.G.left) (w : W.toScheme) : Prop :=
  ∀ (jP : ρ.P.L.ι) (jL : Q.L.L.ι) (x' : Sp Ω ⟶ pullback ρ.P.A.hom Q.u₀) (e : Ω), h w ∈ Q.L.L.U jL →
    x' ≫ Q.φ ≫ Q.G.hom = M.pt → x' ≫ pullback.fst _ _ = spMap S.R.val.toRingHom ≫ (ρ.pt a).left →
    Set.range (x' ≫ pullback.fst ρ.P.A.hom Q.u₀) ⊆ ρ.P.L.U jP →
    e = valF (X := (baseOver (Sp S.R)).left) (spMap S.R.val.toRingHom) _ ((ρ.fr a).s fun _ => jP).val /
      valF x' _ (Q.w.s (fun _ => jP, fun _ => jL)).val →
    e ≠ 0 ∧ e ∈ M.O (W.ι w) ∧ e⁻¹ ∈ M.O (W.ι w)
def TestFac {p : ℕ} [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z) {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀)
    (jV : u.V →+* OO p) (yV : Sp u.V ⟶ M.Z) (yK : Sp (FractionRing u.V) ⟶ U₀.toScheme) : Prop :=
  (∀ x, (jV x : PadicAlgCl p) = algebraMap (FractionRing u.V) _ (algebraMap u.V (FractionRing u.V) x)) ∧
    spMap jV ≫ yV = y ∧ yK ≫ U₀.ι = jK u.V ≫ yV ∧ yK ≫ Q.u₀ = spMap u.yK
def TestMap {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀)
    (yV : Sp u.V ⟶ M.Z) (yK : Sp (FractionRing u.V) ⟶ U₀.toScheme) (F : u.G.left ⟶ Q.G.left)
    (ψ : pullback u.G.hom (jK u.V) ⟶ pullback ρ.P.A.hom Q.u₀) : Prop :=
  IsGrpPullback u.G Q.G yV F ∧ ψ ≫ pullback.fst _ _ = u.U.gen.hom.left ≫ u.φ ∧
    ψ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ yK ∧ ψ ≫ Q.φ = pullback.fst _ _ ≫ F
end GlobalTheory.ZH.ZHPre
end


