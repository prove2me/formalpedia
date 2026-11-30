-- Prove2me | Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
-- name    : Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:20:11.830747+00:00
-- url     : https://prove2.me/theorems/c8e03df9-3398-44e4-8ddf-a8f4a2860a94
-- title:
--   Constant Theta Deformation Zero
-- statement:
--   Definitions and structural lemmas for Constant Theta Deformation Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/TorsionEndomorphisms/ConstantThetaDeformationZero.lean

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
section Defs
variable {X : Scheme.{0}} {R : Type} [CommRing R]
def IsRatioFamily {H : LB X} {m : ℕ} (s : Fin (m + 1) → H.Sec) (i : Fin (m + 1))
    (r : Fin (m + 1) → Γ(X, Out.nonzeroLocus (s i))) : Prop :=
  ∀ j k, resG X (inf_le_right : Out.nonzeroLocus (s i) ⊓ H.U k ≤ H.U k) ((s j).f k) =
    resG X (inf_le_left : Out.nonzeroLocus (s i) ⊓ H.U k ≤ Out.nonzeroLocus (s i)) (r j) *
      resG X (inf_le_right : Out.nonzeroLocus (s i) ⊓ H.U k ≤ H.U k) ((s i).f k)
def vanishingForms (f : X ⟶ Sp R) {H : LB X} {m : ℕ} (s : Fin (m + 1) → H.Sec) (d : ℕ) :
    Set (MvPolynomial (Fin (m + 1)) R) :=
  {F | F.IsHomogeneous d ∧ ∀ k, MvPolynomial.eval₂Hom (AbLaw.cst f (H.U k)) (fun j => (s j).f k) F = 0}
def IsCutOutInDegree (f : X ⟶ Sp R) {H : LB X} {m : ℕ} (s : Fin (m + 1) → H.Sec) (d : ℕ) : Prop :=
  ∀ (i : Fin (m + 1)) (r : Fin (m + 1) → Γ(X, Out.nonzeroLocus (s i))), IsRatioFamily s i r →
    ∀ p : MvPolynomial (Fin (m + 1)) R, MvPolynomial.eval₂Hom (AbLaw.cst f _) r p = 0 →
      p ∈ Ideal.span (insert (MvPolynomial.X i - 1) (vanishingForms f s d))
abbrev epsRed (K : Type) [CommRing K] : DualNumber K →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom
def HasConstantThetaPt (P : Out.PolAV (Sp (DualNumber R))) (q : ℕ) {ze : Γ(Sp (DualNumber R), ⊤)ˣ}
    (lev : Out.Level P (q ^ 2) ze) : Prop :=
  ∃ c : (Fin (2 * P.g) → ZMod (q ^ 2)) → R,
    Out.IsThetaPt P q lev.toPt
      (fun a => (Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).inv.hom (algebraMap R (DualNumber R) (c a)))
def IsConstantFamily (P : Out.PolAV (Sp (DualNumber R))) (P₀ : Out.PolAV (Sp R)) (φ : P₀.A.left ⟶ P.A.left)
    {I : Type} (x : I → (Out.baseOver (Sp (DualNumber R)) ⟶ P.A)) : Prop :=
  ∃ ψ : P.A.left ⟶ P₀.A.left, IsPolFibre (algebraMap R (DualNumber R)) P₀ P ψ ∧ φ ≫ ψ = 𝟙 _ ∧
    ∀ (i : I) (x₀ : Out.baseOver (Sp R) ⟶ P₀.A), x₀.left ≫ φ = spMap (epsRed R) ≫ (x i).left →
      (x i).left ≫ ψ = spMap (algebraMap R (DualNumber R)) ≫ x₀.left
end Defs
def ConstantThetaDeformationSt : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n k j N N' d₀ : ℕ), n.Prime → Odd n → (n : K) ≠ 0 → 2 ≤ k →
    N = (n ^ k) ^ 2 → N' = n ^ j * N →
  ∀ (P : Out.PolAV (Sp (DualNumber K))) (ze : Γ(Sp (DualNumber K), ⊤)ˣ) (lev : Out.Level P (N' ^ 2) ze)
    (P₀ : Out.PolAV (Sp K)) (φ : P₀.A.left ⟶ P.A.left), IsPolFibre (epsRed K) P P₀ φ →
  ∀ (m : ℕ) (s : Fin (m + 1) → (lbPow P₀.L N).Sec), AbLaw.VeryAmpleBy P₀.A.hom (lbPow P₀.L N) s →
    IsCutOutInDegree P₀.A.hom s d₀ → N ^ P.g * P.g.factorial * d₀ < N' ^ 2 →
    HasConstantThetaPt P N' lev → IsConstantFamily P P₀ φ lev.pt
section CutOut
open MvPolynomial
variable {X : Scheme.{0}} {R : Type} [CommRing R] {H : LB X} {m : ℕ}
def ThetaDeform.germAt (y : X) (U : X.Opens) (h : y ∈ U) : Γ(X, U) →+* X.presheaf.stalk y :=
  (X.presheaf.germ U y h).hom
variable {s : Fin (m + 1) → H.Sec} {i : Fin (m + 1)} {r : Fin (m + 1) → Γ(X, Out.nonzeroLocus (s i))}
end CutOut
section Families
variable {R : Type} [CommRing R]
end Families
section Point
end Point
section Zero
open Out Out.Inh Out.InhVV
def ThetaDeform.zeroLevel (S : Scheme.{0}) (q : ℕ) (ze : Γ(S, ⊤)ˣ) (h : IsPrimitiveRoot ze q) :
    Out.Level (zeroPolAV S) q ze where
  pt i := i.elim0
  prim := h
  torsion i := i.elim0
  indep _ _ _ _ _ _ _ := funext fun i => i.elim0
  span _ _ _ _ _ _ := ⟨fun i => i.elim0, toUnit_unique _ _⟩
  pairing i := i.elim0
section Ones
variable {X Y Z : Scheme.{0}} (L : LB X) {K K' : Type} [Fintype K] [Fintype K'] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
  {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ} {t : LB.Gen (LB.LinComb L φ ε)} {t' : LB.Gen (LB.LinComb L φ' ε')}
end Ones
end Zero
end GlobalTheory


