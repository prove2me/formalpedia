-- Prove2me | Definitions.hex_34.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TypingsAgree
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_TypingsAgree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:56:06.234797+00:00
-- url     : https://prove2.me/theorems/341121fc-c8f4-5d1e-981c-bc4f2f7e7444
-- title:
--   Typings Agree
-- statement:
--   Definitions and structural lemmas for Typings Agree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TypingsAgree.lean

import Mathlib
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_f2.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ClosedPointWeilPower
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_65.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ConjugateKernelCount
import Definitions.hex_97.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValPowGen
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj IsLocalRing NumberField
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TorsionFactsCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateKernelCount
section Operators
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
def cUnit (ζ : F) (hζ : ζ ≠ 0) : Γ((TF (R := R) F).left, ⊤)ˣ :=
  ((Ne.isUnit hζ).map (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom).unit
end Operators
section Data
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  (D : DegData V (maximalIdeal V)) (F : Type) [Field F] [Algebra (FractionRing V) F]
def FinOrdConcl (k : ℕ) : Prop :=
  ∀ (p : QkPt D.toPre F k)
    (w : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p.g.b) (DegPre.lineε k))),
    w.IsGen → ∃ ζ : F, ζ ≠ 0 ∧ FinOrd D F k p w ζ
def FrameConcl (Q : D.toPre.X → ℤ) (v : AddValuation F (WithTop ℚ)) (N : ℕ) (s₀ : Fam D.toPre F (1 * N)) : Prop :=
  ∀ r : ℚ, NuGe D Q F v (1 * N) s₀ r → ((r + (Q 0 : ℚ) / (1 : ℕ) : ℚ) : WithTop ℚ) ≤ v 1
end Data
section Unif
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {t : SAB H (Sp V)}
  (P : PELUnif (maximalIdeal V) t) (F : Type) [Field F] [Algebra (FractionRing V) F]
def EnumConcl (α : 𝓞 E) (N : ℕ) : Prop :=
  letI := H.starRing
  ∃ (p : Fin (N ^ P.A.g) → QkPt P.D.toPre F (1 * N)) (x : Fin (N ^ P.A.g) → (TFK (R := V) F ⟶ P.A.A)),
    (∀ b, P.ToA F (1 * N) (p b) (x b)) ∧ (∀ b, x b ≫ P.oA.act (star α) = 1) ∧ Function.Injective x ∧
    ∀ y : TFK (R := V) F ⟶ P.A.A, y ≫ P.oA.act (star α) = 1 → ∃ b, x b = y
def CanonConcl (α : 𝓞 E) (N : ℕ) (s₀ : Fam P.D.toPre F (1 * N)) : Prop :=
  letI := H.starRing
  ∀ (p : QkPt P.D.toPre F (1 * N)) (x : TFK (R := V) F ⟶ P.A.A), P.ToA F (1 * N) p x →
    x ≫ P.oA.act α = 1 →
    ∃ w : LB.Gen (LB.LinComb P.D.toPre.P.L (DegPre.lineφ P.D.toPre F p.g.b) (DegPre.lineε (1 * N))),
      w.IsGen ∧ FinOrd P.D F (1 * N) p w 1 ∧ PhiRel P.D.toPre F (1 * N) p w s₀ s₀
def PairConcl (α : 𝓞 E) (N : ℕ) : Prop :=
  letI := H.starRing
  ∀ (x x' : TFK (R := V) F ⟶ P.A.A), x ≫ P.oA.act (star α) = 1 → x' ≫ P.oA.act (star α) = 1 → x ≠ x' →
    ∃ z : TFK (R := V) F ⟶ P.A.A, z ≫ P.oA.act α = 1 ∧
      ∃ c c' : Γ((TFK (R := V) F).left, ⊤)ˣ,
        WeilIs P.A.A P.A.L N z x c ∧ WeilIs P.A.A P.A.L N z x' c' ∧ c ≠ c'
end Unif
end GlobalTheory.TorsionFactsCompare


