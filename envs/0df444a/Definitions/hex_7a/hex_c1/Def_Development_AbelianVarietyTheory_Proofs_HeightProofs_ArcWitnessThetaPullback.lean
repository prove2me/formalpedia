-- Prove2me | Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessThetaPullback
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessThetaPullback
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:02:08.725503+00:00
-- url     : https://prove2.me/theorems/7ac14f15-6d6f-53ae-b921-1aaab19a23a4
-- title:
--   Arc Witness Theta Pullback
-- statement:
--   Definitions and structural lemmas for Arc Witness Theta Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ArcWitnessThetaPullback.lean

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.ArcQ.ThetaAlongCmp
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
def Comparison₂ {V : Type} [CommRing V] {x : Sp V ⟶ Xo.X} {G : SAB H (Sp V)} {B : Scheme.{0}} {t : SAB H B} {f : Sp V ⟶ B}
    (m1 : SABMap G Xo.univ.t x) (m2 : SABMap G t f) (θ : LB.Sec t.PP.L) (s : LB.Sec (PPx x)) : Prop :=
  ∃ (w1 : LB.Iso G.PP.L (Xo.univ.t.PP.L.pull m1.φ)) (w2 : LB.Iso G.PP.L (t.PP.L.pull m2.φ)) (σ : LB.Sec G.PP.L),
    RigIso m1 w1 ∧ RigIso m2 w2 ∧ SecRel m1 w1 s σ ∧
    ∀ (Z : Scheme.{0}) (r : Z ⟶ G.G.left) (z : Z) j k, m2.φ (r z) ∈ t.PP.L.U j → r z ∈ G.PP.L.U k →
      gs (r ≫ m2.φ) z _ (θ.f j) = (gw w2 r z j k).val * gs r z _ (σ.f k)
section Comparison₂
variable {V : Type} [CommRing V] {x : Sp V ⟶ Xo.X} {G : SAB H (Sp V)} {B : Scheme.{0}} {t : SAB H B} {f : Sp V ⟶ B}
  (m1 : SABMap G Xo.univ.t x) (m2 : SABMap G t f) (θ : LB.Sec t.PP.L) (s : LB.Sec (PPx x))
end Comparison₂
section FirstPower
variable {X : Scheme.{0}} {L : LB X}
end FirstPower
section Core
variable {V : Type} [CommRing V] {x : Sp V ⟶ Xo.X} {G : SAB H (Sp V)} {B B₁ B₂ : Scheme.{0}} {t : SAB H B}
  {t₁ : SAB H B₁} {T : SAB H B₂} {f : Sp V ⟶ B} {p : B₁ ⟶ Xo.X} {q : B₁ ⟶ B₂} {χ : B ⟶ B₂} {u : Sp V ⟶ B₁}
  (m1 : SABMap G Xo.univ.t x) (m2 : SABMap G t f) (n0 : SABMap t₁ Xo.univ.t p) (n1 : SABMap t₁ T q)
  (n2 : SABMap t T χ) (m : SABMap G t₁ u)
def Thru (w₀ : LB.Iso t₁.PP.L (Xo.univ.t.PP.L.pull n0.φ)) (w₁ : LB.Iso t₁.PP.L (T.PP.L.pull n1.φ))
    (w₂ : LB.Iso t.PP.L (T.PP.L.pull n2.φ)) (θ : LB.Sec t.PP.L) (s : LB.Sec (PPx x)) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ G.G.left) (z : Z) (j : T.PP.L.ι) (k : t.PP.L.ι) (k₁ : t₁.PP.L.ι)
    (j₀ : Xo.univ.t.PP.L.ι), n1.φ (m.φ (r z)) ∈ T.PP.L.U j → m2.φ (r z) ∈ t.PP.L.U k →
    m.φ (r z) ∈ t₁.PP.L.U k₁ → m1.φ (r z) ∈ Xo.univ.t.PP.L.U j₀ →
    (gw w₁ (r ≫ m.φ) z j k₁).val * gs (r ≫ toGx m1) z _ (s.f (fun _ => j₀)) =
      (gw w₀ (r ≫ m.φ) z j₀ k₁).val * (gw w₂ (r ≫ m2.φ) z j k).val * gs (r ≫ m2.φ) z _ (θ.f k)
def OnOpens (L : RigLB t.G) (g₁ : Gx x ⟶ t₁.G.left) (g₂ : Gx x ⟶ t.G.left)
    (w₀ : LB.Iso t₁.PP.L (Xo.univ.t.PP.L.pull n0.φ)) (w₁ : LB.Iso t₁.PP.L (T.PP.L.pull n1.φ))
    (w₂ : LB.Iso L.L (T.PP.L.pull n2.φ)) (σ : Out.H0 L.L 1) (s : LB.Sec (PPx x)) : Prop :=
  ∀ (j : T.PP.L.ι) (k : L.L.ι) (k₁ : t₁.PP.L.ι) (j₀ : Xo.univ.t.PP.L.ι) (U : (Gx x).Opens)
    (h₀ : U ≤ g₁ ⁻¹ᵁ (LB.div (Xo.univ.t.PP.L.pull n0.φ) t₁.PP.L).U (fun _ => j₀, k₁))
    (h₁ : U ≤ g₁ ⁻¹ᵁ (LB.div (T.PP.L.pull n1.φ) t₁.PP.L).U (fun _ => j, k₁))
    (h₂ : U ≤ g₂ ⁻¹ᵁ (LB.div (T.PP.L.pull n2.φ) L.L).U (fun _ => j, k))
    (h₃ : U ≤ g₂ ⁻¹ᵁ LB.wchart L.L (fun _ : Fin 1 => 𝟙 t.G.left) (fun _ => k))
    (h₄ : U ≤ (PPx x).U (fun _ => j₀)),
    (g₁.appLE _ _ h₁).hom (w₁.s (fun _ => j, k₁)).val * resG _ h₄ (s.f (fun _ => j₀)) =
      (g₁.appLE _ _ h₀).hom (w₀.s (fun _ => j₀, k₁)).val * (g₂.appLE _ _ h₂).hom (w₂.s (fun _ => j, k)).val *
        (g₂.appLE _ _ h₃).hom (σ.f (fun _ => k))
end Core
end GlobalTheory.ArcQ.ThetaAlongCmp
namespace GlobalTheory.ArcQ
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ
end GlobalTheory.ArcQ


