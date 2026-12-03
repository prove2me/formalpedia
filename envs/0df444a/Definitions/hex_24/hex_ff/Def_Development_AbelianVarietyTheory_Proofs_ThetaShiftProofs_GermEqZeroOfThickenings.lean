-- Prove2me | Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T07:06:59.658953+00:00
-- url     : https://prove2.me/theorems/24ff34e2-d53c-54b4-9605-71c244f008e0
-- title:
--   Germ Eq Zero Of Thickenings
-- statement:
--   Definitions and structural lemmas for Germ Eq Zero Of Thickenings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/GermEqZeroOfThickenings.lean

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.FormalValue
section Values
variable {A A' : Type} [CommRing A] [CommRing A'] {X Y : Scheme.{0}}
end Values
section Krull
variable {R : Type} [CommRing R] (I : Ideal R)
end Krull
section Formal
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {S : Type} [CommRing S] {s : Sp S ⟶ Sp R}
abbrev basePt (g : GtPt D.toPre (Over.mk s)) : Sp S ⟶ D.toPre.P.A.left := g.b.left
abbrev coordφ (g : GtPt D.toPre (Over.mk s)) (α : D.toPre.X) : Fin 4 → (Sp S ⟶ D.toPre.P.A.left) :=
  D.toPre.gtφT (Over.mk s) g.b α
abbrev coord (g : GtPt D.toPre (Over.mk s)) (α : D.toPre.X) :
    LB.Gen (LB.LinComb D.toPre.P.L (coordφ g α) DegPre.gtε) := g.s α
def HasCoords (g : GtPt D.toPre (Over.mk s)) (x : Sp S ⟶ G.left) (e : ℕ) {Z : Scheme.{0}} (r : Z ⟶ Sp S)
    (xe : Z ⟶ (thickObj R I e G).left) : Prop :=
  xe ≫ (fstG I e G).left = r ≫ x ∧ xe ≫ (U.gt e).pG.left = r ≫ basePt g ∧
    ∀ χ, LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ ((U.gt e).t χ) xe)
      (LB.pullGen D.toPre.P.L _ _ (coord g χ) r)
def IsFormalPt (J : Ideal S) (g : GtPt D.toPre (Over.mk s)) (x : Sp S ⟶ G.left) : Prop :=
  ∀ e, ∃ xe, HasCoords U g x e (thick S J e) xe
def wVal (e : ℕ) {T : Type} [CommRing T] (xe : Sp T ⟶ (thickObj R I e G).left) (jL : U.LG.L.ι)
    (jM : D.toPre.P.L.ι) : T :=
  valR xe ((D.toPre.P.L.pull (U.gt e).pG.left).U (fun _ => jM) ⊓ (U.LG.L.pull (fstG I e G).left).U (fun _ => jL))
    ((U.w e).s (fun _ => jM, fun _ => jL)).val
def secVal {k : ℕ} (σ : H0 U.LG.L k) (x : Sp S ⟶ G.left) (jL : U.LG.L.ι) : S :=
  valR x (LB.wchart U.LG.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => jL)) (σ.f (fun _ => jL))
def famVal (g : GtPt D.toPre (Over.mk s)) {k : ℕ} {α : D.toPre.X} (t : D.toPre.SecB k α)
    (jf : Fin 4 → D.toPre.P.L.ι) : S :=
  valR (basePt g) (LB.wchart D.toPre.P.L (D.toPre.famφB α) jf) (t.f jf)
def coordVal (g : GtPt D.toPre (Over.mk s)) (α : D.toPre.X) (jt : Fin 4 → D.toPre.P.L.ι) : S :=
  valR (𝟙 (Sp S)) (LB.wchart D.toPre.P.L (coordφ g α) jt) ((coord g α).s jt).val
def CohCharts (g : GtPt D.toPre (Over.mk s)) (α : D.toPre.X) (jM : D.toPre.P.L.ι)
    (jf jt : Fin 4 → D.toPre.P.L.ι) : Prop :=
  ⊤ ≤ basePt g ⁻¹ᵁ LB.wchart D.toPre.P.L (D.toPre.famφB α) jf ∧ ⊤ ≤ LB.wchart D.toPre.P.L (coordφ g α) jt ∧
    CohAll D.toPre.P.L
      (Sum.elim (fun _ : PUnit.{1} => basePt g) (Sum.elim (fun a => basePt g ≫ D.toPre.famφB α a) (coordφ g α)))
      (Sum.elim (fun _ => jM) (Sum.elim jf jt))
def IsTau (J : Ideal S) (x : Sp S ⟶ G.left) (jL : U.LG.L.ι) (jM : D.toPre.P.L.ι) (τ : S) : Prop :=
  ∀ (e : ℕ) (xe : Sp (S ⧸ J ^ (e + 1)) ⟶ (thickObj R I e G).left), xe ≫ (fstG I e G).left = thick S J e ≫ x →
    Ideal.Quotient.mk _ τ * wVal U e xe jL jM = 1
open Classical in

def tau (J : Ideal S) (x : Sp S ⟶ G.left) (jL : U.LG.L.ι) (jM : D.toPre.P.L.ι) : Sˣ :=
  if h : ∃ τ : Sˣ, IsTau U J x jL jM τ then h.choose else 1
variable {U} {g : GtPt D.toPre (Over.mk s)} {x : Sp S ⟶ G.left}
section Tau
variable {J : Ideal S} [IsLocalRing S] [IsAdicComplete J S] {jL jL' : U.LG.L.ι} {jM jM' : D.toPre.P.L.ι}
end Tau
end Formal
end GlobalTheory.FormalValue


