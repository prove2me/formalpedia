-- Prove2me | Definitions.hex_75.hex_15.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FirstIffSecondAndResiduals
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FirstIffSecondAndResiduals
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:14:12.720641+00:00
-- url     : https://prove2.me/theorems/7515e486-b825-5d23-810f-9a19b9310af6
-- title:
--   First Iff Second And Residuals
-- statement:
--   Definitions and structural lemmas for First Iff Second And Residuals, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FirstIffSecondAndResiduals.lean

import Mathlib
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_ae.hex_2c.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UnitaryDetClass
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PushMemHarmK
import Definitions.hex_66.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ColumnMapShift
import Definitions.hex_30.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqOneOfSameClass
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTautologicalMarking
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_80.hex_de.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaIsPrincipal
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_96.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChange
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_1c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLawsStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.RepCompare
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke
section Lattices
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end Lattices
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
section Letters
variable (c : Coeff l) {n : ℕ}
def BadB (E : Type) [Field E] [NumberField E] (bad : ℕ) : Prop :=
  0 < bad ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 2 * discr E → p ∣ bad
end Letters
section Values
variable (Xo : Moduli Dw l) (c : Coeff l)
structure FrameLaws : Prop where
  cover : ChartCoverF Xo c
  test : AllTest Xo c
  bc : ∀ (S T : Type) [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T] (φ : S →ₐ[c.F] T) (y : FrPt Xo c S),
    ∃ z : FrPt Xo c T, FrMap φ y z
def WellDef (nab : NabV Xo c) {n : ℕ} (w : (Fin n → LevQ Dw l) → c.F) (Λ : GenLat E n) (β : c.F) (N : ℕ)
    (P : MvPolynomial (LtN Dw n) c.F) : Prop :=
  (∀ (S : Type) [CommRing S] [Algebra c.F S] (y : FrPt Xo c S), ∃! v, ShortValAt Xo c nab w Λ β N P y v) ∧
  ∀ (S T : Type) [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T] (φ : S →ₐ[c.F] T) (y0 : FrPt Xo c S)
    (y : FrPt Xo c T), FrMap φ y0 y → ∀ v0 v, ShortValAt Xo c nab w Λ β N P y0 v0 →
      ShortValAt Xo c nab w Λ β N P y v → φ v0 = v
def ValueLaws (nab : NabV Xo c) (n : ℕ) : Prop :=
  ∀ (Λ : GenLat E n) (N : ℕ), Λ.Unimod → Λ.TrivAt l.M → Λ.LevOK N l.M →
    ∀ (a : (E →+* ℂ) × ℕ → ℕ) (P : MvPolynomial (LtN Dw n) c.F), P ∈ harmL c Λ a →
      ∀ (w : (Fin n → LevQ Dw l) → c.F) (β : c.F), WellDef Xo c nab w Λ β N P
def Rel (nab : NabV Xo c) {n : ℕ} (w : (Fin n → LevQ Dw l) → c.F) (ζ : c.F) (γ : Matrix (Fin n) (Fin n) E)
    (Λ : GenLat E n) (β : c.F) (Λ' : GenLat E n) (β' : c.F) : Prop :=
  ∀ (N N' : ℕ), Λ.LevOK N l.M → Λ'.LevOK N' l.M →
  ∀ (a : (E →+* ℂ) × ℕ → ℕ) (P : MvPolynomial (LtN Dw n) c.F), P ∈ harmL c Λ a →
  ∀ (S : Type) [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) (v v' : S),
    ShortValAt Xo c nab w Λ β N P y v → ShortValAt Xo c nab w Λ' β' N' (UnitaryAdjointCongruence.pushLet c γ P) y v' →
      v' = algebraMap c.F S ζ * v
instance (K : Type) [Field K] (p : TRing K) : IsReduced p.R := (Ideal.isRadical_iff_quotient_reduced p.I).1 p.rad
variable {Xo c} {nab : NabV Xo c} {n : ℕ}
end Values
section Clauses
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)] {nab : NabV Xo c} {n : ℕ}
variable (Xo c nab n) in

def RootAll : Prop := ∀ bad, BadB E bad → UnitaryDetClass.RootOfUnityChange Xo c nab n bad
variable (Xo c nab) in

def DatumMoveAt (bad : ℕ) (Λ : GenLat E n) (γ : Matrix (Fin n) (Fin n) E) : Prop :=
  ∃ (γ₀ : Matrix (Fin n) (Fin n) E) (β₀ β₀' ζ : c.F) (N₀ N₀' : ℕ),
    UnitaryAdjointCongruence.IsUnitaryM γ₀ ∧ (UnitaryAdjointCongruence.actLat γ₀ Λ).TrivAt bad ∧
    (∀ v ∈ Λ.La, UnitaryAdjointCongruence.CongAt l.M (γ.mulVec v) (γ₀.mulVec v)) ∧
    UnitaryAdjointCongruence.IsBeta Dw c Λ β₀ ∧ UnitaryAdjointCongruence.IsBeta Dw c (UnitaryAdjointCongruence.actLat γ₀ Λ) β₀' ∧
    Λ.LevOK N₀ l.M ∧ (UnitaryAdjointCongruence.actLat γ₀ Λ).LevOK N₀' l.M ∧ (∃ k : ℕ, 0 < k ∧ ζ ^ k = 1) ∧
    ∀ (w : (Fin n → LevQ Dw l) → c.F), UnitaryAdjointCongruence.FixesDatum c γ w →
    ∀ (a : (E →+* ℂ) × ℕ → ℕ) (P : MvPolynomial (LtN Dw n) c.F), P ∈ harmL c Λ a →
    ∀ (S : Type) [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) (v v' : S),
      ShortValAt Xo c nab w Λ β₀ N₀ P y v →
      ShortValAt Xo c nab w (UnitaryAdjointCongruence.actLat γ₀ Λ) β₀' N₀' (UnitaryAdjointCongruence.pushLet c γ₀ P) y v' → v' = algebraMap c.F S ζ * v
variable (Xo c nab n) in

def DatumMove : Prop :=
  UnitaryAdjointCongruence.HidaSetting Xo c nab n → ∀ bad, UnitaryAdjointCongruence.BadOK l bad → ∀ (Λ : GenLat E n) (γ : Matrix (Fin n) (Fin n) E),
    Λ.Unimod → UnitaryAdjointCongruence.IsUnitaryM γ → Λ.TrivAt bad → (UnitaryAdjointCongruence.actLat γ Λ).TrivAt bad → DatumMoveAt Xo c nab bad Λ γ
end Clauses
section Cover
variable {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
end Cover
section Main
variable [StarRing (𝓞 E)] (Dw) (n : ℕ)
def Background : Prop :=
  ∀ (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (nab : NabV Xo c), IsNab Xo c nab → ValueLaws Xo c nab n
variable {Dw n}
end Main
end GlobalTheory.RepCompare


