-- Prove2me | Definitions.hex_42.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GermLinearPartCoordinatePointZero
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_GermLinearPartCoordinatePointZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:19:52.902368+00:00
-- url     : https://prove2.me/theorems/421e897c-438f-4e2b-bd04-def4fcab5131
-- title:
--   Germ Linear Part Coordinate Point Zero
-- statement:
--   Definitions and structural lemmas for Germ Linear Part Coordinate Point Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/GermLinearPartCoordinatePointZero.lean

import Mathlib
import Definitions.hex_61.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_AdjointCanonicalGauge
import Definitions.hex_72.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_LogExpAdaptedGauge
import Definitions.hex_fe.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_PderivSecondEvFirstPointEqZero
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcAdd
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BetaHSumSmulRight
import Definitions.hex_f5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalCompApplyEqMvPowerSeriesSubst
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_apply
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_symm_apply
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inl
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inr


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.GermDerivativeLinearMaps
section Calc
variable {k : Type} [CommRing k] {d : ℕ}
end Calc
section Log
variable {k : Type} [CommRing k] [Algebra ℚ k] {d : ℕ}
end Log
section Predicates
variable {C : Type} [NormedField C] [IsUltrametricDist C] {d : ℕ}
end Predicates
section Predicates2
variable {R : Type} [CommRing R] {d : ℕ} (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k]
  {O : Type} [CommRing O] [StarRing O]
def comap {O' : Type} [CommRing O'] [StarRing O'] (f : O' →+* O) (hf : ∀ a, f (star a) = star (f a))
    (B : FB R d O) : FB R d O' :=
  { B with
    A :=
      { act := fun a => B.A.act (f a)
        const := fun a => B.A.const (f a)
        hom := fun a => B.A.hom (f a)
        add_act := fun a b => by rw [map_add, B.A.add_act]
        mul_act := fun a b => by rw [map_mul, B.A.mul_act]
        one_act := by rw [map_one, B.A.one_act] }
    ad := fun a => B.ad (f a)
    adjoint_zero_fst := fun a => B.adjoint_zero_fst (f a)
    adjoint_zero_snd := fun a => B.adjoint_zero_snd (f a)
    adjoint_compat_left := fun a => by simpa only [hf] using B.adjoint_compat_left (f a)
    adjoint_compat_right := fun a => by simpa only [hf] using B.adjoint_compat_right (f a)
    ad_one := by simpa only [map_one] using B.ad_one
    ad_mul := fun a b => by simpa only [hf, map_mul] using B.ad_mul (f a) (f b)
    ad_add := fun a b => by simpa only [hf, map_add] using B.ad_add (f a) (f b)
    ad_sy := fun a => by simpa only [hf] using B.ad_sy (f a) }
end Predicates2
section Letters
variable {C : Type} [NormedField C] [IsUltrametricDist C] [CharZero C]
  {E : Type} [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)] {d : ℕ}
end Letters
section Frame
variable {C : Type} [NormedField C] [IsUltrametricDist C] [CharZero C]
  {E : Type} [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)] {d : ℕ}
def ColumnBody (g : ℕ) (B : FB (LogExpAdaptedGauge.Ints C) d (𝓞 E)) (ε : Pt C 1 d) (h : PS C 2 d) (w0 : 𝓞 E)
    (u : PS (LogExpAdaptedGauge.Ints C) 2 d) : Prop :=
    ∀ n : ℕ, IsUnit (LogExpAdaptedGauge.colProd B u w0 n) ∧ ∃ hL : PS C n d, constantCoeff hL = 0 ∧
      FB.toK C (LogExpAdaptedGauge.colProd B u w0 n) * FB.expS C (LogExpAdaptedGauge.colSum C B h w0 n) = FB.expS C hL ∧
      ∀ (U : Matrix (Fin d) (Fin d) (LogExpAdaptedGauge.Ints C)) (ty : Fin d → (E →+* C)), LogExpAdaptedGauge.IsAdapted B U ty →
        LogExpAdaptedGauge.IntBelow g (LogExpAdaptedGauge.inChart (LogExpAdaptedGauge.letterChart ε U) hL) ∧
        ∀ m : Fin n × Fin d →₀ ℕ, coeff m (LogExpAdaptedGauge.inChart (LogExpAdaptedGauge.letterChart ε U) hL) ≠ 0 →
          3 ≤ LogExpAdaptedGauge.degTot m ∧
          ∃ (i : Fin n) (a b : Fin d), (∀ p, m p ≠ 0 → p.1 = i ∧ (ty p.2 = ty a ∨ ty p.2 = ty b)) ∧
            m (i, a) ≠ 0 ∧ m (i, b) ≠ 0 ∧ ty b = LogExpAdaptedGauge.conjType (ty a)
def ColumnFrameFor (g : ℕ) (B : FB (LogExpAdaptedGauge.Ints C) d (𝓞 E)) (ε : Pt C 1 d) (h : PS C 2 d) (w0 : 𝓞 E) : Prop :=
  ∃ u : PS (LogExpAdaptedGauge.Ints C) 2 d,
    ev (n := 1) ![0, pt (LogExpAdaptedGauge.Ints C) d 0] u = 1 ∧ ev (n := 1) ![pt (LogExpAdaptedGauge.Ints C) d 0, 0] u = 1 ∧
    ColumnBody g B ε h w0 u
def TwoPoint (B : FB (LogExpAdaptedGauge.Ints C) d (𝓞 E)) (ε : Pt C 1 d) (h : PS C 2 d) (u : PS (LogExpAdaptedGauge.Ints C) 2 d) : Prop :=
  ∃ h₂ : PS C 2 d, ev (n := 1) ![0, pt C d 0] h₂ = 0 ∧ ev (n := 1) ![pt C d 0, 0] h₂ = 0 ∧
    FB.toK C u * FB.expS C h = FB.expS C h₂ ∧
    ∀ (U : Matrix (Fin d) (Fin d) (LogExpAdaptedGauge.Ints C)) (ty : Fin d → (E →+* C)), LogExpAdaptedGauge.IsAdapted B U ty →
      bilinPart C (LogExpAdaptedGauge.inChart (LogExpAdaptedGauge.letterChart ε U) h₂) = 0 ∧
      ∀ m : Fin 2 × Fin d →₀ ℕ, coeff m (LogExpAdaptedGauge.inChart (LogExpAdaptedGauge.letterChart ε U) h₂) ≠ 0 →
        ∃ τ : E →+* C, (∀ i, m (0, i) ≠ 0 → ty i = τ) ∧ (∀ j, m (1, j) ≠ 0 → ty j = LogExpAdaptedGauge.conjType τ)
end Frame
def ColumnFrame : Prop :=
  ∀ (g : ℕ), g.Prime → Odd g →
  ∀ (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C],
    ‖(g : C)‖ < 1 →
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)],
    (∀ a : 𝓞 E, ((star a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)) → LogExpAdaptedGauge.SplitsCompletely g E →
  ∀ (d : ℕ) (B : FB (LogExpAdaptedGauge.Ints C) d (𝓞 E)) (ℓ ε : Pt C 1 d), LogExpAdaptedGauge.IsLogExp C B.G ℓ ε →
  ∀ w0 : 𝓞 E, w0 + star w0 = 1 → ∃ h : PS C 2 d, LogExpAdaptedGauge.IsAdjGauge C B h ∧ ColumnFrameFor g B ε h w0
def UniformFrame : Prop :=
  ∀ (g : ℕ), g.Prime → Odd g →
  ∀ (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C],
    ‖(g : C)‖ < 1 →
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)],
    (∀ a : 𝓞 E, ((star a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)) → LogExpAdaptedGauge.SplitsCompletely g E →
  ∀ (d : ℕ) (B : FB (LogExpAdaptedGauge.Ints C) d (𝓞 E)) (ℓ ε : Pt C 1 d), LogExpAdaptedGauge.IsLogExp C B.G ℓ ε →
  ∃ h : PS C 2 d, LogExpAdaptedGauge.IsAdjGauge C B h ∧ ∃ u : PS (LogExpAdaptedGauge.Ints C) 2 d,
    ev (n := 1) ![0, pt (LogExpAdaptedGauge.Ints C) d 0] u = 1 ∧ ev (n := 1) ![pt (LogExpAdaptedGauge.Ints C) d 0, 0] u = 1 ∧
    TwoPoint B ε h u ∧ ∀ w0 : 𝓞 E, w0 + star w0 = 1 → ColumnBody g B ε h w0 u
end GlobalTheory.GermDerivativeLinearMaps


