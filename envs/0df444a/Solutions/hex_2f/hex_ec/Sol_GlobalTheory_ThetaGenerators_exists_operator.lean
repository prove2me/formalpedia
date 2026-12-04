-- Prove2me | solution 1 for GlobalTheory.ThetaGenerators.exists_operator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:39:08.615213+00:00
-- url     : https://prove2.me/submissions/2c330ec9-e26a-4524-b9f2-aa0e9cffab37

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StalkMapInjectiveOfFlat
import Definitions.hex_2e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisation
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShiftedNormalisation
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGenMul
import Definitions.hex_a6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPowMulEqOne
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_06.hex_40.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OperatorOnPullbackEqSum
import Theorems.hex_33.hex_f1.Thm_GlobalTheory_ThetaFinOrd_finOrd_iff
import Theorems.hex_ad.hex_95.Thm_GlobalTheory_ThetaPull_phiRel_pullAl
import Theorems.hex_27.hex_2f.Thm_GlobalTheory_finOrd_criteria
import Theorems.hex_a9.hex_28.Thm_GlobalTheory_phiRel_of_qkEquiv
import Theorems.hex_51.hex_7c.Thm_GlobalTheory_phi_mul
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_f0.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiFun_of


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaGenerators
open TorusExt
attribute [local instance] gtGroup
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
  {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X]
namespace GlobalTheory.ThetaGenerators
theorem _root_.solution (hL : Laws) (oa : D.toPre.OAct O) (w0 : O) (hw0 : TraceFormTwistIso D.toPre oa w0) (a : O) (N k : ℕ)
    (hN : 1 ≤ N) (hk : 1 ≤ k) (haa : a * star a = (N : O))
    (π : Fam D.toPre F k →ₗ[F] Fam D.toPre F (k * N)) (hπ : Function.Injective π)
    (hπ' : ∀ s s', PullAl D F oa a k N s s' ↔ s' = π s) (θ : Fam D.toPre F k) (hθ : θ ≠ 0)
    (p p' : QkPt D.toPre F k) (p₀ p₁ p₂ : QkPt D.toPre F (k * N)) (he : QkPt.Equiv D.toPre F p p')
    (hg : GtAct oa a p₁.g p'.g) (hy : p₁.y = star a • p'.y) (hy₂ : p₂.y = p₀.y + p₁.y) (hg₂ : p₀.g.IsAdd p₁.g p₂.g)
    (w : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p.g.b) (DegPre.lineε k))) (hw : w.IsGen)
    (w₀ : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p₀.g.b) (DegPre.lineε (k * N)))) (hw₀ : w₀.IsGen)
    (ζ ζ₀ : F) (hζ : FinOrd D F k p w ζ) (hζ₀ : FinOrd D F (k * N) p₀ w₀ ζ₀) :
    ∃ w₂ : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p₂.g.b) (DegPre.lineε (k * N))), w₂.IsGen ∧
      FinOrd D F (k * N) p₂ w₂ (ζ₀ * ζ) ∧ ∀ s t t', PhiRel D.toPre F k p w s t →
        PhiRel D.toPre F (k * N) p₀ w₀ (π t) t' → PhiRel D.toPre F (k * N) p₂ w₂ (π s) t' := by
  have hkN : 1 ≤ k * N := Nat.mul_pos hk hN
  obtain ⟨w', hw', h'⟩ := phiRel_of_qkEquiv hL V D F k hk p p' he w hw
  obtain ⟨w₁, hw₁, h₁⟩ := ThetaPull.phiRel_pullAl hL V D F O oa w0 hw0 a N k hN hk haa p' p₁ hg hy w' hw'
  obtain ⟨w₂, hw₂, h₂⟩ := phi_mul hL V D F (k * N) hkN p₀ p₁ p₂ hy₂ hg₂ w₀ w₁ hw₀ hw₁
  have hc : ∀ s t, PhiRel D.toPre F k p w s t → PhiRel D.toPre F (k * N) p₁ w₁ (π s) (π t) := fun s t h =>
    h₁ s t _ _ ((h' s t).1 h) ((hπ' _ _).2 rfl) ((hπ' _ _).2 rfl)
  refine ⟨w₂, hw₂, ?_, fun s t t' h h₀ => h₂ _ _ _ (hc s t h) h₀⟩
  obtain ⟨Φ, hΦ⟩ := phiFun_of hL V _ D F k hk p w hw
  obtain ⟨Φ₁, hΦ₁⟩ := phiFun_of hL V _ D F (k * N) hkN p₁ w₁ hw₁
  obtain ⟨M, hM, hU⟩ := (ThetaFinOrd.finOrd_iff p w ζ Φ hΦ).1 hζ
  have hn : ∀ (n : ℕ) (s : Fam D.toPre F k), ((ζ • Φ₁ : Module.End F (Fam D.toPre F (k * N))) ^ n) (π s) =
      π (((ζ • Φ : Module.End F (Fam D.toPre F k)) ^ n) s) := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih, LinearMap.smul_apply,
        LinearMap.smul_apply, map_smul π, (hΦ₁ _ _).1 (hc s _ ((hΦ _ _).2 rfl))]
  obtain ⟨c₁, c₂⟩ := finOrd_criteria hL V D F (k * N) hkN
  refine c₂ p₀ p₁ p₂ hy₂ hg₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ h₂ ζ₀ ζ hζ₀
    (c₁ p₁ w₁ hw₁ ζ Φ₁ hΦ₁ (π θ) M (fun h => hθ (hπ (h.trans (map_zero π).symm))) hM ?_)
  exact (hn M θ).trans (by rw [hU]; rfl)
end GlobalTheory.ThetaGenerators
