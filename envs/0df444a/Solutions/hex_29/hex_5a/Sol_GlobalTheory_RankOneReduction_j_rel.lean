-- Prove2me | solution 1 for GlobalTheory.RankOneReduction.j_rel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:26:11.984818+00:00
-- url     : https://prove2.me/submissions/9d8c252e-b130-4730-bd20-8e2946c5d495

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_2c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneReductionFrobeniusPullbackEqShift
import Theorems.hex_3c.hex_1f.Thm_P2M_GlobalTheory_RankOneReduction__A_apply_11d4dfdba693
import Theorems.hex_b8.hex_4d.Thm_P2M_GlobalTheory_RankOneReduction__A_letE_bca026e50234
import Theorems.hex_91.hex_db.Thm_P2M_GlobalTheory_RankOneReduction__D_smulA_a051c06f0796

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RankOneReduction
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    {W : LocWach PD LL O v n₀} {k : Type} [Field k] [Algebra O k]
variable {l n : ℕ} {R : RingPG k l} {F : DFun R n G} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} {τ : ZMod n → ZMod n₀} {γ : W.Gam}
theorem solution (p : Pres W F ι τ γ)
    (hΔ : ∀ a : O⟦X⟧, (∀ δ ∈ W.DelF, W.γ₀ δ a = a) →
      ∃ c : k⟦X⟧, ι (c : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) a : k⟦X⟧) : k⸨X⸩))
    {T A q} (h : Onto T A q) (i : ZMod n) (x y : ↥(DΔ W T)) (g : LetA O n₀)
    (hxy : (letE (τ i) : LetA O n₀) • (y : W.DD T) = g • (letE (τ i) : LetA O n₀) • (x : W.DD T))
    (htf : ∀ c : LetA O n₀, c • (letE (τ i) : LetA O n₀) • (x : W.DD T) = 0 → c (τ i) = 0) :
    ∃ c : k⟦X⟧, ι (c : k⸨X⸩) = ((PowerSeries.map (algebraMap O k) (g (τ i)) : k⟦X⟧) : k⸨X⸩) ∧
      p.j T A q i y = c • p.j T A q i x := by
  have hy' : (letE (τ i) : LetA O n₀) • (y : W.DD T) ∈ DΔ W T := fun δ hδ => by
    rw [γD_smulA, γA_letE, y.2 δ hδ]
  have hinv : ∀ δ ∈ W.DelF, W.γ₀ δ (g (τ i)) = g (τ i) := fun δ hδ => by
    have h1 := hy' δ hδ
    rw [hxy, γD_smulA, γD_smulA, γA_letE, x.2 δ hδ, ← sub_eq_zero, ← sub_smul] at h1
    have := htf _ h1
    rwa [Pi.sub_apply, γA_apply, sub_eq_zero] at this
  obtain ⟨c, hc⟩ := hΔ _ hinv
  refine ⟨c, hc, ?_⟩
  have h1 : p.j T A q i ⟨_, hy'⟩ = p.j T A q i y := by
    rw [p.j_smul T A q h i (letE (τ i)) 1 y ⟨_, hy'⟩ (by simp [letE]) rfl, one_smul]
  rw [← h1]
  exact p.j_smul T A q h i (g * letE (τ i)) c x _ (by simpa [letE] using hc) (by rw [mul_smul]; exact hxy)
