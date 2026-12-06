-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Data.baseChange_mul_short
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:37:06.037947+00:00
-- url     : https://prove2.me/submissions/e5a3de12-30b0-4ace-8fbc-06f764becfaf

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPointHeightLatticeAlgebraMap
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtBaseChange
import Theorems.hex_b7.hex_0d.Thm_GlobalTheory_HilbertSamuel_Geo_toExt_mulE
import Theorems.hex_fc.hex_3b.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mulBoundAt_baseChange
import Theorems.hex_b0.hex_b9.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mulBound_baseChange
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open GlobalTheory GlobalTheory.HilbertSamuel
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.HilbertSamuel.Data
variable {X : Data F} (E : Type) [Field E] [NumberField E] [Algebra F E]
variable (X)
namespace GlobalTheory.HilbertSamuel.Data
theorem _root_.solution :
    (∀ j u f, X.toExt E (j + 1) (X.mulW j u f) =
      (X.baseChange E).mulW j (algebraMap F E ∘ u) (X.toExt E j f)) ∧
    (∀ j f, X.toExt E j (X.mulE j f) = (X.baseChange E).mulE j (X.toExt₂ E j f)) ∧
    (X.MulStable → (X.baseChange E).MulStable) ∧
    (X.MulStable → ∀ (τ : E →+* ℂ) β, X.MulBoundAt (τ.comp (algebraMap F E)) β → (X.baseChange E).MulBoundAt τ β) ∧
    (X.MulStable → ∀ β : (F →+* ℂ) → ℝ, (∀ σ, X.MulBoundAt σ (β σ)) →
      (X.baseChange E).MulBound fun τ => β (τ.comp (algebraMap F E))) ∧
    (∀ j Λ, X.ShortFamily j Λ → (X.baseChange E).ShortFamily j Λ) ∧
    (∀ j Λ, X.ShortFamilyMean j Λ → (X.baseChange E).ShortFamilyMean j Λ) ∧
    (X.NormsLe → (X.baseChange E).NormsLe) ∧
    ∀ β : (F →+* ℂ) → ℝ, meanLog E (fun τ => β (τ.comp (algebraMap F E))) = meanLog F β :=
  ⟨X.toExt_mulW E, X.toExt_mulE E, fun h => h.baseChange E, fun h _ _ => h.mulBoundAt_baseChange,
    fun h _ => h.mulBound_baseChange E, fun _ _ h => h.baseChange E, fun _ _ h => h.baseChange E,
    fun h => h.baseChange E, meanLog_baseChange E⟩
end GlobalTheory.HilbertSamuel.Data
