-- Prove2me | solution 1 for GlobalTheory.PMC.DdRLine.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:11:24.549671+00:00
-- url     : https://prove2.me/submissions/36ce488e-b3f9-438f-b9b5-8a7b6f2d82dc

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_40.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisEquivariantPeriodFamily
import Theorems.hex_73.hex_22.Thm_GlobalTheory_PMC_DdRLine_exists_glue
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal GlobalTheory.ConjPeriod
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMC GlobalTheory.PMC.DdRLine
namespace GlobalTheory.PMC.DdRLine
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K LL : FinExt l)
    (μ : ↥(GK K) →* (↥LL.1)ˣ) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (y : (↥LL.1 →ₐ[ℚ_[l]] Om l) → P.R.BdR),
    (∀ ω : Om l, algebraMap (Om l) P.R.BdR ω ∈ (P.PD K).Fil 0) →
    (∀ ν, y ν ∈ (P.PD K).Fil 0) →
    (∀ (g : ↥(GK K)) (ν : ↥LL.1 →ₐ[ℚ_[l]] Om l),
      algebraMap (Om l) P.R.BdR ((g : GQ l) (ν (μ g : ↥LL.1))) * P.actQdR (g : GQ l) (y ν) =
        y ((g : GQ l).toAlgHom.comp ν)) →
    (∀ (ν : ↥LL.1 →ₐ[ℚ_[l]] Om l) (c : ↥K.1),
      algebraMap (Om l) P.R.BdR (ν (τ c)) * y ν = algebraMap ↥K.1 P.R.BdR c * y ν) →
    ∃ x ∈ DdRE (P.PD K) (lineRep (K := K) (LL := LL) μ) τ,
      x ∈ FilV (P.PD K) (LL := ↥LL.1) (V := Fin 1 → ↥LL.1) 0 ∧
      ∀ (ν : ↥LL.1 →ₐ[ℚ_[l]] Om l) (f : (Fin 1 → ↥LL.1) ⊗[ℚ_[l]] P.R.BdR →ₗ[ℚ_[l]] P.R.BdR),
        (∀ v b, f (v ⊗ₜ b) = algebraMap (Om l) P.R.BdR (ν (v 0)) * b) → f x = y ν := by
  intro l _ P K LL μ τ y hΩ hy hG hK
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  exact exists_glue (P.PD K) (IsScalarTower.toAlgHom ℚ_[l] (Om l) P.R.BdR) (fun g => (g : GQ l))
    (fun g ω => by rw [P.PD_actdR]; exact P.actQdR_Om _ _) μ _ (fun _ _ => rfl) τ y hΩ hy
    (fun g ν => by rw [P.PD_actdR]; exact hG g ν) hK
end GlobalTheory.PMC.DdRLine
