-- Prove2me | Definitions.hex_a6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeierstrassDivisionClosedDiscBreuilKisin
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeierstrassDivisionClosedDiscBreuilKisin
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T20:31:54.117425+00:00
-- url     : https://prove2.me/theorems/a690e6ae-af78-535f-b6f7-ed4ac38b3f86
-- title:
--   Weierstrass Division Closed Disc Breuil Kisin
-- statement:
--   Definitions and structural lemmas for Weierstrass Division Closed Disc Breuil Kisin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeierstrassDivisionClosedDiscBreuilKisin.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_5b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOnePropertiesStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2b.hex_a6.Thm_GlobalTheory_BSP_norm_toDisc_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
namespace GlobalTheory.BSP.WDiv
section General
variable (l : ℕ) {R : Type} [CommRing R] (ρ : ℝ≥0) (E : R⟦X⟧) (e : ℕ)
def Div (t : ℝ) (y : PreDisc l (X : R⟦X⟧) ρ) : Prop :=
  ∃ q ∈ ball l (X : R⟦X⟧) ρ t, ∃ c : Fin e → PreDisc l (0 : R) 1, (∀ i, c i ∈ ball l (0 : R) 1 t) ∧
    y = algebraMap R⟦X⟧ _ E * q +
      ∑ i, preMap l (0 : R) 1 (X : R⟦X⟧) ρ C (c i) * algebraMap R⟦X⟧ _ (X ^ (i : ℕ))
variable {l ρ E e}
theorem norm_C_zero : ‖toDisc l (X : R⟦X⟧) ρ (C (0 : R))‖ ≤ ((1 : ℝ≥0) : ℝ) := norm_toDisc_le _
variable (l ρ R) in

def cMap [Fact l.Prime] : Disc l (0 : R) 1 →+* Disc l (X : R⟦X⟧) ρ :=
  Disc.map (u := (0 : R)) (ρ := 1) (C : R →+* R⟦X⟧) norm_C_zero
end General
end GlobalTheory.BSP.WDiv


