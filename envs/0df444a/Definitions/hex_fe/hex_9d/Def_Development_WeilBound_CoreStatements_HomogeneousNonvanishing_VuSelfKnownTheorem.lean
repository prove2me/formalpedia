-- Prove2me | Definitions.hex_fe.hex_9d.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfKnownTheorem
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfKnownTheorem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:45:38.966089+00:00
-- url     : https://prove2.me/theorems/fe9dce7a-4389-55bd-9d4f-65baaeb4b226
-- title:
--   Vu Self Known Theorem
-- statement:
--   Definitions and structural lemmas for Vu Self Known Theorem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfKnownTheorem.lean

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_78.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsHomOpenPart
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.ChowHt
namespace PositivityTheory.UnitarySelfGeneration
def ChowFormHeight : Prop :=
  ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] (d N m δ : ℕ) (g : Matrix (Fin N) (Fin m) K)
    (A : (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ), Submodule.span K (Set.range g.col) = ⊤ → (∀ σ, (A σ).det ≠ 0) →
    ConjCompat A → ∀ (y : Fin N → Ω) (Z : GlobalTheory.ZH.RatModel (𝓞 K) Ω),
    Z.IsCl (fun k => ∑ j, algebraMap K Ω (g j k) * y j) → GlobalTheory.IsArithVar Z.s d →
    ∀ (Φ : MvPolynomial (Fin (d + 1) × Fin N) K), IsChowFormInt (GlobalTheory.CompHt.coneIdeal K y) d δ Φ →
    ∀ (H : LB Z.Z) (hH : H.IsLB) (e : H.ι → Ω), Z.GenTriv H e → ∀ (s : Fin m → H.Sec),
    (∀ k, Z.HasVal e (s k) (∑ j, algebraMap K Ω (g j k) * y j)) →
    ∀ (hs : ⨆ k, ReciprocityTheory.ChartRestriction.G.Out.nonzeroLocus (s k) = ⊤) (Mt : (𝓞 K →+* ℂ) → Matrix (Fin m) (Fin m) ℂ)
      (hdet : ∀ σ, (Mt σ).det ≠ 0)
      (hc : ∀ σ, ∃ U ∈ Matrix.unitaryGroup (Fin m) ℂ, Mt ((starRingEnd ℂ).comp σ) = (Mt σ).map (starRingEnd ℂ) * U),
      (∀ (σ : K →+* ℂ) (x : Fin N → ℂ), ∑ a, ‖∑ k, Mt (σ.comp (algebraMap (𝓞 K) K)) k a * ∑ j, σ (g j k) * x j‖ ^ 2 =
        GlobalTheory.Adelic.archSize (A σ) x ^ 2) →
      (GlobalTheory.HermLB.fs Z.s hH s hs Mt hdet hc).IsSelfInter ((Module.finrank ℚ K : ℝ) * formHeight δ g A Φ)
end PositivityTheory.UnitarySelfGeneration


