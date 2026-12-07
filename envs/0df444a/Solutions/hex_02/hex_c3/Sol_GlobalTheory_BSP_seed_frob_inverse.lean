-- Prove2me | solution 1 for GlobalTheory.BSP.seed_frob_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:22:48.623127+00:00
-- url     : https://prove2.me/submissions/a3e2d19d-6efd-45f3-ae42-3a6a9598e1cf

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_91.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinAinfDiscIsDomainNormBoundsStatement
import Definitions.hex_1e.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineDiscPeriodsFrobeniusEqMulStatement
import Definitions.hex_33.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPeriodIsUnitWittTiltAndNeZeroStatement
import Definitions.hex_6b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeFrobeniusInverseMatrix
import Theorems.hex_60.hex_00.Thm_GlobalTheory_BSP_crystallineLattice_frobenius_inverse_matrix_frob_inverse
import Theorems.hex_5f.hex_43.Thm_GlobalTheory_BSP_crystallineLattice_frobenius_inverse_matrix_radius_mem
import Theorems.hex_b4.hex_49.Thm_GlobalTheory_T_breuilKisin_ainfDisc_isDomain_norm_bounds
import Theorems.hex_83.hex_7a.Thm_GlobalTheory_T_breuilKisin_period_isUnit_wittTilt_and_ne_zero
import Theorems.hex_53.hex_c0.Thm_GlobalTheory_T_discPeriods_map_frobenius_eq_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
namespace GlobalTheory.BSP
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l) (hτ : bk.IsPer τ) (d : ℕ) (ρ : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l]) (hρ : ∀ g, IsUnit (ρ g)) (s : Seed bk d ρ τ), ∀ Φ : bk.DA bk.ρ₀ →+* bk.DA bk.ρ₀, IsDiscMap WittVector.frobenius Φ → (s.X' * s.F.map (C : Wq l bk.a →+* bk.S) * s.X.map (frobS l bk.a)).map bk.iS * s.W'.map Φ = (((l : bk.DA bk.ρ₀) ^ (s.c₁ + s.c₂) * bk.iS (frobS l bk.a bk.E) ^ s.N) * bk.iS bk.E ^ (2 * s.N)) • s.W' := by
  intro l _ K bk τ hτ d ρ hρ s Φ hΦ
  obtain ⟨h0, h1⟩ := GlobalTheory.BSP.crystallineLattice_frobenius_inverse_matrix.radius_mem l K bk
  haveI := (GlobalTheory.T.breuilKisin_ainfDisc_isDomain_norm_bounds l K bk bk.ρ₀ h0 h1).1
  have hτ0 := (GlobalTheory.T.breuilKisin_period_isUnit_wittTilt_and_ne_zero l K bk τ hτ).2.1
  refine GlobalTheory.BSP.crystallineLattice_frobenius_inverse_matrix.frob_inverse Φ s.W s.W' _ (bk.iA τ ^ (2 * s.N)) _ _ (pow_ne_zero _ hτ0) s.W_mul
    (GlobalTheory.T.discPeriods_map_frobenius_eq_mul l K bk τ hτ d ρ hρ s Φ hΦ) ?_
  have h2 : Φ (bk.iA τ) = bk.iS bk.E * bk.iA τ := by
    have h3 := hΦ.ext τ
    rw [hτ.1, map_mul] at h3
    exact h3
  rw [map_pow, h2, mul_pow]
end GlobalTheory.BSP
