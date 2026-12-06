-- Prove2me | solution 1 for GlobalTheory.NL.CompD.ddR_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:39:49.513696+00:00
-- url     : https://prove2.me/submissions/855e1c68-573f-4ece-be07-f3cb7dd8dd16

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_76.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriods
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Theorems.hex_b6.hex_21.Thm_GlobalTheory_NL_CompD_mu_iota_mem
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Per_CrisDR_isDR_of_isCrys
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CompD
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {P}
theorem solution {AI : LocAinf l P} (ht : LocTied l P AI) (K LL : FinExt l) (T : Lt K LL)
    (hc : Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥K.1)
    (hc0 : Nat.card (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥(K0 K)) (hT : IsCrys (P.PD K) T.ρ)
    (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) :
    DdR (P.PD K) T.ρ ≤ (DcrisL (P.PD K) T.ρ (τ.comp (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1))).map
      (ιV (P.PD K) (LL := ↥LL.1) (V := T.V)) ⊔ others (P.PD K) T τ := by
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  haveI : FiniteDimensional ℚ_[l] ↥(K0 K) := (P.PD K).finK₀
  rw [Nat.card_eq_fintype_card] at hc hc0
  intro y hy
  obtain ⟨m, c, d, hd, rfl⟩ := (GlobalTheory.Per.CrisDR.isDR_of_isCrys l _ _ ht K LL T.V T.ρ hT).2 y hy
  exact Submodule.sum_mem _ fun j _ => mu_iota_mem (P.PD K) T hc hc0 τ (c j) (d j) (hd j)
