-- Prove2me | solution 1 for GlobalTheory.AlmostEt.QDer.exists_qDer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:40:26.376903+00:00
-- url     : https://prove2.me/submissions/37489f86-4146-48bb-b156-0c9c601e8eb5

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_f9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribedStatement
import Definitions.hex_87.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationOnISupOfCompatibleStatement
import Definitions.hex_1f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnAdjoinMemSpanImageStatement
import Definitions.hex_d5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerUnionQDerivationModIntegralClosure
import Theorems.hex_ee.hex_5e.Thm_GlobalTheory_AlmostEt_QDer_isDerOn_mono
import Theorems.hex_8a.hex_7a.Thm_GlobalTheory_AlmostEt_QDer_isDerOn_sub
import Theorems.hex_25.hex_5d.Thm_GlobalTheory_AlmostEt_QDer_isDerOn_pow
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_AlmostEt_QDer_zS_succ_pow
import Theorems.hex_96.hex_28.Thm_GlobalTheory_AlmostEt_QDer_qS_succ_pow
import Theorems.hex_3d.hex_37.Thm_GlobalTheory_AlmostEt_QDer_zS_mem_levelAlg
import Theorems.hex_ba.hex_53.Thm_GlobalTheory_AlmostEt_QDer_qS_mem_levelAlg
import Theorems.hex_87.hex_19.Thm_GlobalTheory_AlmostEt_QDer_levelAlg_le_succ
import Theorems.hex_ea.hex_ec.Thm_GlobalTheory_AlmostEt_QDer_towerAlg_le_iSup
import Theorems.hex_66.hex_23.Thm_GlobalTheory_AlmostEt_QDer_exists_level
import Theorems.hex_eb.hex_76.Thm_GlobalTheory_AlmostEt_QDer_smul_mk_eq
import Theorems.hex_bc.hex_25.Thm_GlobalTheory_AlmostEt_Inhab_isDerOn_mono
import Theorems.hex_dd.hex_be.Thm_GlobalTheory_AlmostEt_Inhab_qS_succ_pow
import Theorems.hex_16.hex_a6.Thm_GlobalTheory_AlmostEt_Inhab_zS_succ_pow
import Theorems.hex_2d.hex_5a.Thm_GlobalTheory_T_derivationOn_adjoin_mem_span_image
import Theorems.hex_ce.hex_47.Thm_GlobalTheory_T_exists_derivationOn_iSup_of_compatible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.QDer
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.AlmostEt.QDer
theorem _root_.solution (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω]
    (hC : IsClo p Ω) (T : Tower p Ω) :
    ∃ D : (integralClosure (O0 p) Ω) → Frac p Ω, IsDerOn (towerAlg T) D ∧
      ∀ m : ℕ, D (zS T m) = 0 ∧ D (qS T m) = Submodule.Quotient.mk (T.qq m / (p : Ω) ^ m) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  choose Dl hDl hz hq using fun m : ℕ => exists_level hC T (m + 1) (by omega)

  have hz' : ∀ m, Dl m (zS T m) = 0 := fun m => by
    rw [← zS_succ_pow, isDerOn_pow (hDl m) (zS_mem_levelAlg T _) hp1, hz, smul_zero]
  have hq' : ∀ m, Dl m (qS T m) = Submodule.Quotient.mk (T.qq m / (p : Ω) ^ m) := fun m => by
    rw [← qS_succ_pow, isDerOn_pow (hDl m) (qS_mem_levelAlg T _) hp1, hq, smul_mk_eq hC T m]

  have hcomp : ∀ m, ∀ x ∈ levelAlg T (m + 1), Dl (m + 1) x = Dl m x := by
    intro m x hx
    have hE := isDerOn_sub (isDerOn_mono (hDl (m + 1)) (levelAlg_le_succ T (m + 1))) (hDl m)
    have hspan := GlobalTheory.T.derivationOn_adjoin_mem_span_image (O0 p) (integralClosure (O0 p) Ω) (Frac p Ω) {zS T (m + 1), qS T (m + 1)}
      _ hE x hx
    have h1 : Dl (m + 1) (zS T (m + 1)) - Dl m (zS T (m + 1)) = 0 := by rw [hz' (m + 1), hz m, sub_zero]
    have h2 : Dl (m + 1) (qS T (m + 1)) - Dl m (qS T (m + 1)) = 0 := by rw [hq' (m + 1), hq m, sub_self]
    simp only [Set.image_insert_eq, Set.image_singleton, h1, h2, Set.insert_eq_of_mem,
      Set.mem_singleton_iff, Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at hspan
    exact sub_eq_zero.1 hspan
  have hmono : Monotone (fun m => levelAlg T (m + 1)) :=
    monotone_nat_of_le_succ fun m => levelAlg_le_succ T (m + 1)
  obtain ⟨D, hD, hag⟩ := GlobalTheory.T.exists_derivationOn_iSup_of_compatible (O0 p) (integralClosure (O0 p) Ω) (Frac p Ω)
    (fun m => levelAlg T (m + 1)) hmono Dl hDl hcomp
  refine ⟨D, isDerOn_mono hD (towerAlg_le_iSup T), fun m => ⟨?_, ?_⟩⟩
  · rw [hag m _ (levelAlg_le_succ T m (zS_mem_levelAlg T m)), hz']
  · rw [hag m _ (levelAlg_le_succ T m (qS_mem_levelAlg T m)), hq']
end GlobalTheory.AlmostEt.QDer
