-- Prove2me | solution 1 for GlobalTheory.AlmostEt.LevDer.exists_derOn_levelAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:17:09.118345+00:00
-- url     : https://prove2.me/submissions/73ed2093-1bed-405a-bf58-651d73907ebb

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerEmbeddingInjectiveStatement
import Definitions.hex_7c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribed
import Theorems.hex_e6.hex_2f.Thm_GlobalTheory_AlmostEt_LevDer_exists_der_gen
import Theorems.hex_a3.hex_e0.Thm_GlobalTheory_AlmostEt_LevDer_kap_mk
import Theorems.hex_8b.hex_32.Thm_GlobalTheory_AlmostEt_LevDer_kap_eq
import Theorems.hex_a9.hex_e3.Thm_GlobalTheory_AlmostEt_LevDer_le_ker_sqEv
import Theorems.hex_77.hex_d4.Thm_GlobalTheory_K5_Basic_exists_isEmb
import Theorems.hex_73.hex_10.Thm_GlobalTheory_T_tower_embedding_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.LevDer
open Polynomial TrivSqZeroExt
namespace GlobalTheory.AlmostEt.LevDer
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω) (n : ℕ), 1 ≤ n → ∀ (M : Type) [AddCommGroup M] [Module (integralClosure (O0 p) Ω) M] (μ ν : M), (Polynomial.aeval (zS T n) (Polynomial.derivative (Polynomial.cyclotomic (p ^ n) (O0 p)))) • μ = 0 → ((p : (integralClosure (O0 p) Ω)) ^ n * qS T n ^ (p ^ n - 1)) • ν = 0 → ∃ D : (integralClosure (O0 p) Ω) → M, IsDerOn (levelAlg T n) D ∧ D (zS T n) = μ ∧ D (qS T n) = ν := by
  intro p _ Ω _ _ hc T n hn M _ _ μ ν hμ hν
  letI : Module (integralClosure (O0 p) Ω)ᵐᵒᵖ M :=
    Module.compHom _ ((RingHom.id _).fromOpposite fun _ _ => mul_comm _ _)
  haveI : IsCentralScalar (integralClosure (O0 p) Ω) M := ⟨fun _ _ => rfl⟩
  obtain ⟨ι, hι⟩ := GlobalTheory.K5.Basic.exists_isEmb T n
  have hinj := GlobalTheory.T.tower_embedding_injective p Ω hc T n hn ι hι
  have hk : Function.Injective (kap T n) := by
    intro a b hab
    apply hinj
    rw [← kap_eq T n ι hι, ← kap_eq T n ι hι, hab]
  refine exists_der_gen (A := O0 p) (zS T n) (qS T n) μ ν fun f hf => ?_
  have h0 : Ideal.Quotient.mk (towerIdeal p n) f = 0 := hk (by rw [kap_mk, map_zero]; exact hf)
  rw [Ideal.Quotient.eq_zero_iff_mem] at h0
  exact le_ker_sqEv T n μ ν hμ hν h0
end GlobalTheory.AlmostEt.LevDer
