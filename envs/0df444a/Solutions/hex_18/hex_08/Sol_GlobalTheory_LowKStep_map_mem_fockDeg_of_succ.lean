-- Prove2me | solution 1 for GlobalTheory.LowKStep.map_mem_fockDeg_of_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:58:41.77372+00:00
-- url     : https://prove2.me/submissions/c277090b-4dc9-4a87-ac90-6eb344b68409

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_52.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartCompactStableStatement
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartFiniteDimensionalStatement
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeOddMapLeStatement
import Definitions.hex_41.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeEvenMapLeStatement
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartKEquivariantExtensionStatement
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDegreeKEquivariant
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_96.hex_be.Thm_GlobalTheory_IndLine_fockDeg_mono
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_5f.hex_bb.Thm_GlobalTheory_T_fock_degree_even_map_le
import Theorems.hex_0f.hex_2b.Thm_GlobalTheory_T_fock_degree_odd_map_le
import Theorems.hex_65.hex_27.Thm_GlobalTheory_T_low_part_K_equivariant_extension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LowKStep
namespace GlobalTheory.LowKStep
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf →
      ∀ k : ℕ, lowDegInf B G.M R.p ≤ k → ∀ S : R.Pi →ₗ[ℂ] R.Pi, KEqOn B G.M om R.p (lowPartInf B G.M R.p) S →
        (∀ x ∈ lowPartInf B G.M R.p, S x ∈ (fockDeg G.M B.ψ B.emb (k + 1)).map R.p) →
          ∀ x ∈ lowPartInf B G.M R.p, S x ∈ (fockDeg G.M B.ψ B.emb k).map R.p := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM k hk S hS hS1
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  ·
    intro x hx
    exact GlobalTheory.T.fock_degree_odd_map_le hKP F E σ B a a' G X om om' R Rf hM j (hS1 x hx)
  ·
    intro x hx
    have h2 := GlobalTheory.T.low_part_K_equivariant_extension hKP F E σ B a a' G X om om' R Rf hM j S hS (fun y hy => by
      have := hS1 y hy
      rw [show lowDegInf B G.M R.p + (2 * j + 1) + 1 = lowDegInf B G.M R.p + 2 * j + 2 by ring] at this
      exact GlobalTheory.T.fock_degree_even_map_le hKP F E σ B a a' G X om om' R Rf hM j this) x hx
    exact Submodule.map_mono (fockDeg_mono _ _ _ (by omega)) h2
end GlobalTheory.LowKStep
