-- Prove2me | Definitions.hex_16.hex_4f.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CuspidalClassOfWeilConvergence
-- name    : Development_WeilBound_ThetaLifts_CartanFactorisation_CuspidalClassOfWeilConvergence
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:41:32.021479+00:00
-- url     : https://prove2.me/theorems/164fca78-238f-59e9-a6c5-af3569906bb7
-- title:
--   Cuspidal Class Of Weil Convergence
-- statement:
--   Definitions and structural lemmas for Cuspidal Class Of Weil Convergence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CuspidalClassOfWeilConvergence.lean

import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_58.hex_d2.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
section Pair
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
  {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}
structure Cls0 (M : Model σ X W) (om : Rep σ X W) (𝓒 : Submodule ℂ (Fn F n d)) : Prop where
  sch : 𝓒 ≤ schA F _
  conv : ∀ Φ ∈ 𝓒, M.Conv om Φ
  contf : ∀ ψ ∈ SB (Fin n × Fin d → Af F), (∀ f : SInf F (Fin n × Fin d), pureA F f ψ ∈ 𝓒) →
    ∀ h, Continuous fun f : SInf F (Fin n × Fin d) => M.I om (pureA F f ψ) h
def kerIn {A P : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup P] [Module ℂ P] (S : Submodule ℂ A) (p : A →ₗ[ℂ] P)
    (K : Submodule ℂ A) : Submodule ℂ P := (K ⊓ S).map p
end Pair
end PositivityTheory.ThKF
end


