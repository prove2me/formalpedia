-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.psiN_conj_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:49:16.01072+00:00
-- url     : https://prove2.me/submissions/ecb4860c-30de-42e9-9f99-b25ebd8fe7fc

import Mathlib
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Theorems.hex_21.hex_90.Thm_GroundTheory_Automorphic_Spherical_superdiagSum_mem
import Theorems.hex_fe.hex_32.Thm_GroundTheory_Automorphic_Spherical_torusPow_mul_mul_neg_apply
import Theorems.hex_ce.hex_b9.Thm_GroundTheory_Automorphic_Spherical_zpow_mem_of_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue''
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {ψ₀ : AddChar F ℂ} (hψ₀ : ∀ x ∈ 𝒪[F], ψ₀ x = 1) {l : Fin n → ℤ}
    (hl : Antitone l) {k : GL (Fin n) F} (hk : k ∈ integralGL F n) :
    Whittaker.psiN ψ₀ (torusPow F n l * k * torusPow F n (-l)) = 1 := by
  refine hψ₀ _ (superdiagSum_mem fun i j hij => ?_)
  rw [torusPow_mul_mul_neg_apply]
  refine Subring.mul_mem _ (zpow_mem_of_nonneg ?_) (((mem_integralGL_iff F n).1 hk).1 i j)
  have := hl (show i ≤ j from Fin.le_def.2 (by omega))
  linarith
end GroundTheory.Automorphic.Spherical
