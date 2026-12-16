-- Prove2me | Definitions.hex_88.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyBoundedUniformly
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyBoundedUniformly
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:45:43.582766+00:00
-- url     : https://prove2.me/theorems/88a3fdcc-af5f-5e1f-8e6f-967821530027
-- title:
--   Schwartz Family Bounded Uniformly
-- statement:
--   Definitions and structural lemmas for Schwartz Family Bounded Uniformly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyBoundedUniformly.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_83.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecay
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoDecayOfUnif
import Theorems.hex_3a.hex_47.Thm_GlobalTheory_AdelicHaarPure_finPart
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_68.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_smul_mem__5cba0dccb7e4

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf
open scoped Classical
noncomputable section
namespace GlobalTheory.ThetaUnifWeight
open GlobalTheory.HeisSchA GlobalTheory.XTermDecay GlobalTheory.DiffDecay GlobalTheory.ThKSoDecay
section Decomp
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
def finPart (V : Submodule ℂ ((κ → AF F) → ℂ)) : Submodule ℂ ((κ → Af F) → ℂ) where
  carrier := {φ | ∀ f : SInf F κ, pureA F f φ ∈ V}
  add_mem' := fun {a b} ha hb f => by
    have : pureA F f (a + b) = pureA F f a + pureA F f b := funext fun _ => mul_add _ _ _
    rw [this]
    exact V.add_mem (ha f) (hb f)
  zero_mem' := fun f => by
    have : pureA F f (0 : (κ → Af F) → ℂ) = 0 := funext fun _ => mul_zero _
    rw [this]
    exact V.zero_mem
  smul_mem' := fun c a ha f => by
    have : pureA F f (c • a) = c • pureA F f a := funext fun _ => mul_left_comm _ _ _
    rw [this]
    exact V.smul_mem c (ha f)
end Decomp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThetaUnifWeight
end


