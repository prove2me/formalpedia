-- Prove2me | Definitions.hex_cc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGoodPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGoodPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:59:29.340283+00:00
-- url     : https://prove2.me/theorems/ccf69c3c-2b8a-5e94-a00a-afa5d7c638a2
-- title:
--   Is Good Place
-- statement:
--   Definitions and structural lemmas for Is Good Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGoodPlace.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_00.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvApply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory.PoleFactor
noncomputable section
namespace GlobalTheory.PoleGK
open IsDedekindDomain
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def IsGoodPlace (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
    (x y : Matrix (Fin n) (Fin 1) E) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ (m : ℕ) (B : Matrix (Fin n) (Fin m) E) (B' : Matrix (Fin m) (Fin n) E) (θ : E), m + 2 = n ∧ B' * B = 1 ∧
    cT (σ : E →+* E) x * J * B = 0 ∧ cT (σ : E →+* E) y * J * B = 0 ∧ B' * x = 0 ∧ B' * y = 0 ∧
    B * B' + x * (cT (σ : E →+* E) y * J) + y * (cT (σ : E →+* E) x * J) = 1 ∧
    θ ≠ 0 ∧ σ θ = -θ ∧ inclR (F := F) (Fv F v) θ ∈ intLoc F E v ∧ inclR (F := F) (Fv F v) θ⁻¹ ∈ intLoc F E v ∧
    (2 : 𝓞 F) ∉ v.asIdeal ∧
    ∀ z : Fin n → Fv F v ⊗[F] E, z ∈ latLoc F L v ↔
      (((cT (σ : E →+* E) y * J).map (inclR (F := F) (Fv F v)) *ᵥ z) 0 ∈ intLoc F E v ∧
        (∀ i, (B'.map (inclR (F := F) (Fv F v)) *ᵥ z) i ∈ intLoc F E v) ∧
        ((cT (σ : E →+* E) x * J).map (inclR (F := F) (Fv F v)) *ᵥ z) 0 ∈ intLoc F E v)
end GlobalTheory.PoleGK
end


