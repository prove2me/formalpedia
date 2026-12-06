-- Prove2me | Definitions.hex_80.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeviIdeleHomExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeviIdeleHomExists
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:41:05.086478+00:00
-- url     : https://prove2.me/theorems/80fb3659-730d-57a4-b5c5-4fd435e54290
-- title:
--   Continuous Levi Idele Hom Exists
-- statement:
--   Definitions and structural lemmas for Continuous Levi Idele Hom Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLeviIdeleHomExists.lean

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10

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
noncomputable section
namespace GlobalTheory.LeviIdeleHom
open Matrix
section Alg
variable {R : Type*} [CommRing R] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
def levM (x y a b : n → R) (t s : R) : Matrix n n R :=
  1 + (t - 1) • vecMulVec x a + (s - 1) • vecMulVec y b
variable {x y a b : n → R}
end Alg
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def homOf (σ : E →ₐ[F] E) {N : ℕ} (J : Matrix (Fin N) (Fin N) E) (M : (AE F E)ˣ → Matrix (Fin N) (Fin N) (AE F E))
    (hone : M 1 = 1) (hmul : ∀ t t', M (t * t') = M t * M t')
    (hunit : ∀ t, (M t)ᵀ * incM F J * (M t).map (cA σ) = incM F J) : (AE F E)ˣ →* UA σ J where
  toFun t := ⟨⟨M t, M t⁻¹, by rw [← hmul, mul_inv_cancel, hone], by rw [← hmul, inv_mul_cancel, hone]⟩, hunit t⟩
  map_one' := Subtype.ext (Units.ext hone)
  map_mul' t t' := Subtype.ext (Units.ext (hmul t t'))
end Adelic
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Matrix
end Main
section Thm
open Matrix
end Thm
end GlobalTheory.LeviIdeleHom


