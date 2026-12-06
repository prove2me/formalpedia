-- Prove2me | Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T21:02:32.067718+00:00
-- url     : https://prove2.me/theorems/4ba80b44-a278-5484-b437-f4657bdca3f7
-- title:
--   Det Ne Zero Of Is Skew
-- statement:
--   Definitions and structural lemmas for Det Ne Zero Of Is Skew, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
namespace GlobalTheory.ThK.TorusCentre
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
section Adapted
variable {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ : ℕ}
end Adapted
section Gen
variable {R : Type} [CommRing R] (c : R →+* R) {d d₁ : ℕ} {J : Matrix (Fin d) (Fin d) R} {I : Matrix (Fin d) (Fin d₁) R}
  {J₁ : Matrix (Fin d₁) (Fin d₁) R} {X Y : Fin d → R}
end Gen
section Transfer
end Transfer
section Decomp
variable {R : Type} [CommRing R] {d d₁ : ℕ} {I : Matrix (Fin d) (Fin d₁) R} {X Y : Fin d → R}
end Decomp
section Span
variable {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ : ℕ}
end Span
section Group
variable {d : ℕ} {J : Matrix (Fin d) (Fin d) E}
end Group
section Step
variable {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ : ℕ}
end Step
section Pow
variable {R : Type} [CommRing R] {d : ℕ}
end Pow
end GlobalTheory.ThK.TorusCentre


