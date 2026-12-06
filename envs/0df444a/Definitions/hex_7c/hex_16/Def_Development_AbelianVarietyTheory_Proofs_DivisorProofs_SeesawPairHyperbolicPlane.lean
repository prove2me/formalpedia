-- Prove2me | Definitions.hex_7c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairHyperbolicPlane
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairHyperbolicPlane
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T23:06:36.294971+00:00
-- url     : https://prove2.me/theorems/7c165fc5-4a1c-5549-8401-79952255c54f
-- title:
--   Seesaw Pair Hyperbolic Plane
-- statement:
--   Definitions and structural lemmas for Seesaw Pair Hyperbolic Plane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairHyperbolicPlane.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_82.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberFieldStatement
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_26.hex_3c.Thm_GlobalTheory_HermEichler_eich_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
noncomputable section
namespace GlobalTheory.HermEichler
variable {R : Type} [CommRing R] {c : R →+* R} {n m : ℕ} {J : Matrix (Fin n) (Fin n) R}
def eichGL (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = J i j) {x : Fin n → R}
    {ι : Matrix (Fin n) (Fin m) R} (hxx : hf c J x x = 0) (hιx : ∀ z, hf c J (ι *ᵥ z) x = 0) (a : R) (v : Fin m → R) :
    GL (Fin n) R :=
  ⟨eich c J x ι a v, eich c J x ι (-a - hf c J (ι *ᵥ v) (ι *ᵥ v)) (-v), (eich_mul_inv hc hJ hxx hιx a v).1,
    (eich_mul_inv hc hJ hxx hιx a v).2⟩
end GlobalTheory.HermEichler
end
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK


