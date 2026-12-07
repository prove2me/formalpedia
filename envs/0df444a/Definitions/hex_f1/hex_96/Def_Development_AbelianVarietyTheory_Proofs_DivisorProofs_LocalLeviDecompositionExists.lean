-- Prove2me | Definitions.hex_f1.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLeviDecompositionExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLeviDecompositionExists
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T22:09:52.412312+00:00
-- url     : https://prove2.me/theorems/f196e1c5-165b-55e5-b0ce-401a358fb06e
-- title:
--   Local Levi Decomposition Exists
-- statement:
--   Definitions and structural lemmas for Local Levi Decomposition Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLeviDecompositionExists.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.PlaneLeviUnit
open GlobalTheory.PlaneLeviExt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ}
def dg (a b : AE F E) (g : Matrix (Fin d₁) (Fin d₁) (AE F E)) :
    Matrix (Fin d₁ ⊕ Fin 2) (Fin d₁ ⊕ Fin 2) (AE F E) :=
  Matrix.fromBlocks g 0 0 (Matrix.diagonal ![a, b])
variable {hd : d = d₁ + 2} {H' : Plane E d d₁}
def mM (hd : d = d₁ + 2) (H' : Plane E d d₁) (a b : AE F E) (g : Matrix (Fin d₁) (Fin d₁) (AE F E)) :
    Matrix (Fin d) (Fin d) (AE F E) :=
  incM F (frame H') * dg a b g * incM F (coframe hd H')
end GlobalTheory.PlaneLeviUnit


