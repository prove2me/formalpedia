-- Prove2me | Definitions.hex_2a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuPowLambdaProductCoeffMuVariablePencilEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuPowLambdaProductCoeffMuVariablePencilEmbedding
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:16:53.135149+00:00
-- url     : https://prove2.me/theorems/2a7a114c-eb28-52d1-b6a6-06224dc7247d
-- title:
--   Mu Pow Lambda Product Coeff Mu Variable Pencil Embedding
-- statement:
--   Definitions and structural lemmas for Mu Pow Lambda Product Coeff Mu Variable Pencil Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MuPowLambdaProductCoeffMuVariablePencilEmbedding.lean

import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_51.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PscoTCore
import Definitions.hex_77.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TDualProd
import Definitions.hex_20.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarMSingle
import Definitions.hex_93.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DMBlockEntries
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DMDetbPEqZero
import Definitions.hex_38.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaCoeffCommutesModeDerivation
import Definitions.hex_42.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaMonomialCoeffDualNumberProductEq
import Definitions.hex_3a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DMuEqExtDerivation
import Definitions.hex_a2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuCoeffPartialDerivMuEqSuccMul
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefMPencil
import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
noncomputable section
open MvPolynomial
namespace GlobalTheory.PsCo.Pc1.A
end GlobalTheory.PsCo.Pc1.A
end
end
section
noncomputable section
open MvPolynomial
namespace GlobalTheory.PsCo.Pc1.A
variable {n L : ℕ}
section Obj
variable (ε : Fin n → Bool) (L : ℕ)
def i2 : Poly n →ₐ[ℂ] PolyM n L := (inM n L).comp (inL n L)
def Zm (A0 B0 : Matrix (Mode ε) (Mode ε) (PolyL n L)) : Matrix (Mode ε) (Mode ε) (PolyM n L) :=
  fun x y => muM n L * inM n L (A0 x y) + inM n L (B0 x y)
def JL : Ideal (PolyL n L) := Ideal.span (Set.range fun i : Fin L => laL n i ^ 2)
def JM : Ideal (PolyM n L) := Ideal.span (Set.range fun i : Fin L => inM n L (laL n i) ^ 2)
end Obj
section Key
variable {n L : ℕ} (ε : Fin n → Bool)
def pencilDerivativePartMatrix (L : ℕ) : Matrix (Mode ε) (Mode ε) (PolyL n L) := fun x y => inL n L (OmP ε x y)
def pencilConstantPartMatrix (c : Fin L → Mode ε → Mode ε → ℂ) : Matrix (Mode ε) (Mode ε) (PolyL n L) :=
  fun x y => ∑ i, laL n i * C (c i x y)
def dualNumberFactorsProduct (m : Fin L → Poly n) : PolyL n L := ∏ i, (1 + laL n i * inL n L (m i))
def pencilDeterminantWeight (M : ℕ) (m : Fin L → Poly n) : PolyL n L := inL n L (detbP n ^ M) * dualNumberFactorsProduct m
end Key
end GlobalTheory.PsCo.Pc1.A
end
end


