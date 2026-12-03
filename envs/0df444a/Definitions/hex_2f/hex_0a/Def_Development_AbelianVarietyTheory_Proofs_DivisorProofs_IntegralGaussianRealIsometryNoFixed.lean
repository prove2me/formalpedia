-- Prove2me | Definitions.hex_2f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGaussianRealIsometryNoFixed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGaussianRealIsometryNoFixed
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T06:50:15.150155+00:00
-- url     : https://prove2.me/theorems/2f0aaae2-d633-5851-8e81-1d038149c43d
-- title:
--   Integral Gaussian Real Isometry No Fixed
-- statement:
--   Definitions and structural lemmas for Integral Gaussian Real Isometry No Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralGaussianRealIsometryNoFixed.lean

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_06.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralComplexGaussianPosDefHermitianPart
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Theorems.hex_88.hex_78.Thm_GlobalTheory_RealWeil_unv_vecL
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_RealWeil_vecL_unv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.RatAut
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RatAut.RealInt
open GlobalTheory.RealWeil
section Mat
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def expM (H s g : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • ((g - 1)ᴴ * (H * s) * (g - 1) - H * g + (H * g)ᴴ)
end Mat
section Coord
variable {O : Type} [Fintype O] [DecidableEq O] {m n : ℕ}
def unvE (O : Type) (m n : ℕ) : ((Fin m × Fin n) × O → ℂ) ≃L[ℝ] (O → Fin m → Fin n → ℂ) :=
  ContinuousLinearEquiv.equivOfInverse unvecL vecL vecL_unv unv_vecL
end Coord
end GlobalTheory.RatAut.RealInt
end


