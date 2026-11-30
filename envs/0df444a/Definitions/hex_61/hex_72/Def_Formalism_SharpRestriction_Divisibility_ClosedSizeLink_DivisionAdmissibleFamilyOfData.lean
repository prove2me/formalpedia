-- Prove2me | Definitions.hex_61.hex_72.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_DivisionAdmissibleFamilyOfData
-- name    : Formalism_SharpRestriction_Divisibility_ClosedSizeLink_DivisionAdmissibleFamilyOfData
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:07:45.3144+00:00
-- url     : https://prove2.me/theorems/61729946-120f-50ab-b63d-50ea60f00423
-- title:
--   Division Admissible Family Of Data
-- statement:
--   Definitions and structural lemmas for Division Admissible Family Of Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/DivisionAdmissibleFamilyOfData.lean

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.BasicNotions.DV
section One
variable {D : D7} (L : SizeData₂ D)
end One
section Mono
variable {D : D7} (L : SizeData₂ D)
end Mono
section Link
variable {eps : ℝ} (Fm : FamP eps)
structure DivisionSideHypotheses (Cin CF Csz0 : ℝ) : Prop where
  a1 : Ev Fm fun x hx i => LocalQuadraticParts.adm1 (Fm.D x i) (Fm.X x i) (Fm.ex x hx i).p0
  a1s : Ev Fm fun x hx i => LocalQuadraticParts.PeterssonMetricHypotheses (Fm.D x i) (Fm.X x i) (Fm.ex x hx i).amb
  a2 : Ev Fm fun x _ i => LocalQuadraticParts.adm2 (Fm.D x i) (Fm.L x i)
  a3 : ∃ C, Ev Fm fun x _ i => LocalQuadraticParts.adm3 (Fm.D x i) (Fm.L x i) (Fm.X x i) C
  a4 : ∃ C, Ev Fm fun x _ i => LocalQuadraticParts.OrthonormalBoundsChoice (Fm.D x i) (Fm.L x i) C Cin
  a6 : ∃ C, Ev Fm fun x _ i => LocalQuadraticParts.adm6 (Fm.D x i) (Fm.L x i) C
  a6c : ∃ C, Ev Fm fun x _ i => LocalQuadraticParts.LogLambdaEstimatesOnComponents (Fm.D x i) (Fm.L x i) (Fm.X x i) C
  a6h : Ev Fm fun x _ i => LocalQuadraticParts.ConjugateLowerBound (Fm.D x i) (Fm.L x i) (Fm.X x i) Csz0
  a7 : Ev Fm fun x _ i => LocalQuadraticParts.adm7 (Fm.D x i) (Fm.L x i) Csz0
  a7r : Ev Fm fun x _ i => LocalQuadraticParts.KernelRationality (Fm.D x i)
  a9 : Ev Fm fun x hx i => Rows.AIntegral (Fm.D x i).what₂ ∧ (Fm.ex x hx i).p0.s.AIntegral
  twist_bounds_eight_to_ten : ∃ CT, Ev Fm fun x hx i => LocalQuadraticParts.adm8 (Fm.D x i) (Fm.L x i) (Fm.X x i) (Fm.ex x hx i).p0 CF CT ∧
    LocalQuadraticParts.adm10 (Fm.D x i) (Fm.ex x hx i).p0 CT
  a11 : ∃ C, Ev Fm fun x _ i => LocalQuadraticParts.adm11 (Fm.D x i) (Fm.L x i) C
  a12 : Ev Fm fun x _ i => LocalQuadraticParts.adm12 (Fm.D x i) (Fm.L x i)
  a13 : Ev Fm fun x _ i => LocalQuadraticParts.adm13 (Fm.D x i)
  a33 : Ev Fm fun x _ i => LocalQuadraticParts.ZeroGainAbove (Fm.L x i)
end Link
end Formalism.MainNotions.DIV
end


