-- Prove2me | Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:53:30.417654+00:00
-- url     : https://prove2.me/theorems/7d890022-d4c3-538e-b811-c5afc757a5ac
-- title:
--   Exists Mul Of Approx
-- statement:
--   Definitions and structural lemmas for Exists Mul Of Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsMulOfApprox.lean

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_0a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RenameMemDualWeyl
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_7a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDenOfValLeOne
import Definitions.hex_7e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValDetLe
import Definitions.hex_7c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemExtLatOfMemLocP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open scoped Matrix
noncomputable section
namespace GlobalTheory.JetPoint
section Expand
variable {K L : Type} [Field K] [Field L] {ι : Type} [Fintype ι] {a b : ℕ}
abbrev expL (μ : ((ι × Fin b × Fin b) ⊕ DVar ι a b) →₀ ℕ) : (ι × Fin b × Fin b) →₀ ℕ :=
  μ.comapDomain Sum.inl Sum.inl_injective.injOn
abbrev expR (μ : ((ι × Fin b × Fin b) ⊕ DVar ι a b) →₀ ℕ) : DVar ι a b →₀ ℕ :=
  μ.comapDomain Sum.inr Sum.inr_injective.injOn
def ptEval (σ : K →+* L) (ap : ι → Matrix (Fin a) (Fin b) L) :
    MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) K →+* Pol L ι b :=
  eval₂Hom (C.comp σ) (Sum.elim X fun k => C (ap k.1 k.2.2 k.2.1))
end Expand
section Integral
open Formalism.GradedWeylDivisibility (blockAct)
variable {K L Γ : Type} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ] {ι : Type} [Fintype ι] {a b : ℕ}
end Integral
section Closure
open Formalism.GradedWeylDivisibility (blockAct)
variable {K L Γ : Type} [Field K] [NumberField K] [Field L] [LinearOrderedCommGroupWithZero Γ]
end Closure
end GlobalTheory.JetPoint


