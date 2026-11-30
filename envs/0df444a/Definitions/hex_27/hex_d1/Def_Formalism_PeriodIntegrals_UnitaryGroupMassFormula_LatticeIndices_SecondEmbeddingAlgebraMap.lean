-- Prove2me | Definitions.hex_27.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondEmbeddingAlgebraMap
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondEmbeddingAlgebraMap
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:37:27.432717+00:00
-- url     : https://prove2.me/theorems/27d1f641-13f5-5051-8f4f-6a1154ca397f
-- title:
--   Second Embedding Algebra Map
-- statement:
--   Definitions and structural lemmas for Second Embedding Algebra Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondEmbeddingAlgebraMap.lean

import Mathlib
import Definitions.hex_87.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllOfBack
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain Formalism.BasicNotions
  Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
section Loc
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
def LocInt (x : Fin X.B.I.n → X.B.I.E) : Prop :=
  ∀ l ∈ X.B.I.L, iota1 X p θ (Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J l x) ∈ OpX X p ∧
    iota2 X p θ (Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J l x) ∈ OpX X p
def LocGlob : Prop :=
  ∀ x : Fin X.B.I.n → X.B.I.E, LocInt X p θ x → (fun j => iota2 X p θ (x j)) ∈ Mlat2 X p θ
def ApproxP : Prop :=
  ∀ z : Fin X.B.I.n → FpX X p, (∀ y ∈ Mlat1 X p θ, z ⬝ᵥ (J1 X p θ *ᵥ y) ∈ OpX X p) →
    ∃ x : Fin X.B.I.n → X.B.I.E, LocInt X p θ x ∧ z - (fun j => iota2 X p θ (x j)) ∈ Mlat2 X p θ
def DenomP : Prop :=
  ∀ e : X.B.I.E, iota1 X p θ e ∈ OpX X p → iota2 X p θ e ∈ OpX X p →
    ∃ s : 𝓞 X.B.I.F, s ∉ p.1.asIdeal ∧ ∃ c : 𝓞 X.B.I.E, (c : X.B.I.E) = algebraMap X.B.I.F X.B.I.E s * e
end Loc
end MassDataIdxSteps


