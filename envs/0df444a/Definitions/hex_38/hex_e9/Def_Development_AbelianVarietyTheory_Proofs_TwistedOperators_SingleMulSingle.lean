-- Prove2me | Definitions.hex_38.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SingleMulSingle
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SingleMulSingle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:17:34.650452+00:00
-- url     : https://prove2.me/theorems/38e96b17-65b2-5a81-92e4-4e0fb1506f2f
-- title:
--   Single Mul Single
-- statement:
--   Definitions and structural lemmas for Single Mul Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SingleMulSingle.lean

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.PlaceTensor.SplitProduct
variable {D : D7}
def wave (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (Λ : AddSubgroup (WO S T)) (e : AE D) (x y : WO S T) :
    WO S T → ℂ :=
  fun t => ψ (symplO S T t y) * halfInd e Λ (t + x)
open Classical in

def prodHalf {S T : HSp D} {ι : Type} (s : Finset ι) (a : ι → AE D) (Φ : ι → WO S T → ℂ) : WO S T → ℂ :=
  fun t => if IsHalf (∑ i ∈ s, a i) t then ∏ i ∈ s, Φ i (a i • t) else 0
def IsFam {S T : HSp D} {ι : Type} (s : Finset ι) (v : ι → FinPl D) (f₀ : WO S T → ℂ)
    (Tm : ι → (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)) (Φ : ι → WO S T → ℂ) (x : Place D → WO S T → ℂ) : Prop :=
  (∀ i ∈ s, x (.inl (v i)) = Tm i (Φ i)) ∧ ∀ p, (∀ i ∈ s, p ≠ .inl (v i)) → x p = f₀
end GlobalTheory.PlaceTensor.SplitProduct
end


