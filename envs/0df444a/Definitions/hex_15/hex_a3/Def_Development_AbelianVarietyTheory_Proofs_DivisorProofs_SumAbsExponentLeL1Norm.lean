-- Prove2me | Definitions.hex_15.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumAbsExponentLeL1Norm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumAbsExponentLeL1Norm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:35:48.701407+00:00
-- url     : https://prove2.me/theorems/15a336e3-6180-5d6a-9e99-a3ced8f726f1
-- title:
--   Sum Abs Exponent Le L1 Norm
-- statement:
--   Definitions and structural lemmas for Sum Abs Exponent Le L1 Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumAbsExponentLeL1Norm.lean

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValVwProdLe
import Theorems.hex_e8.hex_9f.Thm_Formalism_L2_Pj_LocFldPf_isAdicComplete
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovHt GlobalTheory.CovTop
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
namespace GlobalTheory.L1WeightExponents
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
noncomputable def idx (Dw : Datum H) (s : Σ τ : E →+* ℂ, Fin (Dw.mult τ)) :
    Option (Psi H × Fin (Dw.p + Dw.q)) :=
  if h : s.1 (H.rt : E) = H.rt0 then
    (if hi : (s.2 : ℕ) < Dw.p then some (⟨s.1, h⟩, ⟨s.2, by omega⟩) else none)
  else if h' : conjEmb s.1 (H.rt : E) = H.rt0 then
    (if hi : (s.2 : ℕ) < Dw.q then
      some (⟨conjEmb s.1, h'⟩, ⟨Dw.p + (Dw.q - 1 - s.2), by omega⟩) else none)
  else none
end GlobalTheory.L1WeightExponents


