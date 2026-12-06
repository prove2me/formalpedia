-- Prove2me | solution 1 for GlobalTheory.SlopeRec.vdm_toWt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:43:04.935387+00:00
-- url     : https://prove2.me/submissions/ea2ee111-ac2c-412c-97bb-062d54265dd7

import Mathlib
import Definitions.hex_0d.hex_31.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundOfConditionsWithErrorForFrames
import Definitions.hex_5a.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DescentConstants
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Definitions.hex_07.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AMiEqAMinusQ
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_36.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaExponentIdentities
import Theorems.hex_56.hex_bf.Thm_GlobalTheory_SlopeRec_psiOf_bijective
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_SlopeRec_sig_eq
import Theorems.hex_8f.hex_54.Thm_GlobalTheory_SlopeRec_toWt_apply
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P)
section Transport
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.CompHt
open Formalism.L2.Pj hiding kap
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E}
variable {Dw : Datum H}
theorem toWt_psiOf {T : Par D} (h : T.PinHost) {Dw : Datum T.H} (v : D.what₂.Tau → ℕ → ℤ) (t : D.what₂.Tau)
    (i : Fin (Dw.p + Dw.q)) : toWt Dw v (psiOf h t) i = v t i := toWt_apply v rfl i
end Transport
end GlobalTheory.SlopeRec
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.CompHt
open Formalism.L2.Pj hiding kap
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E}
variable {Dw : Datum H}
variable {T : Par D} {j : ℕ}
theorem solution (h : T.Pins) (hj : InR D j) (v : D.what₂.Tau → ℕ → ℤ) : ((vdm (toWt (T.Dw j) v) : ℤ) : ℝ) = GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants.degW D v := by
  rw [vdm, GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants.degW, ← (psiOf_bijective h).prod_comp, Int.cast_prod]
  refine prod_congr rfl fun t _ => ?_
  simp only [toWt_psiOf]
  rw [← (sig_eq h hj).2.2]
  generalize (T.Dw j).p + (T.Dw j).q = N
  rw [prod_comm' (t' := univ) (s' := fun l => Iio l) (by simp), ← Fin.prod_univ_eq_prod_range
    (fun l => ∏ i ∈ range l, ((v t i : ℝ) - v t l)), Int.cast_prod]
  refine prod_congr rfl fun l _ => ?_
  rw [Int.cast_prod, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, prod_map]
  simp
