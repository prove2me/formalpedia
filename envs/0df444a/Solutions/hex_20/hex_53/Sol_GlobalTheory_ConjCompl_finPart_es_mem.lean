-- Prove2me | solution 1 for GlobalTheory.ConjCompl.finPart_es_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:57:50.597392+00:00
-- url     : https://prove2.me/submissions/6ec9287e-d570-4d7a-9ec6-14760b4e5fa1

import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
import Definitions.hex_97.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatePlacesProductIdealProperOddCoprime
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NeZeroOfIsIdemAt
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_ba.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplementaryIdempotentInIntegralClosure
import Theorems.hex_63.hex_88.Thm_P2M_GlobalTheory_ConjCompl_one_mem_intAf__9661b4e5ba78
import Theorems.hex_44.hex_1d.Thm_GlobalTheory_ConjCompl_tmul_mem_clos
import Theorems.hex_5d.hex_d7.Thm_GlobalTheory_ConjCompl_mul_mem_clos
import Theorems.hex_51.hex_92.Thm_GlobalTheory_ConjCompl_intAE_eq_clos
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_44.Thm_GlobalTheory_LiftIdeal_conjI_eq_map
import Theorems.hex_ba.hex_8e.Thm_GlobalTheory_LiftIdeal_isMaximal_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.ConjCompl
variable {D : D7}
namespace GlobalTheory.ConjCompl
theorem _root_.solution {es : AE D} {PP : Formalism.L2.DIV.Pl D.host.E} (h : Formalism.L2.NTheta.IsIdemAt es PP)
    (hne : conjI PP.asIdeal ≠ PP.asIdeal) : finPart D es ∈ clos D (conjI PP.asIdeal) := by
  have hmax : (conjI PP.asIdeal).IsMaximal := by
    rw [GlobalTheory.LiftIdeal.conjI_eq_map D]; exact GlobalTheory.LiftIdeal.isMaximal_map D PP
  obtain ⟨s, hs, hsP⟩ : ∃ s ∈ conjI PP.asIdeal, s ∉ PP.asIdeal := by
    by_contra hc
    push_neg at hc
    exact hne (hmax.eq_of_le PP.isPrime.ne_top hc)
  have hs0 : s ≠ 0 := fun e => hsP (e ▸ PP.asIdeal.zero_mem)
  have hsE : (s : D.host.E) ≠ 0 := fun e => hs0 (RingOfIntegers.coe_eq_zero_iff.1 e)
  have hint : finPart D (es * incA D ((s : D.host.E))⁻¹) ∈ intAE D := by
    by_contra hc
    exact hsP ((h.2 s hs0).2 hc)
  rw [intAE_eq_clos] at hint
  have e1 : es = es * incA D ((s : D.host.E))⁻¹ * incA D (s : D.host.E) := by
    rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hsE, map_one, mul_one]
  have hgen : finPart D (incA D (s : D.host.E)) ∈ clos D (conjI PP.asIdeal) := by
    have e2 : finPart D (incA D (s : D.host.E)) = (1 : Af D.host.F) ⊗ₜ[D.host.F] (s : D.host.E) := by
      show Algebra.TensorProduct.map _ _ ((1 : AF D.host.F) ⊗ₜ[D.host.F] (s : D.host.E)) = _
      rw [Algebra.TensorProduct.map_tmul, map_one]; rfl
    rw [e2]; exact tmul_mem_clos one_mem_intAf' hs
  rw [e1, map_mul]
  have h3 := mul_mem_clos hint hgen
  rwa [Ideal.top_mul] at h3
end GlobalTheory.ConjCompl
