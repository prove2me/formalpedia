-- Prove2me | solution 1 for GlobalTheory.HalfSplit.noConj_of_idemSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T14:48:50.609854+00:00
-- url     : https://prove2.me/submissions/216e3010-6ece-4c90-b71e-e68a04a97455

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_96.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianReadingFiniteRationalHeisenbergTranslate
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_40.hex_28.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableOfChar
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOperatorFinitePartLatticeVacuumSign
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
import Definitions.hex_f8.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StdCharSymplecticHalfPeriodLatticeEqOne
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_ad.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemFin
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_d6.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AltENsmulLeft
import Definitions.hex_5c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CocRZeroLeft
import Definitions.hex_77.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NoConjOfIdemSum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_36.hex_0e.Thm_Formalism_IndefR_Fin_conj_idem_eq
import Theorems.hex_0d.hex_80.Thm_Formalism_IndefR_Fin_idemAt_ne_zero
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_79.hex_52.Thm_GlobalTheory_PlaceDatum_cross_eq_zero
import Theorems.hex_aa.hex_8c.Thm_GlobalTheory_PlaceDatum_isUnit_natCast
import Theorems.hex_80.hex_51.Thm_GlobalTheory_UnivPol_isUnit_natCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HalfSplit
namespace GlobalTheory.HalfSplit
theorem _root_.solution : ∀ (D : D7) (e : AE D) (SS : Finset (Formalism.L2.DIV.Pl D.host.E)), IsIdemSum e SS → ∀ P ∈ SS, Formalism.L2.Col.conjPrime₂ P ∉ SS := by
  intro D e SS hI P hP hP'
  obtain ⟨⟨es, hes, he⟩, hc⟩ := hI
  have h1 : ∀ i ∈ SS, es i * es i = es i := fun i hi => (hes i hi).1.1
  have hcross : ∀ i ∈ SS, ∀ j ∈ SS, es i * cA D (es j) = 0 := by
    subst he
    exact GlobalTheory.PlaceDatum.cross_eq_zero (R := AE D) GlobalTheory.PlaceDatum.isUnit_natCast (cA D) es SS h1 hc
  have hcj : Lev.IsConjPl (D := D) (Formalism.L2.Col.conjPrime₂ P) P := by
    intro c hc'
    exact ⟨Formalism.L2.Col.cO D.host.E c, (Formalism.L2.Col.mem_conjP P c).1 hc', rfl⟩
  have heq : es P = cA D (es (Formalism.L2.Col.conjPrime₂ P)) :=
    Formalism.IndefR.Fin.conj_idem_eq (hes _ hP') (hes P hP) hcj
  apply Formalism.IndefR.Fin.idemAt_ne_zero (hes P hP)
  have := hcross P hP _ hP'
  rw [← heq, h1 P hP] at this
  exact this
end GlobalTheory.HalfSplit
