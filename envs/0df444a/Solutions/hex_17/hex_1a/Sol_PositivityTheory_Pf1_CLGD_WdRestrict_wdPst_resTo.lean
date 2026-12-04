-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.WdRestrict.wdPst_resTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:32:25.333328+00:00
-- url     : https://prove2.me/submissions/4f302c3a-affe-4e32-8022-b37f1384ba55

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_16.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_WdRestrict
import Theorems.hex_a2.hex_e5.Thm_PositivityTheory_Pf1_CLGD_WdRestrict_IsFSS_iso
import Theorems.hex_a1.hex_aa.Thm_PositivityTheory_Pf1_CLGD_WdRestrict_IsFSS_transport
import Theorems.hex_e1.hex_b3.Thm_PositivityTheory_Pf1_CLGD_WdRestrict_WD_res_mk
import Theorems.hex_1d.hex_f7.Thm_PositivityTheory_Pf1_CLGD_WdRestrict_wdN_res
import Theorems.hex_a3.hex_b0.Thm_PositivityTheory_Pf1_CLGD_WdRestrict_wdRho_res
import Theorems.hex_cd.hex_01.Thm_GlobalTheory_PstLaws_isPst_resTo_iff
import Theorems.hex_fd.hex_6f.Thm_GlobalTheory_Pst_wdPst_of_isPst
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open scoped Pointwise Topology
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.WdRestrict
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
  {E E' Ω : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [Field Ω]
  [Algebra E E'] [Algebra E Ω] [Algebra E' Ω] [IsScalarTower E E' Ω] [IsAlgClosure E Ω] [IsAlgClosure E' Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {w' : HeightOneSpectrum (𝓞 E')}
  {O O' : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  [CommRing O'] [Algebra ℤ_[l] O'] [TopologicalSpace O']
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (Bw' : LocBridge l E' Ω (Dec (F := E') A) O')
  (h : IsPlaceOver A w) (h' : IsPlaceOver A w') (hj : Induces Bw) (hj' : Induces Bw')
namespace PositivityTheory.Pf1.CLGD.WdRestrict
theorem _root_.solution (hc : IsResBridge Bw Bw') {LL : FinExt l} {V : Type} [AddCommGroup V] [Module ↥LL.1 V]
    [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥LL.1 V] [FiniteDimensional ↥LL.1 V]
    (ρ : Representation ↥LL.1 ↥(GK Bw.Kw) V) (hV : IsPst P ρ) :
    wdPst P ι Bw' h' hj' (resTo ρ hc.Kw_le) = WD.res h h' (wdPst P ι Bw h hj ρ) := by
  have hV' : IsPst P (resTo ρ hc.Kw_le) := (GlobalTheory.PstLaws.isPst_resTo_iff P ρ hc.Kw_le).mpr hV
  haveI := hV.finite
  haveI := hV'.finite
  rw [wdPst_of_isPst ι Bw' h' hj' hV', wdPst_of_isPst ι Bw h hj hV, WD.res_mk]
  refine WD.sound ?_
  have h1 : IsFSS (wdRho P ι Bw' h' hj' (resTo ρ hc.Kw_le)) (wdN P ι (resTo ρ hc.Kw_le))
      (wdRep P ι Bw' h' hj' (resTo ρ hc.Kw_le)) := wdRep_spec P ι Bw' h' hj' (resTo ρ hc.Kw_le)
  have h2 : IsFSS ((wdRho P ι Bw h hj ρ).comp (resW h h')) (wdN P ι ρ) (resRep h h' (wdRep P ι Bw h hj ρ)) :=
    IsFSS.res h h' (wdRep_spec P ι Bw h hj ρ)
  have h3 := h2.transport (wdRes P ι Bw Bw' hc ρ) (wdRho_res P ι Bw Bw' h h' hj hj' hc ρ)
    (wdN_res P ι Bw Bw' hc ρ)
  exact (h1.iso h3).trans (WDRep.iso_transport _ _).symm
end PositivityTheory.Pf1.CLGD.WdRestrict
