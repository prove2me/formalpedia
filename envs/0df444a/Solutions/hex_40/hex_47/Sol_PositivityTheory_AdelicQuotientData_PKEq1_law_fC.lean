-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.PKEq1.law_fC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:01:19.224677+00:00
-- url     : https://prove2.me/submissions/06ef2e33-c41b-4c66-885b-5e0ebae9a02e

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_21.hex_db.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualityFirstOf
import Theorems.hex_6e.hex_4e.Thm_PositivityTheory_AdelicQuotientData_PKEq1_whit_fC
import Theorems.hex_99.hex_d2.Thm_PositivityTheory_AdelicQuotientData_PKEq1_law_memO
import Theorems.hex_10.hex_cc.Thm_PositivityTheory_AdelicQuotientData_PKEq1_law_row
import Theorems.hex_c4.hex_1a.Thm_PositivityTheory_AdelicQuotientData_PKEq1_law_int
import Theorems.hex_f0.hex_95.Thm_PositivityTheory_AdelicQuotientData_PKEq1_law_nonneg
import Theorems.hex_a0.hex_94.Thm_PositivityTheory_AdelicQuotientData_PKEq1_law_sph
import Theorems.hex_55.hex_a8.Thm_PositivityTheory_AdelicQuotientData_PKEq1_law_inf
import Theorems.hex_d8.hex_19.Thm_PositivityTheory_AdelicQuotientData_PKEq1_law_loc
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.PKEq1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
open scoped ValuativeRel
namespace PositivityTheory.AdelicQuotientData.PKEq1
theorem _root_.solution (hG0 : jumpWindows.G0) (hG5 : jumpWindows.G5) (hP2 : P2) (hP3 : P3) (hC0 : C0) (hK7 : K7) (hK8a : LocalHeckeAlgebra)
    (hk : 1 ≤ k) {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ) {S : Finset (Pl E)} (hS : ∀ w, w ∉ S → Cond ψ w)
    {α α' : Off E S → Fin k → ℂˣ} {U : Set (GA E k)} {φ φ' : XB E k} {η : (Fin k → Ad E) → ℝ}
    {s : (Fin k → Ad E) → GA E k} (hcut : Cut ψ S U φ η s) (hgood : Good ψ (k - 1) φ)
    (hsat : ∀ w : Off E S, SatFn w.1 (Finset.univ.val.map (α w)) φ) (hgood' : Good ψ (k - 1) φ')
    (hsat' : ∀ w : Off E S, SatFn w.1 (Finset.univ.val.map (α' w)) φ') :
    LawOff S (PW ψ (fC η s φ) φ') (aLoc α α') := by
  intro w g hg n hn κ hκ l
  have hG := hG0 E k
  have hwS : w.1 ∉ S := w.2
  obtain ⟨χ, hχ, -, hW⟩ := hK7 E k ψ hψ w.1 (hS w.1 hwS)
  set x := n * Iwasawa.torusPow (w.1.adicCompletion E) k l * κ with hx
  set g' := g * fl k w.1 x with hg'
  have hinf : cInf g' = cInf g := by rw [hg', map_mul, hG.2.2.1, mul_one]
  have hloc : ∀ v, v ≠ w.1 → cLoc v g' = cLoc v g := fun v hv => by
    rw [hg', map_mul, hG.2.2.2.2.1 w.1 v x hv, mul_one]
  have hlocw : cLoc w.1 g' = x := by rw [hg', map_mul, hg, one_mul, hG.2.2.2.1]
  have hyI : ∀ i, pInf E (lastRow g' i) = pInf E (lastRow g i) := fun i => by
    rw [law_inf hk, law_inf hk, hinf]
  have hyv : ∀ v, v ≠ w.1 → ∀ i, pLoc E v (pFin E (lastRow g' i)) = pLoc E v (pFin E (lastRow g i)) :=
    fun v hv i => by rw [law_loc hk, law_loc hk, hloc v hv]
  have hyS : ∀ v ∈ S, ∀ i, pLoc E v (pFin E (lastRow g' i)) = pLoc E v (pFin E (lastRow g i)) :=
    fun v hv => hyv v (fun h => hwS (h ▸ hv))
  have hyw : ∀ i, pLoc E w.1 (pFin E (lastRow g' i)) =
      (GLnLocal.uniformizer (w.1.adicCompletion E) : w.1.adicCompletion E) ^ l ⟨k - 1, by omega⟩ *
        κ.val ⟨k - 1, by omega⟩ i := fun i => by
    rw [law_loc hk, hlocw]; exact law_row hk hn l i
  have hyw1 : ∀ i, pLoc E w.1 (pFin E (lastRow g i)) ∈ Formalism.UG.Ov E w.1 := fun i => by
    rw [law_loc hk, hg, Units.val_one, Matrix.one_apply]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  have hdep := hcut.dep _ _ (fun i => (hyI i).symm) (fun v hv i => (hyS v hv i).symm)
  have hPW : ∀ h, PW ψ (fC η s φ) φ' h =
      (η (lastRow h) : ℂ) * Wh ψ φ (h * (s (lastRow h))⁻¹) * conj (Wh ψ φ' h) := fun h => by
    rw [PW, whit_fC hP2 hP3 hψ]; rfl
  have haL0 : ¬ 0 ≤ l ⟨k - 1, by omega⟩ → aLoc α α' w l = 0 := fun h =>
    ((hK8a E S k k α α' w χ hχ hk le_rfl).2 l).2.2 ⟨⟨k - 1, by omega⟩, by omega⟩
  by_cases hη' : η (lastRow g') = 0
  · rw [hPW g', hη', Complex.ofReal_zero, zero_mul, zero_mul]
    by_cases hη : η (lastRow g) = 0
    · rw [hPW g, hη, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul]
    · have : ¬ 0 ≤ l ⟨k - 1, by omega⟩ := by
        intro hl
        refine hη ?_
        rw [← hdep.2 ?_ hη]
        · exact hη'
        intro v hv i
        by_cases hvw : v = w.1
        · subst hvw; rw [hyw]; exact (law_memO _).1 (law_int hk hκ hl i)
        · rw [hyv v hvw]; exact hcut.int _ hη v hv i
      rw [haL0 this, mul_zero]
  · have hl : 0 ≤ l ⟨k - 1, by omega⟩ :=
      law_nonneg hk hκ fun c => (law_memO _).2 (hyw c ▸ hcut.int _ hη' w.1 hwS c)
    have hdep' := hcut.dep _ _ hyI hyS
    have hηe : η (lastRow g) = η (lastRow g') := by
      refine hdep'.2 ?_ hη'
      intro v hv i
      by_cases hvw : v = w.1
      · subst hvw; exact hyw1 i
      · rw [← hyv v hvw]; exact hcut.int _ hη' v hv i
    obtain ⟨C, -, -, hC⟩ := hcut.small
    have hσ : InS S (s (lastRow g')) := (hC _ hη').2
    set σ := s (lastRow g') with hσdef
    have hσw : cLoc w.1 σ⁻¹ = 1 := by rw [map_inv, hσ w.1 hwS, inv_one]
    have hcomm := hG.2.2.2.2.2.2.2.1 w.1 σ⁻¹ hσw x
    have e1 : g' * σ⁻¹ = g * σ⁻¹ * fl k w.1 x := by rw [hg', mul_assoc, ← hcomm, mul_assoc]
    have hgσ : cLoc w.1 (g * σ⁻¹) = 1 := by rw [map_mul, hg, hσw, mul_one]
    have h1 := hW _ φ hgood (hsat w) _ hgσ x
    have h2 := hW _ φ' hgood' (hsat' w) g hg x
    have h3 := law_sph hK8a hk α α' w hχ hn hκ l hl
    rw [hPW g', hPW g, hdep.1, e1, h1, h2, hηe, map_mul]
    rw [← h3]
    ring
end PositivityTheory.AdelicQuotientData.PKEq1
