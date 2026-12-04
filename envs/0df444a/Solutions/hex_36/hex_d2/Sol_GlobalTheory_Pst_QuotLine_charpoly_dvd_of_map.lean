-- Prove2me | solution 1 for GlobalTheory.Pst.QuotLine.charpoly_dvd_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:07:12.870506+00:00
-- url     : https://prove2.me/submissions/a235739d-4f40-462c-bb75-dec221bdd146

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KummerNotFrac
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlargeStatement
import Definitions.hex_b7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficieStatement
import Definitions.hex_77.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankDpstUnramifiedLeDimRepresentationStatement
import Definitions.hex_d5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimensionStatement
import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Theorems.hex_d1.hex_a3.Thm_GlobalTheory_Pst_QuotLine_exists_dmap_ne_zero
import Theorems.hex_77.hex_cb.Thm_GlobalTheory_Pst_QuotLine_dmap_phiD_pow
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_07.hex_1d.Thm_GlobalTheory_PstFaithful_eq_zero_of_wdMk_phiD_pow
import Theorems.hex_9c.hex_64.Thm_GlobalTheory_Pst_DmapNonzero_exists_dmap_ne_zero
import Theorems.hex_c4.hex_5d.Thm_GlobalTheory_Pst_DpstMap_charpoly_dvd_of_surjective
import Theorems.hex_ca.hex_f3.Thm_GlobalTheory_Pst_DpstMap_wdLin_mk
import Theorems.hex_8e.hex_07.Thm_GlobalTheory_Pst_DpstMap_wdLin_wdRho
import Theorems.hex_15.hex_4b.Thm_GlobalTheory_Pst_LetterDim_finrank_wdSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Pst.DpstMap.wdLin_mk



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
  GlobalTheory.WeilDeligne
open TensorProduct Module
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.QuotLine
namespace GlobalTheory.Pst.QuotLine
theorem _root_.solution {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ) {E Ω : Type} [Field E]
    [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {A : ValuationSubring Ω}
    {w : HeightOneSpectrum (𝓞 E)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
    (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) {LL : FinExt l}
    (hb : ∀ (W : Type) [AddCommGroup W] [Module ↥LL.1 W] [Module ℚ_[l] W] [IsScalarTower ℚ_[l] ↥LL.1 W]
      [FiniteDimensional ℚ_[l] W] (ρW : Representation ↥LL.1 ↥(GK Bw.Kw) W),
      Module.rank ↥(MaximalUnramifiedExtension l) (DpstUr P ρW) ≤ finrank ℚ_[l] W)
    {V V' : Type} [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥LL.1 V]
    [FiniteDimensional ↥LL.1 V] [AddCommGroup V'] [Module ↥LL.1 V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] ↥LL.1 V']
    [FiniteDimensional ↥LL.1 V']
    {ρ : Representation ↥LL.1 ↥(GK Bw.Kw) V} {ρ' : Representation ↥LL.1 ↥(GK Bw.Kw) V'} {f : V →ₗ[↥LL.1] V'}
    (hf : ∀ g v, f (ρ g v) = ρ' g (f v)) (hf0 : f ≠ 0) (hV : IsPst P ρ) (hV' : IsPst P ρ')
    (hd : finrank ↥LL.1 V' = 1) (σ : ↥(Weil h)) :
    haveI := hV.finite; haveI := hV'.finite
    (wdRho P ι Bw h hj ρ' σ).charpoly ∣ (wdRho P ι Bw h hj ρ σ).charpoly := by
  haveI := hV.finite
  haveI := hV'.finite
  haveI := LL.2
  have key := exists_dmap_ne_zero P hb hf hV hf0
  obtain ⟨x, hx⟩ := key
  have key2 : ∃ n : ℕ, wdMk P ι ρ' ((phiD P ρ' ^ n) (DpstMap.dmap P hf x)) ≠ 0 := by
    by_contra hcon
    exact hx (GlobalTheory.PstFaithful.eq_zero_of_wdMk_phiD_pow l P ι Bw.Kw LL V' ρ' (DpstMap.dmap P hf x)
      fun n => not_not.mp fun hn => hcon ⟨n, hn⟩)
  obtain ⟨n, hn⟩ := key2
  have hne : DpstMap.wdLin P ι hf (wdMk P ι ρ ((phiD P ρ ^ n) x)) ≠ 0 := by
    rwa [DpstMap.wdLin_mk, dmap_phiD_pow]
  have hdim : finrank ℂ (WDSpace P ι ρ') = 1 := by
    rw [GlobalTheory.Pst.LetterDim.finrank_wdSpace l P ι Bw.Kw LL V' ρ' hV', hd]
  have hsurj : Function.Surjective (DpstMap.wdLin P ι hf) := by
    have h1 := Submodule.finrank_le (LinearMap.range (DpstMap.wdLin P ι hf))
    have h2 : finrank ℂ (LinearMap.range (DpstMap.wdLin P ι hf)) ≠ 0 := by
      rw [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      intro h0
      exact hne ((LinearMap.congr_fun h0 _).trans (LinearMap.zero_apply _))
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  exact DpstMap.charpoly_dvd_of_surjective _ hsurj _ _ (DpstMap.wdLin_wdRho P ι Bw h hj hf σ)
end GlobalTheory.Pst.QuotLine
