-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContAcr.acr_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:01:18.059165+00:00
-- url     : https://prove2.me/submissions/21942dc6-6367-4ef6-95f1-70e3e5cc32b5

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
import Theorems.hex_35.hex_9a.Thm_GlobalTheory_CompanionTheory_ContAcr_lc_of_simple
import Theorems.hex_de.hex_8b.Thm_GlobalTheory_CompanionTheory_ContAcr_zero_of_simple
import Theorems.hex_66.hex_1c.Thm_GlobalTheory_CompanionTheory_ContAcr_exists_of_lc
import Theorems.hex_dc.hex_44.Thm_GlobalTheory_CompanionTheory_ContAcr_EE_compl
import Theorems.hex_3d.hex_5a.Thm_GlobalTheory_CompanionTheory_ContAcr_simple_all
import Theorems.hex_dd.hex_ef.Thm_GlobalTheory_CompanionTheory_ContAcr_ind_mem
import Theorems.hex_87.hex_2d.Thm_GlobalTheory_CompanionTheory_ContAcr_ind_not_mem
import Theorems.hex_55.hex_bd.Thm_GlobalTheory_CompanionTheory_ContAcr_ind_mul
import Theorems.hex_89.hex_30.Thm_GlobalTheory_CompanionTheory_ContAcr_ind_top
import Theorems.hex_92.hex_cb.Thm_GlobalTheory_CompanionTheory_ContAcr_ind_bot
import Theorems.hex_26.hex_1e.Thm_GlobalTheory_CompanionTheory_ContAcr_ind_loc
import Theorems.hex_48.hex_4e.Thm_GlobalTheory_CompanionTheory_ContAcr_toCont_evCont
import Theorems.hex_44.hex_d9.Thm_CrystallineSemistableComparison_PAlg_fromBase_comp
import Theorems.hex_05.hex_ca.Thm_CrystallineSemistableComparison_PAlg_mapAcr_toAcr
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_fc.hex_bf.Thm_GroundTheory_PAdicHodge_AInf_map_teichmuller
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContAcr
open TopologicalSpace
namespace GlobalTheory.CompanionTheory.ContAcr
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ), (∀ x : (A.cont ℤ_[l]).Acr n, IsLocallyConstant fun z => mapAcr (A.evCont z) n x) ∧ (∀ x : (A.cont ℤ_[l]).Acr n, (∀ z, mapAcr (A.evCont z) n x = 0) → x = 0) ∧ ∀ (𝔞 : Ideal ((base l).Acr n)) (f : ℤ_[l] → A.Acr n), IsLocallyConstant f → (∀ z, f z ∈ 𝔞.map (mapAcr A.fromBase n)) → ∃ x ∈ 𝔞.map (mapAcr (A.cont ℤ_[l]).fromBase n), ∀ z, mapAcr (A.evCont z) n x = f z := by
  intro l _ A n
  have hinj : ∀ a b : (A.cont ℤ_[l]).A, (∀ z, Hom.f (A.evCont z) a = Hom.f (A.evCont z) b) → a = b :=
    fun a b h => Subtype.ext (funext h)
  have h1 : ∀ z (V : Clopens ℤ_[l]), z ∈ V → Hom.f (A.evCont z) (ind A V) = 1 := fun z V h => ind_mem A V h
  have h0 : ∀ z (V : Clopens ℤ_[l]), z ∉ V → Hom.f (A.evCont z) (ind A V) = 0 := fun z V h => ind_not_mem A V h
  have hS := simple_all (A.toCont ℤ_[l]) (fun z => A.evCont z) (ind A) (ind_mul A) (ind_loc A) n
  have hj : ∀ z (b : A.Acr n), mapAcr (A.evCont z) n (mapAcr (A.toCont ℤ_[l]) n b) = b := fun z b => by
    rw [← mapAcr_comp, toCont_evCont, mapAcr_id]
  have hE1 : ∀ z (V : Clopens ℤ_[l]), z ∈ V → mapAcr (A.evCont z) n (EE (ind A) n V) = 1 := fun z V h => by
    rw [EE, mapAcr_toAcr, mapW, WittVector.map_teichmuller, h1 z V h, map_one, map_one]
  have hEmul : ∀ V W : Clopens ℤ_[l], EE (D := A.cont ℤ_[l]) (ind A) n (V ⊓ W) = EE (ind A) n V * EE (ind A) n W :=
    fun V W => by rw [EE, EE, EE, ind_mul, map_mul, map_mul]
  have hEtop : EE (D := A.cont ℤ_[l]) (ind A) n ⊤ = 1 := by rw [EE, ind_top, map_one, map_one]
  have hEbot : EE (D := A.cont ℤ_[l]) (ind A) n ⊥ = 0 := by rw [EE, ind_bot, WittVector.teichmuller_zero, map_zero]
  have hEc := EE_compl (fun z => A.evCont z) (ind A) hinj h1 h0 n
  refine ⟨fun x => lc_of_simple hj hE1 (hS x), fun x hx => zero_of_simple hEmul hEtop hEbot hEc (hS x) hx,
    fun 𝔞 f hf hI => exists_of_lc hEc hj hE1 _ f hf fun z => ?_⟩
  have hcomp : (mapAcr (A.toCont ℤ_[l]) n).comp (mapAcr A.fromBase n) = mapAcr (A.cont ℤ_[l]).fromBase n := by
    refine RingHom.ext fun x => ?_
    rw [RingHom.comp_apply, ← mapAcr_comp, fromBase_comp]
  rw [← hcomp, ← Ideal.map_map]
  exact Ideal.mem_map_of_mem _ (hI z)
end GlobalTheory.CompanionTheory.ContAcr
