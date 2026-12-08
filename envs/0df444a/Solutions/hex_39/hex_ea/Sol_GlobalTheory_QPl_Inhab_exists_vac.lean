-- Prove2me | solution 1 for GlobalTheory.QPl.Inhab.exists_vac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T06:39:15.952936+00:00
-- url     : https://prove2.me/submissions/ac36516c-355f-4908-9b3d-19bf3c2b961d

import Mathlib
import Definitions.hex_e3.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsOneComb
import Definitions.hex_7b.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDoubleDescentRanksOneThreeFive
import Definitions.hex_ec.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDoubleStep
import Definitions.hex_34.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHeisenbergCombinationSplitPlaceDatumStatement
import Definitions.hex_36.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExchangeToPositionOneUniformInLevelStatement
import Definitions.hex_3b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalZetaIntegralOpenSubgroup
import Definitions.hex_c4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSchrodingerModelUniqTransportExistsStatement
import Definitions.hex_d4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedEmbeddingAffPtUncurry
import Definitions.hex_e7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstVertexParahoricLevelChainTwist
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_68.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDoubleDescentOfParity
import Theorems.hex_f1.hex_f7.Thm_GlobalTheory_QPl_Inhab_isHalf_of_mem_vacSet
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_QPl_Inhab_exists_fixed_vacSet
import Theorems.hex_12.hex_41.Thm_GlobalTheory_QPl_Inhab_exists_model_of_fixed
import Theorems.hex_54.hex_cf.Thm_GlobalTheory_QPl_Inhab_idem_orth
import Theorems.hex_0d.hex_2c.Thm_GlobalTheory_QPl_Inhab_exists_fixed_all
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_GlEmbed_hQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod ValuativeRel
open GlobalTheory.Unf.Inhab GlobalTheory.QPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.QPl GlobalTheory.QPl.Inhab
namespace GlobalTheory.QPl.Inhab
theorem _root_.solution {D : D7} {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {σ : ℕ} {S : Dbl2 ψ σ} {ι : Type} [Finite ι]
    (Q : ι → QStep S) (hQ : Function.Injective fun i => (Q i).q.v) :
    ∃ f₁ f₂, f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ IsThetaFunO ψ _ _ f₁ ∧ IsThetaFunO ψ _ _ f₂ ∧ ∀ i, (Q i).Vac f₁ f₂ := by
  have ha : ∀ i j, i ≠ j → cA D ((Q i).q.e + cA D (Q i).q.e) * ((Q j).q.e + cA D (Q j).q.e) = 0 :=
    fun i j h => idem_orth _ _ fun e => h (hQ e)
  obtain ⟨f₁, t₁, z₁, h₁⟩ := exists_fixed_all hψ _ ha (fun i => vacSet ψ (ofSplit (Q i).q) (Q i).F.G₀ (Q i).F.G₁)
    (fun i u hu => isHalf_of_mem_vacSet hu) fun i U hU f hf f0 h => exists_fixed_vacSet hψ _ _ _ U hU hf f0 h
  obtain ⟨f₂, t₂, z₂, h₂⟩ := exists_fixed_all hψ _ ha (fun i => vacSet ψ (ofSplit (Q i).q) (Q i).F.G₁ (Q i).F.G₂)
    (fun i u hu => isHalf_of_mem_vacSet hu) fun i U hU f hf f0 h => exists_fixed_vacSet hψ _ _ _ U hU hf f0 h
  exact ⟨f₁, f₂, z₁, z₂, t₁, t₂, fun i => ⟨exists_model_of_fixed hψ _ _ _ t₁ (h₁ i), exists_model_of_fixed hψ _ _ _ t₂ (h₂ i)⟩⟩
end GlobalTheory.QPl.Inhab
