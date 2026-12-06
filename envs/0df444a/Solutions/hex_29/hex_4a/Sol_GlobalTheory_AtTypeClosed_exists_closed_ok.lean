-- Prove2me | solution 1 for GlobalTheory.AtTypeClosed.exists_closed_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:19:18.577341+00:00
-- url     : https://prove2.me/submissions/ff86262b-3349-47d0-983c-029abe4e52b9

import Mathlib
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAtTypeAndOrd
import Definitions.hex_70.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RanksFourToFrame
import Theorems.hex_0e.hex_a7.Thm_GlobalTheory_AtTypeClosed_powChars_ok
import Theorems.hex_00.hex_d7.Thm_GlobalTheory_AtTypeClosed_powChars_ne_one
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_AtTypeClosed_atType_of_ok
import Theorems.hex_e3.hex_31.Thm_Formalism_L2_Col_ciRowSG
import Theorems.hex_07.hex_31.Thm_Formalism_L2_Col_exampleFields_degree
import Theorems.hex_4d.hex_e9.Thm_Formalism_L2_Col_primes_over_one_mod_four
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.AtTypeClosed
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
open Formalism.L2.Host
namespace GlobalTheory.AtTypeClosed
theorem _root_.solution : ∃ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S₀ : Set ℕ) (mu : Tup X.F X.E X.K S₀)
    (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (P : rowSG Pr sel mu) (k : Type) (_ : Field k) (_ : ValuativeRel k)
    (_ : TopologicalSpace k) (_ : IsNonarchimedeanLocalField k) (ι : X.E →+* k) (s : ℕ) (S : SymData k s R.k),
    X.Ok ∧ Pr.Ok ∧ Ch.Ok ∧ X.f = R.f ∧ chiP Ch P.1 0 ≠ 1 ∧ 4 ≤ R.m ∧ AtType Ch sel mu cst σ₀ P ι S := by
  have hX := exampleFields_ok (cycQ nd2N) le_rfl
  have hPr := examplePrimes_ok (cycQ nd2N) le_rfl
  have hf : (nd2X (cycQ nd2N) le_rfl).f = ranksFour.f := exampleFields_degree _ _
  have h4 := primes_over_one_mod_four (cycQ nd2N) le_rfl
  have hg : ∀ i, 2 * 4 + 1 < (toyPrimes (cycQ nd2N) le_rfl).g i :=
    Fin.forall_fin_two.2 ⟨lt_trans (by norm_num) example_primes_gt_sixteen.1, lt_trans (by norm_num) example_primes_gt_sixteen.2⟩
  have h0 : ∃ Ch : Chars (nd2X (cycQ nd2N) le_rfl) (toyPrimes (cycQ nd2N) le_rfl) (1 + 1), Ch.Ok := exampleCharacters_exist _ _
  have σ₀ := toyComplexEmbedding (cycQ nd2N) le_rfl
  revert hX hPr hf h4 hg h0 σ₀
  generalize toyPrimes (cycQ nd2N) le_rfl = Pr
  revert Pr
  generalize nd2X (cycQ nd2N) le_rfl = X
  intro Pr hX hPr hf h4 hg h0 σ₀
  obtain ⟨Ch₀, hCh₀⟩ := h0
  have hCh : (powChars Ch₀ (2 + 2)).Ok := powChars_ok hPr hCh₀ hg
  obtain ⟨w, hw⟩ : (Pr.vG 0).Nonempty := Finset.card_pos.1 (by rw [hPr.vG_card 0, hf]; decide)
  have hw' : w ∈ Pr.vGs := by
    classical
    exact Finset.mem_union.2 (Or.inl hw)
  let P : rowSG Pr (fun _ => w) (mu0 X.F X.E X.K ∅) := ⟨w, by rw [ciRowSG]; exact hw'⟩
  obtain ⟨k, i1, i2, i3, i4, ι, S, hS⟩ := atType_of_ok hX hPr (R := ranksFour) (Ch := powChars Ch₀ (2 + 2)) hCh h4 (fun _ => w) ∅ σ₀ P
  refine ⟨X, Pr, ranksFour, powChars Ch₀ (2 + 2), _, _, _, _, σ₀, P, k, i1, i2, i3, i4, ι, _, S, hX, hPr, hCh, hf, ?_, le_rfl, hS⟩
  unfold chiP
  rw [dif_pos hw']
  exact powChars_ne_one hCh ⟨w, hw'⟩
end GlobalTheory.AtTypeClosed
