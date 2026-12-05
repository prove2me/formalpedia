-- Prove2me | solution 1 for GlobalTheory.SplitGen.exists_places
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:38:10.046255+00:00
-- url     : https://prove2.me/submissions/7219b24a-13ae-4710-94a0-7f2aaa00832f

import Mathlib
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ErrorDataOfNormGenerators
import Theorems.hex_52.hex_43.Thm_Formalism_MainNotions_Gaps_LevGap_finrank_F
import Theorems.hex_72.hex_79.Thm_Formalism_MainNotions_Gaps_LevGap_split_F
import Theorems.hex_b7.hex_7d.Thm_GlobalTheory_HostSplit_split_of_one_mod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Pj GlobalTheory.Mem GlobalTheory.EX GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.FieldSize
open GlobalTheory GlobalTheory.SplitGen
theorem solution {R : Ranks} (H : Host R) {p : ℕ} (hp : p.Prime) (hc : p % (H.QS * H.q * H.d) = 1)
    (ι : Type) [Fintype ι] (hι : Fintype.card ι = R.f) :
    ∃ φ : ι → HeightOneSpectrum (𝓞 H.F), Function.Injective φ ∧ ∀ v, (p : 𝓞 H.F) ∈ (φ v).asIdeal := by
  have h1 := Formalism.MainNotions.Gaps.LevGap.split_F H p hp (GlobalTheory.HostSplit.split_of_one_mod R H p hp hc).1
  have hpos : 0 < Module.finrank ℚ H.F := Module.finrank_pos
  have hfin : {v : HeightOneSpectrum (𝓞 H.F) | (p : 𝓞 H.F) ∈ v.asIdeal}.Finite :=
    Set.finite_of_ncard_pos (by rw [h1]; exact hpos)
  haveI := hfin.to_subtype
  have h2 : Nat.card ι = Nat.card {v : HeightOneSpectrum (𝓞 H.F) | (p : 𝓞 H.F) ∈ v.asIdeal} := by
    rw [Nat.card_coe_set_eq, h1, Formalism.MainNotions.Gaps.LevGap.finrank_F, Nat.card_eq_fintype_card, hι]
  obtain ⟨e⟩ := Finite.card_eq.1 h2
  exact ⟨fun v => (e v).1, Subtype.val_injective.comp e.injective, fun v => (e v).2⟩
