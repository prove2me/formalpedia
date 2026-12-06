-- Prove2me | solution 1 for GlobalTheory.NL.PoleCrys.solvable
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:10:29.368376+00:00
-- url     : https://prove2.me/submissions/81b160e5-34a6-4fa1-b67d-6acbdd333467

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChiGamPowNeOne
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesDataLevIsExpansionAtZeta
import Definitions.hex_2a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxUnramifiedActsOnLetterIdempotentImage
import Definitions.hex_e7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenDiscConvergentRingWithExpansions
import Definitions.hex_31.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachModulePeriodMapToBcris
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachLatticeMatricesGammaPhi
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEvaluationConvergentSeriesBcris
import Definitions.hex_5b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBeta
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_b0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulLeft
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_33.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCocycleSolutionConv
import Definitions.hex_2e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrob
import Definitions.hex_43.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZgFormulaStatement
import Definitions.hex_76.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrCocyclePolesFrobeniusQCrystalline
import Theorems.hex_52.hex_b8.Thm_GlobalTheory_Cyc_act_X
import Theorems.hex_62.hex_a5.Thm_GlobalTheory_Cyc_act_apply
import Theorems.hex_9d.hex_58.Thm_GlobalTheory_HWL_InvCont_map_cyc
import Theorems.hex_52.hex_0c.Thm_GlobalTheory_NL_CycRing_rings_cyclotomic
import Theorems.hex_d2.hex_1b.Thm_GlobalTheory_NL_WCont_over_letters
import Theorems.hex_53.hex_80.Thm_P2M_GlobalTheory_HWL_Cmp__L_apply_f84d1be9e8fb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
namespace GlobalTheory.NL
open WCont GlobalTheory.HWL.InvCont
set_option maxHeartbeats 1000000
theorem exists_cocycle_solution_conv : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ (r m k : ℕ) (J : Multiset ℕ) (G Pm Pm' : Matrix (Fin r) (Fin r) (AA K LL)) (y z : Fin r → AA K LL), let Λ : AA K LL := (J.map fun j => (W.φA ^ j) W.Q).prod; let γL : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K)) → LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K)) := fun a i => PowerSeries.subst (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1) (W.γ₀ W.gam PowerSeries.X)) (a i); (∀ i j, (G - 1) i j ∈ Ideal.span {(letπ : AA K LL)}) → Pm * Pm' = (W.Q ^ k) • (1 : Matrix (Fin r) (Fin r) (AA K LL)) → (W.γA W.gam W.Q ^ m) • (Pm * G.map W.φA) = (W.Q ^ m) • (G * Pm.map (W.γA W.gam)) → (∀ j, z j ∈ Ideal.span {(letπ : AA K LL)}) → (W.Q ^ m * Λ) • G.mulVec (fun j => W.γA W.gam (y j)) - (W.Q ^ m * W.γA W.gam Λ) • y = (Λ * W.γA W.gam Λ) • (Pm.mulVec (fun j => W.φA (z j)) - (W.Q ^ m) • z) → ∃ (w : Fin r → LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K))) (p : ℕ), (∀ j i, PowerSeries.constantCoeff (w j i) = 0) ∧ (∀ j i, GlobalTheory.HWL.Conv (GlobalTheory.HWL.logS LL ^ p * w j i)) ∧ (G.map GlobalTheory.HWL.toLL).mulVec (fun j => γL (w j)) - w = fun j => GlobalTheory.HWL.toLL (z j) := by
  intro D HW l _ K s LL h W r m k J G Pm Pm' y z Λ γL hG hP hGP hz hy
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  have hle : K0 K ≤ K.1 := inf_le_left
  haveI : FiniteDimensional ℚ_[l] ↥(K0 K) := FiniteDimensional.of_injective
    (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion_injective hle)
  haveI : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨χ, -, hφ, hγ, -, hQ, hu, -⟩ := GlobalTheory.NL.CycRing.rings_cyclotomic D HW l K s LL h
  have eφ : W.φA = letφ (phi l ↥(OL LL)) := congrArg letφ hφ
  have eγ : W.γA W.gam = letγ (act l ↥(OL LL) (χ W.gam : ℤ_[l])) := congrArg letγ (hγ _)
  have eL : γL = fun a i => act l ↥LL.1 (χ W.gam : ℤ_[l]) (a i) := by
    funext a i
    change PowerSeries.subst (PowerSeries.map _ (W.γ₀ W.gam X)) _ = _
    rw [show W.γ₀ W.gam = _ from hγ _, act_X, map_cyc, act_apply]
  rw [eγ, eφ] at hGP hy
  obtain ⟨w, h0, hc, hw⟩ := over_letters s r _ m k h.1 h.2.1 (χ W.gam) hu J W.Q Λ (funext hQ) (by rw [← eφ])
    G Pm Pm' y z hG hP hGP hz hy
  exact ⟨w, _, h0, hc, by rw [eL]; exact hw⟩
end GlobalTheory.NL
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
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.PerMap
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.PoleCrys
set_option maxHeartbeats 1000000
theorem solution (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime]
    (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (hL : Laws (HW l) (F l) h) (J : Multiset ℕ) (r : ℕ)
    (C : Set (LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K)))) (t : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K)))
    (hC : ∀ (p : ℕ) (w : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K))), (∀ i, Conv (logS LL ^ p * w i)) →
      t ^ p * w ∈ C) :
    Solvable (((HW l).W K s LL h).γA ((HW l).W K s LL h).gam) ((HW l).W K s LL h).φA
      (γL (SerL (HW l) (F l) h hL) ((HW l).W K s LL h).gam) ((HW l).W K s LL h).Q
      (J.map fun j => (((HW l).W K s LL h).φA ^ j) ((HW l).W K s LL h).Q).prod C t r := by
  intro m k H Pm Pm' y z h1 h2 h3 h4 h5
  obtain ⟨w, p, k1, k2, k3⟩ := GlobalTheory.NL.exists_cocycle_solution_conv D HW l K s LL h r m k J H Pm Pm' y z h1 h2 h3 h4 h5
  refine ⟨w, p, k1, fun j => hC p _ (k2 j), ?_⟩
  exact (congrArg (fun f => (H.map (toL _ _ _)).mulVec f - w)
    (funext fun j => γL_apply (SerL (HW l) (F l) h hL) _ (w j))).trans k3
