-- Prove2me | solution 1 for GlobalTheory.UnramIdem.exists_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:09:06.986483+00:00
-- url     : https://prove2.me/submissions/83e06436-0d32-4f1f-94c6-16fcae7d23a5

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_15.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumRootsOfUnity
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Theorems.hex_d9.hex_dc.Thm_GlobalTheory_UnramIdem_emb_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL Polynomial
open scoped Formalism.Per
open GlobalTheory GlobalTheory.UnramIdem
variable {l : ℕ} [Fact l.Prime]
variable {K LL : FinExt l} {ι : Type} [Fintype ι] (emb : ι → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1))
namespace GlobalTheory.UnramIdem
theorem _root_.solution (hemb : Function.Injective emb) : ∃ M : ℕ, 0 < M ∧ ¬ l ∣ M ∧
    ∀ i j, i ≠ j → ∃ w : ↥(K0 K), w ^ M = 1 ∧ emb i w ≠ emb j w := by
  have h1 : ∀ p : ι × ι, ∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧
      (p.1 ≠ p.2 → ∃ w : ↥(K0 K), w ^ m = 1 ∧ emb p.1 w ≠ emb p.2 w) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨1, one_pos, (Fact.out : l.Prime).not_dvd_one, fun h => absurd hij h⟩
    · by_contra hc
      refine hij (hemb (emb_ext K _ _ fun c m hm hl hx => ?_))
      by_contra hne
      exact hc ⟨m, hm, hl, fun _ => ⟨c, hx, hne⟩⟩
  choose μ h0 hl hμ using h1
  refine ⟨∏ p, μ p, Finset.prod_pos fun p _ => h0 p, fun h => ?_, fun i j hij => ?_⟩
  · obtain ⟨t, -, ht⟩ := (Prime.dvd_finsetProd_iff (Fact.out : l.Prime).prime _).mp h
    exact hl t ht
  · obtain ⟨w, hw, hne⟩ := hμ (i, j) hij
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem μ (Finset.mem_univ (i, j))
    exact ⟨w, by rw [hd, pow_mul, hw, one_pow], hne⟩
end GlobalTheory.UnramIdem
