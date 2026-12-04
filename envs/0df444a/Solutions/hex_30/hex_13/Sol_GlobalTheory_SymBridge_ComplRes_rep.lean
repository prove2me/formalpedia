-- Prove2me | solution 1 for GlobalTheory.SymBridge.ComplRes.rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:41.312552+00:00
-- url     : https://prove2.me/submissions/890640f1-085d-46a5-befc-cae13bf737a3

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Theorems.hex_47.hex_6d.Thm_GlobalTheory_SymBridge_ComplRes_dvd_of_v
import Theorems.hex_c3.hex_d1.Thm_GlobalTheory_SymBridge_ComplRes_exists_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.ComplRes
variable {E k : Type} [Field E] [NumberField E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ}
namespace GlobalTheory.SymBridge.ComplRes
theorem _root_.solution (h : IsCompl P q ι ϖ) (hu : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) (n : ℕ) (x : k) (hx : x ∈ 𝒪[k]) :
    ∃! i : ℕ, i < q ^ n ∧ valuation k (x - (i : k)) ≤ valuation k ((ϖ : k) ^ n) := by
  rw [Valuation.mem_integer_iff] at hx
  obtain ⟨i, hi, hv⟩ := exists_rep h hu n x hx
  refine ⟨i, ⟨hi, by rwa [map_pow]⟩, ?_⟩
  rintro i' ⟨hi', hv'⟩
  rw [map_pow] at hv'
  have hd : valuation k (((i : ℤ) - (i' : ℤ) : ℤ) : k) ≤ valuation k (ϖ : k) ^ n := by
    have e : (((i : ℤ) - (i' : ℤ) : ℤ) : k) = (x - (i' : k)) - (x - (i : k)) := by push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le hv' hv)
  have := dvd_of_v h hu n _ hd
  have hmod : i' ≡ i [MOD q ^ n] := by
    rw [Nat.modEq_iff_dvd]; push_cast; exact this
  exact hmod.eq_of_lt_of_lt hi' hi
end GlobalTheory.SymBridge.ComplRes
