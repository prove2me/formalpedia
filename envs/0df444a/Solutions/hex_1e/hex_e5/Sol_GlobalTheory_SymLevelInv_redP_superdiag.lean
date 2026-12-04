-- Prove2me | solution 1 for GlobalTheory.SymLevelInv.redP_superdiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:44:52.411364+00:00
-- url     : https://prove2.me/submissions/75e22503-745b-437b-bf50-edab55cfff89

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Theorems.hex_4f.hex_3f.Thm_GlobalTheory_SymLevelInv_intAt_sum
import Theorems.hex_8f.hex_3d.Thm_P2M_GlobalTheory_SymLevelInv_reduction_sum__7716e76d76c7
import Theorems.hex_3d.hex_26.Thm_GlobalTheory_SymLevelInv_entB_zero
import Theorems.hex_c3.hex_cb.Thm_GlobalTheory_SymLevelInv_mat_intAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymLevelInv
open Loc LocE
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
variable {P q}
namespace GlobalTheory.SymLevelInv
theorem _root_.solution {k₀ rS r t n : ℕ} (hr : k₀ + rS < r) (hn : r ≤ n)
    {g : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)} (hg : g ∈ JGsym P q k₀ rS r t n 0) (ex : ℕ → ℕ) :
    redP P (∑ i ∈ Finset.range (k₀ - 1), entB q k₀ 0 n 0 n ex ex g.toLinearMap i (i + 1) +
      ∑ i ∈ Finset.range (r - k₀ - 1), entB q k₀ 0 n 0 n ex ex g.toLinearMap (k₀ + i) (k₀ + i + 1)) =
    ∑ i ∈ Finset.range (k₀ - 1), redP P (mat g i (i + 1)) +
      ∑ i ∈ Finset.range (r - k₀ - 1), redP P (mat g (k₀ + i) (k₀ + i + 1)) := by
  have e1 : ∑ i ∈ Finset.range (k₀ - 1), entB q k₀ 0 n 0 n ex ex g.toLinearMap i (i + 1) =
      ∑ i ∈ Finset.range (k₀ - 1), mat g i (i + 1) :=
    Finset.sum_congr rfl fun i hi => by
      rw [Finset.mem_range] at hi
      exact entB_zero q k₀ n ex _ (by omega) (by omega)
  have e2 : ∑ i ∈ Finset.range (r - k₀ - 1), entB q k₀ 0 n 0 n ex ex g.toLinearMap (k₀ + i) (k₀ + i + 1) =
      ∑ i ∈ Finset.range (r - k₀ - 1), mat g (k₀ + i) (k₀ + i + 1) :=
    Finset.sum_congr rfl fun i hi => by
      rw [Finset.mem_range] at hi
      exact entB_zero q k₀ n ex _ (by omega) (by omega)
  have i1 : ∀ i ∈ Finset.range (k₀ - 1), IntAt P (mat g i (i + 1)) := fun i hi => by
    rw [Finset.mem_range] at hi
    exact mat_intAt hg _ _ (by omega)
  have i2 : ∀ i ∈ Finset.range (r - k₀ - 1), IntAt P (mat g (k₀ + i) (k₀ + i + 1)) := fun i hi => by
    rw [Finset.mem_range] at hi
    exact mat_intAt hg _ _ (by omega)
  rw [e1, e2, reduction_add (intAt_sum P _ _ i1) (intAt_sum P _ _ i2), reduction_sum₂ P _ _ i1, reduction_sum₂ P _ _ i2]
end GlobalTheory.SymLevelInv
