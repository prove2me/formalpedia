-- Prove2me | Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:46:20.261653+00:00
-- url     : https://prove2.me/theorems/8dbc0658-c536-579c-87fa-032ac54c66ec
-- title:
--   Lattice Is Adic Complete
-- statement:
--   Definitions and structural lemmas for Lattice Is Adic Complete, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsAdicComplete.lean

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Theorems.hex_82.hex_36.Thm_P2M_CrystallineSemistableComparison_Pb_Lat___dpA_837ee9b15a2f
import Theorems.hex_53.hex_e3.Thm_P2M_CrystallineSemistableComparison_Pb_Lat___ofW_7672a20b59cc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
noncomputable section
namespace GlobalTheory.CompanionTheory.LatCpl
def Cpl (l : ℕ) (G : Type*) [AddCommGroup G] : Prop :=
  (∀ x : G, (∀ n : ℕ, ∃ y : G, x = l ^ n • y) → x = 0) ∧
    ∀ s : ℕ → G, (∀ n : ℕ, ∃ y : G, s (n + 1) - s n = l ^ n • y) →
      ∃ L : G, ∀ n : ℕ, ∃ y : G, L - s n = l ^ n • y
theorem Cpl.ext {l : ℕ} {N P Q : Type*} [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
    (j : N →+ P) (π : P →+ Q) (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hex : ∀ x, π x = 0 ↔ ∃ y, j y = x) (htf : ∀ (n : ℕ) (q : Q), l ^ n • q = 0 → q = 0)
    (hN : Cpl l N) (hQ : Cpl l Q) : Cpl l P := by
  refine ⟨fun x h => ?_, fun s h => ?_⟩
  · have hπx : π x = 0 := hQ.1 _ fun n => by
      obtain ⟨y, hy⟩ := h n
      exact ⟨π y, by rw [hy, map_nsmul]⟩
    obtain ⟨x', rfl⟩ := (hex x).1 hπx
    have : x' = 0 := hN.1 x' fun n => by
      obtain ⟨y, hy⟩ := h n
      have h0 : π y = 0 := htf n _ (by rw [← map_nsmul, ← hy]; exact hπx)
      obtain ⟨y', rfl⟩ := (hex y).1 h0
      exact ⟨y', hj (by rw [hy, map_nsmul])⟩
    rw [this, map_zero]
  · choose y hy using h
    obtain ⟨q, hq⟩ := hQ.2 (fun n => π (s n)) (fun n => ⟨π (y n), by
      rw [← map_sub, ← map_nsmul, hy]⟩)
    choose z hz using hq
    obtain ⟨p, rfl⟩ := hπ q
    choose w hw using fun n => hπ (z n)
    have ht : ∀ n, π (s n + l ^ n • w n - p) = 0 := fun n => by
      rw [map_sub, map_add, map_nsmul, hw, ← hz n]; abel
    choose t ht' using fun n => (hex _).1 (ht n)
    have step : ∀ n, ∃ v : N, t (n + 1) - t n = l ^ n • v := fun n => by
      have e : j (t (n + 1) - t n) = l ^ n • (y n + l • w (n + 1) - w n) := by
        rw [map_sub, ht', ht', smul_sub, smul_add, ← hy, pow_succ, mul_smul]; abel
      have h0 : π (y n + l • w (n + 1) - w n) = 0 := htf n _ (by
        rw [← map_nsmul, ← e]; exact (hex _).2 ⟨_, rfl⟩)
      obtain ⟨v, hv⟩ := (hex _).1 h0
      exact ⟨v, hj (by rw [e, map_nsmul, hv])⟩
    obtain ⟨T, hT⟩ := hN.2 t step
    choose u hu using hT
    refine ⟨j T + p, fun n => ⟨j (u n) + w n, ?_⟩⟩
    have := congrArg j (hu n)
    rw [map_sub, ht', map_nsmul] at this
    rw [smul_add, ← this]; abel
section Lat
open CrystallineSemistableComparison.Pb.Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
def F (i : ℕ) : AddSubgroup (A f ξ l M) :=
  (Ideal.span {f ξ ^ i}).toAddSubgroup.comap (ι f ξ l M).toAddMonoidHom
theorem mem_F {i : ℕ} {x : A f ξ l M} : x ∈ F f ξ l M i ↔ ι f ξ l M x ∈ Ideal.span {f ξ ^ i} := Iff.rfl
def S (i : ℕ) : AddSubgroup B :=
  AddSubgroup.closure {b | ∃ (w : W) (j : ℕ), i ≤ j ∧ b = f w * dpE f ξ l M j}
def co (l M i : ℕ) : ℚ := ((i.factorial : ℚ))⁻¹ * (((l : ℚ) ^ M)⁻¹) ^ i
theorem dpE_eq (i : ℕ) : dpE f ξ l M i = co l M i • f ξ ^ i := by
  simp only [dpE, η, co, smul_pow, smul_smul]
theorem dpE_mem (j : ℕ) : dpE f ξ l M j ∈ Ideal.span {f ξ ^ j} := by
  rw [dpE_eq, Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
variable {f ξ l}
variable (f ξ l)
def gA (i : ℕ) (w : W) : A f ξ l M := ofW f ξ l M w * dpA f ξ l M i
theorem ι_gA (i : ℕ) (w : W) : ι f ξ l M (gA f ξ l M i w) = f w * dpE f ξ l M i := by
  rw [gA, map_mul, ι_ofW, ι_dpA]
theorem gA_mem (i : ℕ) (w : W) : gA f ξ l M i w ∈ F f ξ l M i := by
  rw [mem_F, ι_gA]
  exact Ideal.mul_mem_left _ _ (dpE_mem f ξ l M i)
def gF (i : ℕ) : W →+ F f ξ l M i :=
  AddMonoidHom.mk' (fun w => ⟨gA f ξ l M i w, gA_mem f ξ l M i w⟩) fun a b => by
    apply Subtype.ext
    show gA f ξ l M i (a + b) = gA f ξ l M i a + gA f ξ l M i b
    simp only [gA, map_add, add_mul]
variable {f ξ l}
end Lat
end GlobalTheory.CompanionTheory.LatCpl


