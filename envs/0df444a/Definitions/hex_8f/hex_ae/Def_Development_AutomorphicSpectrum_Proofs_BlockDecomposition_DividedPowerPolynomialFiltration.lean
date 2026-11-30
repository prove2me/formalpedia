-- Prove2me | Definitions.hex_8f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerPolynomialFiltration
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerPolynomialFiltration
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:24:02.772429+00:00
-- url     : https://prove2.me/theorems/8fae233c-752a-5619-aa86-4daa3f9232b6
-- title:
--   Divided Power Polynomial Filtration
-- statement:
--   Definitions and structural lemmas for Divided Power Polynomial Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerPolynomialFiltration.lean

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Theorems.hex_79.hex_da.Thm_GlobalTheory_LogCris_fil_anti
import Theorems.hex_18.hex_97.Thm_GlobalTheory_LogCris_fil_zero
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
namespace GlobalTheory.CompanionTheory.PDFil
variable {B : Type} [CommRing B] {J : Ideal B}
theorem fil_mul_le (δ : DividedPowers J) (a c : ℕ) :
    GlobalTheory.PDA.fil δ a * GlobalTheory.PDA.fil δ c ≤ GlobalTheory.PDA.fil δ (a + c) := by
  unfold GlobalTheory.PDA.fil
  rw [Ideal.span_mul_span']
  refine Ideal.span_mono ?_
  rintro _ ⟨_, ⟨l, hl, hn, rfl⟩, _, ⟨m, hm, hk, rfl⟩, rfl⟩
  refine ⟨l ++ m, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.1 hp with h | h
    · exact hl p h
    · exact hm p h
  · simp only [List.map_append, List.sum_append]
    omega
  · simp only [List.map_append, List.prod_append]
theorem fil_anti (δ : DividedPowers J) {a c : ℕ} (h : a ≤ c) :
    GlobalTheory.PDA.fil δ c ≤ GlobalTheory.PDA.fil δ a := by
  refine Ideal.span_mono ?_
  rintro b ⟨l, h1, h2, h3⟩
  exact ⟨l, h1, h.trans h2, h3⟩
theorem fil_zero (δ : DividedPowers J) : GlobalTheory.PDA.fil δ 0 = ⊤ :=
  (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨[], by simp, by simp, by simp⟩)
def coefFil (δ : DividedPowers J) (Q : PDPoly B) (r : ℕ) : Submodule B Q.P where
  carrier := {z | ∀ k, Q.e.repr z k ∈ GlobalTheory.PDA.fil δ (r - k)}
  add_mem' := by
    intro x y hx hy k
    simpa using Ideal.add_mem _ (hx k) (hy k)
  zero_mem' := by
    intro k
    simp
  smul_mem' := by
    intro c x hx k
    simpa using Ideal.mul_mem_left _ c (hx k)
theorem mem_coefFil_zero (δ : DividedPowers J) (Q : PDPoly B) (z : Q.P) :
    z ∈ coefFil δ Q 0 := by
  intro k
  simp [fil_zero]
theorem smul_e_mem_coefFil (δ : DividedPowers J) (Q : PDPoly B) {r k : ℕ} {b : B}
    (hb : b ∈ GlobalTheory.PDA.fil δ (r - k)) : b • Q.e k ∈ coefFil δ Q r := by
  intro j
  by_cases h : j = k
  · subst h
    simpa using hb
  · have : Q.e.repr (b • Q.e k) j = 0 := by
      simp [Finsupp.single_apply, Ne.symm h]
    rw [this]
    exact Ideal.zero_mem _
theorem eq_sum_repr (Q : PDPoly B) (z : Q.P) :
    z = ∑ k ∈ (Q.e.repr z).support, Q.e.repr z k • Q.e k := by
  conv_lhs => rw [← Q.e.linearCombination_repr z]
  rfl
theorem smul_e_mul_smul_e_mem (δ : DividedPowers J) (Q : PDPoly B) {a c k l : ℕ} {b b' : B}
    (hb : b ∈ GlobalTheory.PDA.fil δ (a - k)) (hb' : b' ∈ GlobalTheory.PDA.fil δ (c - l)) :
    (b • Q.e k) * (b' • Q.e l) ∈ coefFil δ Q (a + c) := by
  have h1 : b * b' ∈ GlobalTheory.PDA.fil δ (a + c - (k + l)) :=
    fil_anti δ (by omega) (fil_mul_le δ _ _ (Ideal.mul_mem_mul hb hb'))
  rw [smul_mul_smul_comm, Q.e_mul, ← nsmul_eq_mul, smul_comm]
  exact nsmul_mem (smul_e_mem_coefFil δ Q h1) _
theorem mul_mem_coefFil (δ : DividedPowers J) (Q : PDPoly B) {a c : ℕ} {z w : Q.P}
    (hz : z ∈ coefFil δ Q a) (hw : w ∈ coefFil δ Q c) : z * w ∈ coefFil δ Q (a + c) := by
  rw [eq_sum_repr Q z, eq_sum_repr Q w, Finset.sum_mul_sum]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun l _ ↦
    smul_e_mul_smul_e_mem δ Q (hz k) (hw l)
def coefIdeal (δ : DividedPowers J) (Q : PDPoly B) (r : ℕ) : Ideal Q.P where
  carrier := coefFil δ Q r
  add_mem' := (coefFil δ Q r).add_mem
  zero_mem' := (coefFil δ Q r).zero_mem
  smul_mem' := by
    intro c x hx
    simpa using mul_mem_coefFil δ Q (mem_coefFil_zero δ Q c) hx
end GlobalTheory.CompanionTheory.PDFil


