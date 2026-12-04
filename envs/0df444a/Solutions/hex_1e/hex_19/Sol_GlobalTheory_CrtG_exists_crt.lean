-- Prove2me | solution 1 for GlobalTheory.CrtG.exists_crt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:08:33.102672+00:00
-- url     : https://prove2.me/submissions/795205a2-b11b-46af-a88c-9b3e538cc0f7

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_42.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_EmbeddingIntegerAlgebraMap
import Definitions.hex_13.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerOneModGAtPlaceZeroElsewhere
import Theorems.hex_00.hex_c9.Thm_GlobalTheory_CrtG_gS_ne_zero
import Theorems.hex_05.hex_69.Thm_Formalism_HermitianLattices_Ext_L3_idealPowerSpanBounds_ne_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CrtG
namespace GlobalTheory.CrtG
theorem _root_.solution (D : D7) (p : PlF D) :
    ∃ a₀ : 𝓞 D.host.F,
      (∃ s : 𝓞 D.host.F, s ∉ p.asIdeal ∧ s * (a₀ - 1) ∈ Ideal.span {((gS D : ℕ) : 𝓞 D.host.F)}) ∧
      ∀ p' : PlF D, p' ≠ p → ∃ s : 𝓞 D.host.F, s ∉ p'.asIdeal ∧
        s * a₀ ∈ Ideal.span {((gS D : ℕ) : 𝓞 D.host.F)} := by
  set G : Ideal (𝓞 D.host.F) := Ideal.span {((gS D : ℕ) : 𝓞 D.host.F)} with hGdef
  have hG : G ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, hGdef, Ideal.span_singleton_eq_bot]
    exact_mod_cast gS_ne_zero D
  have hirr : Irreducible p.asIdeal := (Ideal.prime_of_isPrime p.ne_bot p.isPrime).irreducible
  obtain ⟨k, A, hA, hGA⟩ := WfDvdMonoid.max_power_factor hG hirr
  have hAp : ¬ A ≤ p.asIdeal := fun h => hA (Ideal.dvd_iff_le.2 h)
  have hsup : p.asIdeal ⊔ A = ⊤ := p.isMaximal.out.2 _ (left_lt_sup.2 hAp)
  have hcop : IsCoprime (p.asIdeal ^ k) A :=
    IsCoprime.pow_left ((Ideal.isCoprime_iff_sup_eq).2 hsup)
  obtain ⟨j, hj, a₀, ha₀, hja⟩ := (Ideal.isCoprime_iff_exists).1 hcop
  refine ⟨a₀, ?_, ?_⟩
  · obtain ⟨s, hsA, hsp⟩ := Set.not_subset.1 hAp
    refine ⟨s, hsp, ?_⟩
    have h1 : s * (a₀ - 1) = -(j * s) := by
      have : a₀ - 1 = -j := by rw [← hja]; ring
      rw [this]; ring
    rw [h1, hGA]
    exact neg_mem (Ideal.mul_mem_mul hj hsA)
  · intro p' hp'
    have hnot : ¬ p.asIdeal ^ k ≤ p'.asIdeal := by
      intro h
      have hle : p.asIdeal ≤ p'.asIdeal := p'.isPrime.le_of_pow_le h
      exact hp' (IsDedekindDomain.HeightOneSpectrum.ext
        (p.isMaximal.eq_of_le p'.isPrime.ne_top hle).symm)
    obtain ⟨s, hsk, hsp'⟩ := Set.not_subset.1 hnot
    refine ⟨s, hsp', ?_⟩
    rw [hGA]
    exact Ideal.mul_mem_mul hsk ha₀
end GlobalTheory.CrtG
