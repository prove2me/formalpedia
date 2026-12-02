-- Prove2me | solution 1 for GlobalTheory.TateLimit.exists_kill_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:41:58.007077+00:00
-- url     : https://prove2.me/submissions/0a677367-bba0-47f3-961d-4d183ec1c39f

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Definitions.hex_54.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DecompositionGroupMulEquivLocalGaloisCyclotomicStatement
import Definitions.hex_8e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionGroupCyclotomicCharacterZpowNStatement
import Definitions.hex_59.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntLengthEqOfCardQuotientEqCardSubmoduleStatement
import Definitions.hex_e6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntTorsionFreeOfCardQuotientPowStatement
import Definitions.hex_77.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntModuleFiniteOfSeparatedOfFiniteQuotientAStatement
import Definitions.hex_be.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QzTorsionZmodEmbeddingStatement
import Definitions.hex_64.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoboundaryOfSubsingletonContCohomologyThreStatement
import Definitions.hex_aa.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCardStatement
import Definitions.hex_cd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContCohomologyTransportMulEquivStatement
import Definitions.hex_4a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntTwoCocycleEqPowSmulOfReductionCoboundaryStatement
import Definitions.hex_35.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModLThreeCocycleConditionStatement
import Definitions.hex_aa.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisibleStatement
import Definitions.hex_39.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sha1TorsionLevelFiltrationStatement
import Definitions.hex_6b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCardCokerKerPadicModPowStatement
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
import Theorems.hex_dd.hex_3b.Thm_GlobalTheory_TateLimit_lpow_anti
import Theorems.hex_d8.hex_a1.Thm_GlobalTheory_TateLimit_lpow_sep
import Theorems.hex_e3.hex_1b.Thm_GlobalTheory_TateLimit_exists_iota
import Theorems.hex_e6.hex_0a.Thm_GlobalTheory_TateLimit_local_tate_duality_h2_limit
import Theorems.hex_36.hex_eb.Thm_GlobalTheory_TateLimit_finite_pi
import Theorems.hex_d0.hex_41.Thm_GlobalTheory_TateLimit_exists_kill

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open GlobalTheory GlobalTheory.TateLimit
open GlobalTheory.Published GlobalTheory.Published.PoitouTate
attribute [local instance] neZero_prime_pow finite_tdual
variable {l : ℕ} [Fact l.Prime]
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
variable (D : LData F Ω l) (e : ℤ)
  (hF : LocalFinitenessK) (hT : LocalTateDualityK)
  (hN : ∀ r, 0 < r → ∃ j, NineTermExact D.S D.A (redChar D.chi r) j (zr D (e + 1) r)
    (contAction_zr D (e + 1) r))
  (hS : ∀ r, 0 < r → ShaDual D.S D.A (redChar D.chi r) (zr D (e + 1) r))
  (h3 : Subsingleton (Hn (zr D (e + 1) 1) 3))
include hF hT
namespace GlobalTheory.TateLimit
theorem _root_.solution (he : e ≠ 0) : ∃ m : ℕ,
    ∀ p : ∀ v : D.S, H2 ((zlTw D (e + 1)).comp (locFam D.S D.A v)), (l : ℤ_[l]) ^ m • p = 0 := by
  obtain ⟨c, hc⟩ := exists_kill D e he
  obtain ⟨ι, -, h2, -⟩ := exists_iota D.chi e c
  have hart : ∀ v : D.S, IsArtinian ℤ_[l] (H2 ((zlTw D (e + 1)).comp (locFam D.S D.A v))) :=
    fun v => by
      have : Finite (H0 ((qzTw D e).comp (locFam D.S D.A v))) :=
        ((Set.finite_range ι).subset fun a ha => (h2 a).1 (hc v a ha)).to_subtype
      have h := local_tate_duality_h2_limit hF hT D e v
      have h' : Module.length ℤ_[l] (H0 ((qzTw D e).comp (locFam D.S D.A v))) ≠ ⊤ :=
        Module.length_ne_top
      rw [← h, Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian] at h'
      exact h'.2
  have := finite_pi D e hF hT
  obtain ⟨m, hm⟩ := IsArtinian.monotone_stabilizes (R := ℤ_[l])
    (M := ∀ v : D.S, H2 ((zlTw D (e + 1)).comp (locFam D.S D.A v)))
    ⟨fun r => OrderDual.toDual (lpow l _ r), fun r s h => lpow_anti _ h⟩
  refine ⟨m, fun p => lpow_sep (l := l) _ _ fun r => ?_⟩
  have hp : (l : ℤ_[l]) ^ m • p ∈ lpow l _ m := ⟨p, rfl⟩
  rcases le_total m r with h | h
  · exact (OrderDual.toDual.injective (hm r h)).le hp
  · exact lpow_anti _ h hp
end GlobalTheory.TateLimit
