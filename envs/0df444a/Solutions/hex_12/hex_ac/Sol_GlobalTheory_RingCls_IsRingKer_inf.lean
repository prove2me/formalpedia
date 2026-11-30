-- Prove2me | solution 1 for GlobalTheory.RingCls.IsRingKer.inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:25:01.691392+00:00
-- url     : https://prove2.me/submissions/8d2e908f-32d0-48dd-8c79-bb6ef6601f70

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.HeckeGal Filter Topology
open GlobalTheory GlobalTheory.RingCls
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable (c : Ω ≃+* Ω) (l : ℕ) (Q : Finset (HeightOneSpectrum (𝓞 E)))
variable {c l Q}
namespace GlobalTheory.RingCls
namespace IsRingKer
theorem _root_.solution {K K' : Subgroup (G E Ω)} (h : IsRingKer c l Q K) (h' : IsRingKer c l Q K') :
    IsRingKer c l Q (K ⊓ K') := by
  obtain ⟨B, _, _, φ, hB, ho, ha, hu, rfl⟩ := h
  obtain ⟨B', _, _, φ', hB', ho', ha', hu', rfl⟩ := h'
  refine ⟨B × B', inferInstance, inferInstance, φ.prod φ', fun x => ?_, ?_,
    fun g g' e => Prod.ext (ha g g' e) (ha' g g' e),
    fun v hv A hA σ hσ => Prod.ext (hu v hv A hA σ hσ) (hu' v hv A hA σ hσ), MonoidHom.ker_prod _ _⟩
  · obtain ⟨n, hn⟩ := hB x.1
    obtain ⟨m, hm⟩ := hB' x.2
    refine ⟨n + m, Prod.ext ?_ ?_⟩
    · show x.1 ^ l ^ (n + m) = 1
      rw [pow_add, pow_mul, hn, one_pow]
    · show x.2 ^ l ^ (n + m) = 1
      rw [add_comm, pow_add, pow_mul, hm, one_pow]
  · rw [MonoidHom.ker_prod]
    exact ho.inter ho'
end IsRingKer
end GlobalTheory.RingCls
