-- Prove2me | solution 1 for GlobalTheory.GO.PlWitt.exists_ov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:31:18.907595+00:00
-- url     : https://prove2.me/submissions/dfb930eb-1394-4dd6-a35e-c9e61a162270

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionRingFrobeniusAlgebraMap
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbedding
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
import Theorems.hex_e7.hex_60.Thm_GlobalTheory_GO_PlWitt_exists_intHom
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_GO_PlWitt_ov_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
set_option linter.style.haveILetI false
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.PlWitt
variable {E : Type} [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime]
variable {p} {n : ℕ}
variable {Q : HeightOneSpectrum (𝓞 E)} {i : E →+* Qn p n}
variable {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf] [IsFractionRing O Kf]
namespace GlobalTheory.GO.PlWitt
theorem _root_.solution (hO : (p : O) ∈ maximalIdeal O) (ψ : E →+* Kf) :
    ∃ Q : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ Q.asIdeal ∧ Ov O ψ Q := by
  obtain ⟨g, hg⟩ := exists_intHom (O := O) ψ
  have h : (p : 𝓞 E) ∈ (maximalIdeal O).comap g := by rwa [Ideal.mem_comap, map_natCast]
  refine ⟨⟨(maximalIdeal O).comap g, inferInstance, fun e => ?_⟩, h, (ov_iff hg).2 fun x => Iff.rfl⟩
  rw [e, Ideal.mem_bot] at h
  exact hp.out.ne_zero (Nat.cast_eq_zero.1 h)
end GlobalTheory.GO.PlWitt
