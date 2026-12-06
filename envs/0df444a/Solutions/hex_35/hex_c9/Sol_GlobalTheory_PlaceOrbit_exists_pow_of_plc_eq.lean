-- Prove2me | solution 1 for GlobalTheory.PlaceOrbit.exists_pow_of_plc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:04.742429+00:00
-- url     : https://prove2.me/submissions/c8242c9c-d420-41ed-86be-1e6231d1cb92

import Mathlib
import Definitions.hex_2a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamV
import Definitions.hex_26.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompletionEquiv
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_d4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocIdOfCompletions
import Theorems.hex_e9.hex_69.Thm_GlobalTheory_PlaceOrbit_p_mem_plc
import Theorems.hex_1d.hex_be.Thm_GlobalTheory_PlaceOrbit_ov_plc
import Theorems.hex_fd.hex_58.Thm_GlobalTheory_PlaceOrbit_sigmaOf_mul
import Theorems.hex_ae.hex_95.Thm_GlobalTheory_PlaceOrbit_sigmaOf_inj
import Theorems.hex_75.hex_3f.Thm_GlobalTheory_PlaceOrbit_fr_pow_apply
import Theorems.hex_80.hex_76.Thm_GlobalTheory_PlaceOrbit_good_tw
import Theorems.hex_7e.hex_61.Thm_Formalism_MainNotions_Gaps_LevGap_sigmaOf_mul
import Theorems.hex_70.hex_b3.Thm_GlobalTheory_GO_PlWitt_Good_exists_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.G GlobalTheory.GO.PlWitt
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaceOrbit
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Ranks} {H : Host R} {p n : ℕ} [hp : Fact p.Prime] {h : R.MA}
variable (hun : ∀ Q : HeightOneSpectrum (𝓞 H.E), (p : 𝓞 H.E) ∈ Q.asIdeal → Algebra.IsUnramifiedAt ℤ Q.asIdeal)
  (hfr : ∀ Q : HeightOneSpectrum (𝓞 H.E), (p : 𝓞 H.E) ∈ Q.asIdeal → ∀ σ : H.E ≃ₐ[ℚ] H.E, IsArithFrobAt ℤ σ Q.asIdeal →
    σ = H.sigmaOf (c0, h))
  (h2 : 2 ≤ orderOf h) (he : Even (orderOf h))
variable {Q₀ : HeightOneSpectrum (𝓞 H.E)} {i : H.E →+* Qn p n} (hi : Good Q₀ i) (hn : n ≠ 0)
include hun hfr hi hn
namespace GlobalTheory.PlaceOrbit
theorem _root_.solution {g g' : R.GG} (e : plc (tw H i g') = plc (tw H i g)) : ∃ s : ℕ, g' = g * (c0, h) ^ s := by
  have := hun _ (p_mem_plc (tw H i g))
  obtain ⟨s, -, hs⟩ := (good_tw hi g).exists_pow (ι := RingHom.id _) (j := RingHom.id _) hn p_mem (fun _ => rfl)
    (e ▸ ov_plc (tw H i g'))
  refine ⟨s, sigmaOf_inj (H := H) (AlgEquiv.ext fun x => i.injective ?_)⟩
  rw [sigmaOf_mul]
  exact (hs x).trans (fr_pow_apply hfr (good_tw hi g) s x)
end GlobalTheory.PlaceOrbit
