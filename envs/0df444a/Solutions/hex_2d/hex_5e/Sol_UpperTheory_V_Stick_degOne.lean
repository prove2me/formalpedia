-- Prove2me | solution 1 for UpperTheory.V.Stick.degOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:22.655325+00:00
-- url     : https://prove2.me/submissions/03603feb-b19a-4893-a8fc-5504baf8060d

import Definitions.hex_d6.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ArtFrob
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_88.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_DegOne
import Theorems.hex_50.hex_ca.Thm_GlobalTheory_absNorm_prime_iff_inertiaDeg_eq_one_and_finite_ramified
import Theorems.hex_6d.hex_31.Thm_P2M_GlobalTheory_Published_chebotarevDegreeOne__50981e18e528
import Theorems.hex_47.hex_2c.Thm_UpperTheory_V_Kum_artFrob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick
open scoped nonZeroDivisors
namespace UpperTheory.V.Stick
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))), S.Finite → ∀ c : ClassGroup (𝓞 K),
    ∃ v : HeightOneSpectrum (𝓞 K), v ∉ S ∧ (Ideal.absNorm v.asIdeal).Prime ∧ primeCl v = c := by
  intro K _ _ S hS c
  let Ω := AlgebraicClosure K
  obtain ⟨v, hvS, hdeg, B, hB, -, σ, hσ, hres⟩ :=
    GlobalTheory.Published.chebotarevDegreeOne' K Ω (GroundTheory.Global.hilbertClassField K Ω)
      (GroundTheory.Global.hilbertClassFieldArtinEquiv K Ω c) S hS
  refine ⟨v, hvS, ((GlobalTheory.absNorm_prime_iff_inertiaDeg_eq_one_and_finite_ramified K).1 v).mpr hdeg, ?_⟩
  rw [← artFrob K Ω B v σ hB hσ]
  show (GroundTheory.Global.hilbertClassFieldArtinEquiv K Ω).symm
      (AlgEquiv.restrictNormalHom (GroundTheory.Global.hilbertClassField K Ω) σ) = c
  rw [hres]
  exact MulEquiv.symm_apply_apply _ _
end UpperTheory.V.Stick
