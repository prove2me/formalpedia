-- Prove2me | solution 1 for Formalism.L2.SG.SplitPrimeNormLemmas.SplitG.splitAtG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:26:10.278275+00:00
-- url     : https://prove2.me/submissions/3653c0ec-dcaa-461b-b4a4-7797b22a0178

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_49.hex_e8.Def_ReciprocityTheory_ReductiveGroups_PlaceCounting_RaySplA
import Definitions.hex_36.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresSplit
import Theorems.hex_5c.hex_ba.Thm_Formalism_L2_SG_SplitPrimeNormLemmas_SplitG_card_over_of_split
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e6.hex_09.Thm_ReciprocityTheory_ChartRestriction_N2_ncard_places_eq_finrank_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.SplitPrimeNormLemmas.SplitG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.SplitPrimeNormLemmas.SplitG
theorem _root_.solution (D : D7) : ∀ (A : UnitaryGroupInstance D) (v : HeightOneSpectrum (𝓞 A.I.F)),
    ((gD D : ℕ) : 𝓞 A.I.F) ∈ v.asIdeal →
    Nat.card {w : HeightOneSpectrum (𝓞 A.I.E) //
      w.asIdeal.comap (algebraMap (𝓞 A.I.F) (𝓞 A.I.E)) = v.asIdeal} = 2 := by
  intro A v hv
  have hv' : ((D.host.g 0 : ℕ) : 𝓞 A.I.F) * ((D.host.g 1 : ℕ) : 𝓞 A.I.F) ∈ v.asIdeal := by
    rw [← Nat.cast_mul]; exact hv
  let _ : Algebra A.I.E D.host.E := A.ιE.toRingHom.toAlgebra
  have key : ∀ i : Fin 2, ((D.host.g i : ℕ) : 𝓞 A.I.F) ∈ v.asIdeal →
      Nat.card {w : HeightOneSpectrum (𝓞 A.I.E) //
        w.asIdeal.comap (algebraMap (𝓞 A.I.F) (𝓞 A.I.E)) = v.asIdeal} = 2 := by
    intro i hi
    rw [card_over_of_split A.I.F A.I.E D.host.E (D.host.g i) (D.host.g_prime i)
      ((ReciprocityTheory.ChartRestriction.N2.ncard_places_eq_finrank_iff D.host.E _ (D.host.g_prime i)).mp (D.nd.g_split i)) v hi]
    exact A.I.cm.deg2
  rcases v.isPrime.mem_or_mem hv' with h0 | h1
  · exact key 0 h0
  · exact key 1 h1
end Formalism.L2.SG.SplitPrimeNormLemmas.SplitG
