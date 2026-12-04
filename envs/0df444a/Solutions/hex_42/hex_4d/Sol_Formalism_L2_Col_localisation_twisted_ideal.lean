-- Prove2me | solution 1 for Formalism.L2.Col.localisation_twisted_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:17.902161+00:00
-- url     : https://prove2.me/submissions/14cdaaf3-90bd-4c34-823a-8c9e7274d5dc

import Mathlib
import Definitions.hex_19.hex_78.Def_Formalism_LocalToGlobal_Columns_StandardDeltaIntegralCoeffs
import Definitions.hex_94.hex_8d.Def_Formalism_LocalToGlobal_Columns_BrpColLatOneSpan
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_43.hex_4e.Def_Formalism_LocalToGlobal_Columns_TwistedLocalisationComparable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_d9.Thm_Formalism_L2_Col_mem_locRing
import Theorems.hex_ff.hex_95.Thm_Formalism_L2_DIV_basisAtEx
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_DIV_lc_le_locP
import Theorems.hex_18.hex_15.Thm_Formalism_L2_DIV_localized_iInf
import Theorems.hex_6a.hex_57.Thm_Formalism_L2_DIV_smul_mem_localized_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {ι : Type} [Fintype ι]
namespace Formalism.L2.Col
theorem _root_.solution (lam : ι → DomWeight n) (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ))
    (w : HeightOneSpectrum (𝓞 K)) : localization₂ w.asIdeal (twId lam M) = twLoc lam M w := by
  obtain ⟨dd, hdd, hb⟩ := det_twist_uniform_bound lam M hM
  choose Bw hBw using fun (w : HeightOneSpectrum (𝓞 K)) (τ : ι) => basisAtEx K n (M τ) (hM τ) w
  rw [twId_eq]
  refine localized_iInf (twLoc lam M) (1 : Submodule (𝓞 K) K) dd hdd ?_ ?_ ?_ w
  · intro w
    refine le_antisymm ?_ (lc_le_locP w _)
    rintro x ⟨s, hs, hx⟩
    rw [mem_twLoc_iff lam M w (Bw w) (hBw w)] at hx ⊢
    rw [mem_locRing] at hx ⊢
    rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def] at hx
    exact (smul_mem_localized_iff w _ hs _).1 hx
  · intro w x hx
    rw [mem_twLoc_iff lam M w (Bw w) (hBw w)] at hx
    rw [← mem_locRing]
    have e : dd • x = (algebraMap (𝓞 K) K dd * detTwK lam (Bw w)) * (detTwK lam (Bw w)⁻¹ * x) := by
      have := det_twist_inv_mul lam (Bw w)
      rw [Algebra.smul_def]
      calc algebraMap (𝓞 K) K dd * x = algebraMap (𝓞 K) K dd * (detTwK lam (Bw w)⁻¹ * detTwK lam (Bw w)) * x := by rw [this, mul_one]
        _ = _ := by ring
    rw [e]
    exact mul_mem (hb w (Bw w) (hBw w)).1 hx
  · intro w x hx
    rw [mem_twLoc_iff lam M w (Bw w) (hBw w)]
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
    have e : detTwK lam (Bw w)⁻¹ * dd • algebraMap (𝓞 K) K r = (algebraMap (𝓞 K) K dd * detTwK lam (Bw w)⁻¹) * algebraMap (𝓞 K) K r := by
      rw [Algebra.smul_def]; ring
    rw [e]
    exact mul_mem (hb w (Bw w) (hBw w)).2 (integer_mem_local_ring w r)
end Formalism.L2.Col
