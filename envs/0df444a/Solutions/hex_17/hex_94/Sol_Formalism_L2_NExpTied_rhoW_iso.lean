-- Prove2me | solution 1 for Formalism.L2.NExpTied.rhoW_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:42:39.340322+00:00
-- url     : https://prove2.me/submissions/73ef5c2d-bded-47bd-918d-71733cdedb46

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_cd.hex_39.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExpDefs
import Definitions.hex_9a.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_TWSet
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Theorems.hex_9d.hex_e8.Thm_Formalism_L2_NExpTied_infOf_hw_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2
open NX
attribute [instance] NExpTied.acgWt NExpTied.modWt NExpTied.fdWt
namespace Formalism.L2
namespace NExpTied
theorem _root_.solution {D : D7} (T T' : NExpTied D) (i : D.ntw.Tw) (j : ℕ) (b : Bool) (hj : 1 ≤ j) (hjm : j ≤ D.R.m)
    (hsh : ∀ t : D.what₂.Tau, ∃ sh, D.naut.infG D.naut.etaT (embT D t) = {sh}) (hD : HWDet D i b) :
    ∃ e : T.Wt i j b ≃ₗ[FractionRing (D.ntw.O i)] T'.Wt i j b,
      ∀ γ x, e (T.rhoW i j b γ x) = T'.rhoW i j b γ (e x) := by
  refine hD _ _ (T.rhoW i j b) (T'.rhoW i j b) (T.rhoW_irr i j b hj hjm) (T'.rhoW_irr i j b hj hjm) (T.rhoW_alg i j b hj hjm)
    (T'.rhoW_alg i j b hj hjm) fun t => ?_
  obtain ⟨sh, hs⟩ := hsh t
  obtain ⟨lam, hl⟩ := T.rhoW_hw i j b t hj hjm
  obtain ⟨lam', hl'⟩ := T'.rhoW_hw i j b t hj hjm
  exact ⟨lam, lam', hl, hl', T.infOf_hw_eq T' i j b t hj hjm sh hs hl hl'⟩
end NExpTied
end Formalism.L2
