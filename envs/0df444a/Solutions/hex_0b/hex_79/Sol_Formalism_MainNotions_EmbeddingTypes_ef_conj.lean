-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.ef_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:55:07.156965+00:00
-- url     : https://prove2.me/submissions/d06451da-b686-4200-bf53-cccf982f7ca4

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain Pointwise
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution {E : Type} [Field E] [NumberField E] (cj : E ≃ₐ[ℚ] E)
    (u w : HeightOneSpectrum (𝓞 E))
    (h : ∀ x y : 𝓞 E, (y : E) = cj (x : E) → (x ∈ u.asIdeal ↔ y ∈ w.asIdeal)) :
    w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ =
      u.asIdeal.ramificationIdx ℤ * u.asIdeal.inertiaDeg ℤ := by
  have hw : w.asIdeal = cj • u.asIdeal := by
    ext y
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have hy : (y : E) = cj ((cj⁻¹ • y : 𝓞 E) : E) := by
      have : ((cj⁻¹ • y : 𝓞 E) : E) = cj⁻¹ (y : E) := rfl
      rw [this]
      exact (AlgEquiv.apply_symm_apply cj (y : E)).symm
    exact (h _ y hy).symm
  rw [hw, Ideal.ramificationIdx_smul, Ideal.inertiaDeg_smul]
end Formalism.MainNotions.EmbeddingTypes
