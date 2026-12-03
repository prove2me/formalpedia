-- Prove2me | solution 1 for Formalism.L2.Col.IsHeckeNbr.mul_smul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:10:20.731493+00:00
-- url     : https://prove2.me/submissions/9a741e03-445d-4805-b56d-7ecadf1fbb45

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
namespace IsHeckeNbr
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {i : ℕ} {N N' : Submodule (𝓞 E) (Sp E n)}
    (h : IsHeckeNbr P.asIdeal i N N') :
    (P.asIdeal * (conjPrime₂ P).asIdeal) • N ≤ N' ∧ (P.asIdeal * (conjPrime₂ P).asIdeal) • N' ≤ N := by
  obtain ⟨h1, h2, -⟩ := h
  have hc : (conjPrime₂ P).asIdeal ≤ conjIdeal (K := E) P.asIdeal := by
    intro a ha
    refine Ideal.subset_span ⟨cO E a, ha, ?_⟩
    show algebraMap (𝓞 E) E a = algebraMap (𝓞 E) E (cO E (cO E a))
    rw [cO_cO]
  constructor
  · rw [mul_comm, Submodule.mul_smul]
    exact (Submodule.smul_mono le_rfl Submodule.smul_le_right).trans
      ((Submodule.smul_mono hc le_rfl).trans h2)
  · rw [Submodule.mul_smul]
    exact (Submodule.smul_mono le_rfl Submodule.smul_le_right).trans h1
end IsHeckeNbr
end Formalism.L2.Col
