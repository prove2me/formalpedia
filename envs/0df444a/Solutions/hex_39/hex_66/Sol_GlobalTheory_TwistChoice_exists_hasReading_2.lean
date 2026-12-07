-- Prove2me | solution 2 for GlobalTheory.TwistChoice.exists_hasReading
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:35:08.528272+00:00
-- url     : https://prove2.me/submissions/4d461b09-f1a7-491d-8c36-b5f22231a125

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_86.hex_6a.Thm_GlobalTheory_TwistChoice_psiAt_pow
import Theorems.hex_34.hex_1e.Thm_GlobalTheory_TwistChoice_exists_pull
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4c.hex_b9.Thm_GlobalTheory_TwistChoice_ReadsAt_nonempty_reading


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
namespace GlobalTheory.TwistChoice
theorem _root_.solution {p : TwPack D} {b : Bool} {w : D.what₂.places.Pl} (h : ReadsAt p.1 b w) (hv : ValuesIn p) :
    ∃ ψ₀, HasReading p b w ψ₀ := by
  obtain ⟨ρ⟩ := h.nonempty_reading p.2.2.1
  obtain ⟨n, hn, ⟨z, hz⟩, hψ⟩ := hv
  obtain ⟨ψ₀, h₀⟩ := exists_pull ρ.emb (algebraMap (D.ntw.Ok p.1 p.2.2.1) ρ.Oe) (algebraMap ρ.Oe (FractionRing ρ.Oe))
    (BlochKatoReduction.Gen.psiAt b p.2.2.2) (D.ntw.art p.1 p.2.1) hn hz (psiAt_pow b _ hψ)
  exact ⟨ψ₀, ρ, h₀⟩
end GlobalTheory.TwistChoice
