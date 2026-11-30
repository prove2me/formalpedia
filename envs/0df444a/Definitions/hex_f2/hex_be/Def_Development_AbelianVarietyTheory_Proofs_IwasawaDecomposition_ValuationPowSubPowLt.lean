-- Prove2me | Definitions.hex_f2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationPowSubPowLt
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationPowSubPowLt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T10:07:35.395266+00:00
-- url     : https://prove2.me/theorems/f2be5acb-826f-4e83-b2fd-c1c2e5cddb93
-- title:
--   Valuation Pow Sub Pow Lt
-- statement:
--   Definitions and structural lemmas for Valuation Pow Sub Pow Lt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuationPowSubPowLt.lean

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Theorems.hex_0a.hex_8b.Thm_GlobalTheory_HeckeGal_continuous_liftAb
import Theorems.hex_c6.hex_ac.Thm_P2M_GlobalTheory_HeckeGal_continuous_of_isOpen_ker__a1c5cff15c2b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
open GlobalTheory.AntiRamConj GlobalTheory.Mem.Chr GlobalTheory.AntiLAdic
open scoped Pointwise
namespace GlobalTheory.GalToHecke
section Tame
variable {L : Type} [Field L] [NumberField L]
end Tame
section Basic
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {art : Ideles E →* Gab E Ω}
def IsHeckeOf (art : Ideles E →* Gab E Ω) (r : G E Ω →* ℂˣ) (χ : HChar E) : Prop :=
  ∀ (x : Ideles E) (σ : G E Ω), art x = toAb E Ω σ → χ.1 x = r σ
def heckeOf (ha : IsGlobalArtin art) (r : G E Ω →* ℂˣ) (hr : IsOpen (r.ker : Set (G E Ω))) : HChar E :=
  ⟨(liftAb r (continuous_of_isOpen_ker' r hr)).comp art,
    (continuous_liftAb r (continuous_of_isOpen_ker' r hr)).comp ha.quot.continuous, fun k => by
      have hk : diagUnits E k ∈ art.ker := by
        rw [ha.ker]
        exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨k, rfl⟩)
      rw [MonoidHom.comp_apply, MonoidHom.mem_ker.mp hk, map_one]⟩
variable {r : G E Ω →* ℂˣ} {χ : HChar E} {v : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω}
end Basic
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Adelic
section Galois
variable {F E Ω : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [Field Ω] [Algebra E Ω]
end Galois
end GlobalTheory.GalToHecke
end


