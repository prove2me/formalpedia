-- Prove2me | Definitions.hex_2e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorBaseChangeForms
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorBaseChangeForms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T20:57:24.663402+00:00
-- url     : https://prove2.me/theorems/2ef1eb85-2f41-508c-9267-a50b0a61e373
-- title:
--   Good Projector Base Change Forms
-- statement:
--   Definitions and structural lemmas for Good Projector Base Change Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodProjectorBaseChangeForms.lean

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.IndefR.NX
open scoped TensorProduct
namespace GlobalTheory.GoodSS
variable {D : D7} (S : RatDat D.ntw)
def opK (j : ℕ) (f : Module.End D.what₂.LL (S.WL j)) (hf : ∀ x ∈ (S.A j).WK, f x ∈ (S.A j).WK) :
    Module.End S.Ks (FmK S j) :=
  (f.restrictScalars S.Ks).restrict (p := (S.A j).WK) (q := (S.A j).WK) hf
def goodProjectorBaseChangeForms (j : ℕ) (hst : RhoStab S j) (hχ : ChiInLL0 S j) (eC : G0g D.nd → ↥D.LL0) :
    Module.End ↥D.LL0 (↥D.LL0 ⊗[S.Ks] FmK S j) :=
  ∑ᶠ g : G0g D.nd, (eC g * (chiL S j hχ (S.eG.symm g))⁻¹) •
    LinearMap.baseChange ↥D.LL0 (rhoKG S j hst (S.eG.symm g))
end GlobalTheory.GoodSS


