-- Prove2me | Definitions.hex_f1.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_SymLow
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_SymLow
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T12:34:40.957426+00:00
-- url     : https://prove2.me/theorems/f1817451-c846-525b-8d57-5ba4333e349a
-- title:
--   Sym Low
-- statement:
--   Definitions and structural lemmas for Sym Low, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/SymLow.lean

import Definitions.hex_4a.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_NewtonThorneSym
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_TateTop_Gen_twist
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Published
namespace UpperTheory.V.Lit
def SymSqQ : Prop :=
  ∀ π : TR.CuspSub ℚ 2, π.IsRegAlg → (∀ χ : HChar ℚ, χ ≠ 1 → ¬ π.Iso (π.twist χ)) →
    ∃ P : TR.CuspSub ℚ 3, P.IsRegAlg ∧ ∀ᶠ w : HeightOneSpectrum (𝓞 ℚ) in Filter.cofinite, ∃ α β : ℂˣ, π.HasSat w {α, β} ∧
      P.HasSat w {α ^ 2, α * β, β ^ 2}
def SymCubeQ : Prop :=
  ∀ π : TR.CuspSub ℚ 2, π.IsRegAlg → (∀ χ : HChar ℚ, χ ≠ 1 → ¬ π.Iso (π.twist χ)) →
    (∀ μ : HChar ℚ, μ ≠ 1 → μ ^ 3 = 1 → ¬ SelfTw (adSys π.HasSat) μ) →
    ∃ P : TR.CuspSub ℚ 4, P.IsRegAlg ∧ ∀ᶠ w : HeightOneSpectrum (𝓞 ℚ) in Filter.cofinite, ∃ α β : ℂˣ, π.HasSat w {α, β} ∧
      P.HasSat w {α ^ 3, α ^ 2 * β, α * β ^ 2, β ^ 3}
end UpperTheory.V.Lit


