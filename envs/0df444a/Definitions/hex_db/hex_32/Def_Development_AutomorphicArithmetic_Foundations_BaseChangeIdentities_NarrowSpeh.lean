-- Prove2me | Definitions.hex_db.hex_32.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowSpeh
-- name    : Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_NarrowSpeh
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T11:13:07.695675+00:00
-- url     : https://prove2.me/theorems/db326dfc-70ef-51ea-9193-a61061b73c78
-- title:
--   Narrow Speh
-- statement:
--   Definitions and structural lemmas for Narrow Speh, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/NarrowSpeh.lean

import Definitions.hex_97.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_Narrow
import Definitions.hex_54.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_BcSpeh
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DefiniteBC GlobalTheory.BcSpeh GlobalTheory.BcSpehProof
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcN
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.BaseChangeIdentities
end UpperTheory.BaseChangeIdentities
section Cm
open GlobalTheory.DiscreteSpectrumCM
namespace UpperTheory.BaseChangeIdentities
def DiscCsd (E : Type) [Field E] [NumberField E] [IsCMField E] : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ V : Submodule ℂ (Sm E N), IsDiscrete V → CsdAsc V →
    ∃ (a d : ℕ) (h : ∑ _ : Fin d, a = N) (P : CuspSub E a), P.IsCsd ∧
      (∀ w σ', IsLocCompGL V w σ' → GlobalTheory.SmGL.IsUnitarisable σ'.ρ ∧
        ∃ σ, P.IsLocComp w σ ∧ GlobalTheory.SmGL.IsUnitarisable σ.ρ ∧ IsSpehQuot h σ σ') ∧
      ∀ τ m', HasInfCharGL V τ m' → ∃ m, P.HasInfChar τ m ∧ m' = GlobalTheory.DefiniteBC.spehInf d m
end UpperTheory.BaseChangeIdentities
end Cm
end


