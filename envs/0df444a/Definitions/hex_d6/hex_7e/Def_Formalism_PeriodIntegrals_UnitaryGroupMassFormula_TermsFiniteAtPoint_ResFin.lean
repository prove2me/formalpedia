-- Prove2me | Definitions.hex_d6.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ResFin
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ResFin
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:52:58.500339+00:00
-- url     : https://prove2.me/theorems/d67edf7a-2faf-53f9-b207-bf2fedeed271
-- title:
--   Res Fin
-- statement:
--   Definitions and structural lemmas for Res Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/ResFin.lean

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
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
open scoped Classical
namespace PI.TermsAtPtFiniteW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def ndS (D : D7) : ℕ :=
  (Ideal.absNorm (Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) (differentIdeal ℤ (𝓞 D.host.F)))) ^ D.R.rS
def FInt : Prop :=
  ∀ (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (f : Fin D.R.rS → (VS D).V) (L : Submodule (𝓞 D.host.E) (VS D).V),
    (∀ a b, (VS D).hT (f a) (f b) = 0) → (∀ a b, (VS D).hT (F0.e a) (f b) = if a = b then 1 else 0) →
    (∀ x ∈ L, ∀ a, (VS D).hT (F0.e a) x = 0 ∧ (VS D).hT (f a) x = 0) →
    Λ = latSpan (aaS D) F0.e ⊔ L ⊔ latSpan (fun a => (aaS D a)⁻¹) f →
    0 < ndS D ∧ ∀ x ∈ Λ, ∀ c, ∃ o : 𝓞 D.host.E, (o : D.host.E) = (ndS D : D.host.E) * (VS D).hT (f c) x
def ResFin : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (V : Type) [AddCommGroup V] [Module E V] [Module (𝓞 E) V]
    [IsScalarTower (𝓞 E) E V] (Λ : Submodule (𝓞 E) V), Λ.FG → ∀ c : ℕ, 0 < c →
      ∃ (R : Type) (_ : Finite R) (ρ : V → R), ∀ x ∈ Λ, ∀ y ∈ Λ, ρ x = ρ y →
        ∃ l ∈ Λ, y - x = (c : E) • l
end PI.TermsAtPtFiniteW


