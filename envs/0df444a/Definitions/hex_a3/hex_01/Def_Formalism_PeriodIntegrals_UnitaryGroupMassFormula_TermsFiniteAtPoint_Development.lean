-- Prove2me | Definitions.hex_a3.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_Development
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_Development
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:32:42.20168+00:00
-- url     : https://prove2.me/theorems/a301c1b4-c69a-5f4f-88eb-ab7fed6df0ce
-- title:
--   Development
-- statement:
--   Definitions and structural lemmas for Development, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/Development.lean

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def AtSet (D : D7) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (w : Point D.host.E (D.R.rS + 1)) :
    Set (Carrier (PD D Λ (lf D F0) u')) :=
  {x | Gval (lf D F0) x.1 ≠ 0 ∧ IsInCell (ZhatOM (ZhatL (lf D F0) x.1)) w}
def ZhatReduce : Prop :=
  ∀ (D : D7) (u u' : D.what₂.Word), (VS D).SigOK →
    ∀ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
      IsRowLat D F0 Λ → ∀ w : Point D.host.E (D.R.rS + 1),
        ∃ Zs : Set (Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E), Zs.Finite ∧
          ∀ x ∈ AtSet D u u' F0 Λ w, ∃ y : Carrier (PD D Λ (lf D F0) u'),
            mk Λ (lf D F0) (PD D Λ (lf D F0) u') x = mk Λ (lf D F0) (PD D Λ (lf D F0) u') y ∧
              Gval (lf D F0) y.1 ≠ 0 ∧ ZhatL (lf D F0) y.1 ∈ Zs
def FixedZhatFinite : Prop :=
  ∀ (D : D7) (u u' : D.what₂.Word), (VS D).SigOK →
    ∀ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
      IsRowLat D F0 Λ → ∀ Z : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E,
        (mk Λ (lf D F0) (PD D Λ (lf D F0) u') ''
          {y | Gval (lf D F0) y.1 ≠ 0 ∧ ZhatL (lf D F0) y.1 = Z}).Finite
end PI.TermsAtPtFiniteW


