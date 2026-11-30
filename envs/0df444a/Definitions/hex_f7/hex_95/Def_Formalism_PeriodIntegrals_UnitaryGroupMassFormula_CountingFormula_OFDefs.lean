-- Prove2me | Definitions.hex_f7.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFDefs
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFDefs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:49:42.053395+00:00
-- url     : https://prove2.me/theorems/f795e457-01c7-5770-a335-1ca6afaf376e
-- title:
--   OFDefs
-- statement:
--   Definitions and structural lemmas for OFDefs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OFDefs.lean

import Mathlib
import Definitions.hex_36.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def UnipotentIntegralIsGroup : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    LinearEquiv.refl D.host.E (VS D).V ∈ N0 F0 Λ ∧
    (∀ n ∈ N0 F0 Λ, n.symm ∈ N0 F0 Λ) ∧
    (∀ n ∈ N0 F0 Λ, ∀ m ∈ N0 F0 Λ, n.trans m ∈ N0 F0 Λ)
def OrbitReps : Prop :=
  ∀ (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ (_L : LocSp D M) (u u' : D.what₂.Word),
    (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Lat.gS D) ^ 2] →
    ∀ (F0 : FlagG (VS D) D.R.rS (Tn u)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)),
      RowsOf u F0 what₂ → ∀ Z : MatZ D, ∀ Λ ∈ what₂,
        ∃ K : Set ((Fin D.R.rS → (VS D).V) × (VS D).V), K.Finite ∧
          ∀ F' ∈ EZ (Tn u') F0 Λ Z, ∃ n ∈ N0 F0 Λ, ((fun a => n (F'.fl.e a)), n F'.fl.z) ∈ K
end PI.UnitaryGroupMassFormula.CntFormula


