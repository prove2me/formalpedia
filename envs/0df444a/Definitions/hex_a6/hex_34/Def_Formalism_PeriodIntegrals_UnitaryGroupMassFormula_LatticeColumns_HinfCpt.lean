-- Prove2me | Definitions.hex_a6.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HinfCpt
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HinfCpt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:03:46.10715+00:00
-- url     : https://prove2.me/theorems/a6342f7a-759e-5ab9-8e02-b206e2272cea
-- title:
--   Hinf Cpt
-- statement:
--   Definitions and structural lemmas for Hinf Cpt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/HinfCpt.lean

import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.PoincareInHH
def InfHAHomeo : Prop :=
  ∀ (I : Formalism.MainNotions.S.AutInst) (hb : AdBridgeIso I), ∃ e : I.Ginf ≃ₜ* HA (Ainf I.F) I.cm.sig I.J,
    ∀ s, e s = (splitA I.cm.sig I.J (toHA I hb (s, 1))).1
def HStepInf : Prop :=
  ∀ (I : Formalism.MainNotions.S.AutInst) (hb : AdBridgeIso I) (r : ℕ) (e f : Fin r → Fin I.n → I.E) (z : Fin I.n → I.E)
    (s : I.Ginf),
    (splitA I.cm.sig I.J (toHA I hb (s, 1))).1 ∈ Hsub (Ainf I.F) I.cm.sig I.J (⟨e, f, z⟩ : Frame I.E I.n r) ↔
      s ∈ Hset I (Set.range e ∪ Set.range f ∪ {z})
def HinfCompactBundle : Prop :=
  ∀ {D : D7} (X : HidaSetting D) (u : D.what₂.Word),
    IsCompact ((PoincareSetting.Hinf X u : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf)
end PIW.MassDataColumns


