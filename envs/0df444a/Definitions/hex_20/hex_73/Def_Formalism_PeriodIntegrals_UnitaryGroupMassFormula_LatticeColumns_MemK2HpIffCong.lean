-- Prove2me | Definitions.hex_20.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffCong
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffCong
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:09:12.660121+00:00
-- url     : https://prove2.me/theorems/207348e2-7fea-559c-a875-51e34f369741
-- title:
--   Mem K2 Hp Iff Cong
-- statement:
--   Definitions and structural lemmas for Mem K2 Hp Iff Cong, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/MemK2HpIffCong.lean

import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_PrincipalCongruenceLeLevel
import Definitions.hex_f4.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Transfer
import Definitions.hex_9e.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImASubKpp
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
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {D : D7}
abbrev xuP (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X) :
    HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J :=
  PI.MassDataKppVolLemmas.piV X.B.I p.1 (finHA X hb (X.xu u))
end PIW.MassDataColumns


