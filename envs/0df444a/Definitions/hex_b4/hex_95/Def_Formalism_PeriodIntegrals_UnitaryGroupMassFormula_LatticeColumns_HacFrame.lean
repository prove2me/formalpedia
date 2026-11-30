-- Prove2me | Definitions.hex_b4.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HacFrame
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HacFrame
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T17:19:38.255963+00:00
-- url     : https://prove2.me/theorems/b495e706-f76d-5721-9d6d-03f39e8dcea4
-- title:
--   Hac Frame
-- statement:
--   Definitions and structural lemmas for Hac Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/HacFrame.lean

import Definitions.hex_b6.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptRed
import Definitions.hex_9d.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsCongruentMod
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}
section G
variable (X : HidaSetting D) (u : D.what₂.Word) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
def lF : Idx D.R.rS D.R.k → FpX X p
  | Sum.inr (Sum.inl (Sum.inr _)) =>
      (θ (inclR (FpX X p) (algebraMap X.B.I.F X.B.I.E (-(((D.mem u).A.T : ℕ) : X.B.I.F))))).1
  | _ => 1
end G
end PIW.MassDataColumns


