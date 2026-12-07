-- Prove2me | solution 1 for GlobalTheory.KFormsCmp.congSub_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:56:59.676552+00:00
-- url     : https://prove2.me/submissions/1290882b-11a1-4169-83e8-f094cae4bca0

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_a8.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AmbientLatticeAvoidance
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_49.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecorationLiftStdLatticeReductionStatement
import Definitions.hex_8d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrimeStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimesStatement
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReductionStatement
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOneStatement
import Definitions.hex_7f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOneStatement
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOneStatement
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZeroStatement
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeInterior
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_80.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabCardOfStabTie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData
noncomputable section
open GlobalTheory GlobalTheory.KFormsCmp
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
namespace GlobalTheory.KFormsCmp
theorem _root_.solution {M : AddSubgroup V} {c : E} {g k : V ≃ₗ[E] V} (hg : ∀ x, g x ∈ M ↔ x ∈ M)
    (hk : k ∈ congSub M c) : g * k * g⁻¹ ∈ congSub M c := by
  have hg' : ∀ x, g⁻¹ x ∈ M ↔ x ∈ M := fun x => by
    have := hg (g⁻¹ x)
    rw [show g (g⁻¹ x) = x from g.apply_symm_apply x] at this
    exact this.symm
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · show g (k (g⁻¹ x)) ∈ M ↔ _
    rw [hg, hk.1, hg']
  · have e : c⁻¹ • ((g * k * g⁻¹) x - x) = g (c⁻¹ • (k (g⁻¹ x) - g⁻¹ x)) := by
      rw [map_smul, map_sub, show g (g⁻¹ x) = x from g.apply_symm_apply x]
      rfl
    rw [e, hg]
    exact hk.2 _ ((hg' x).2 hx)
end GlobalTheory.KFormsCmp
