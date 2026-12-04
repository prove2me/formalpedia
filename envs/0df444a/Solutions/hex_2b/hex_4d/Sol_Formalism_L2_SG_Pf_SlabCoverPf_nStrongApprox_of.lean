-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabCoverPf.nStrongApprox_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:18:10.982654+00:00
-- url     : https://prove2.me/submissions/9ea22341-f996-43b2-9754-8a281514284c

import Definitions.hex_b6.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPfSteps
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_1a.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPfLam
import Definitions.hex_f3.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPf
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_e3.hex_3f.Thm_Formalism_L2_SG_PoincareInHH_Cut_level_subgroup_isClopen
import Theorems.hex_f6.hex_67.Thm_Formalism_L2_SG_PoincareInHH_Cut_nfinGroup_holds
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.KExpCut
  Formalism.L2.SG.Full Formalism.L2.SG.Pf.Slab
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabCoverPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.SlabCoverPf
theorem _root_.solution (hD : NDense) : NStrongApprox := by
  intro D X Y u ρ n hKL hn
  set a : X.B.I.Gf := ((Y.cs u).h ρ : X.B.I.Gf) * X.xu u
  have hKo : IsOpen X.K2 := (level_subgroup_isClopen X Y.hK hKL).isOpen
  have hc : Continuous fun m : X.B.I.Gf => a⁻¹ * (m * n) * a :=
    (continuous_const.mul (continuous_id.mul continuous_const)).mul continuous_const
  have hninv : n⁻¹ ∈ X.NfinU u := (nfinGroup_holds (X := X) (u := u)).2 n hn
  obtain ⟨ν, hνG, hν1, hν2, hνU⟩ := hD D X u n⁻¹ hninv _ (hKo.preimage hc)
    (by show a⁻¹ * (n⁻¹ * n) * a ∈ X.K2; rw [inv_mul_cancel, mul_one, inv_mul_cancel]; exact Y.hK.1)
  exact ⟨ν, Subgroup.mem_inf.2 ⟨hνG, Subgroup.subset_closure ⟨fun v => (hν1 v).1, ⟨hν2.1, hν2.2.1⟩⟩⟩, hνU⟩
end Formalism.L2.SG.Pf.SlabCoverPf
