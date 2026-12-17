-- Prove2me | solution 1 for GlobalTheory.HeckeUnif.eq_zero_of_real_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T03:31:15.195993+00:00
-- url     : https://prove2.me/submissions/26d10d68-5388-4bc0-b8ff-4ce5de418043

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_0c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationAtCorrespondOfCartesian
import Definitions.hex_ab.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFibreExponentialKernelFullLatticeStatement
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsIffOfIsGrpPullbackComm
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_0a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleDiagonalPullbackBaseChange
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBimultiplicativeWeilPairingTorsionAxes
import Definitions.hex_69.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLinearLiftOfHom
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HeckeUnif
open GlobalTheory.TangentOrigin
theorem _root_.solution {g : ℕ} (A : AddSubgroup (Fin g → ℂ)) (hA : DiscreteTopology A) (z : Fin g → ℂ)
    (hz : ∀ r : ℝ, (r : ℂ) • z ∈ A) : z = 0 := by
  haveI := hA
  have hc : Continuous (fun t : ℝ => (⟨(t : ℂ) • z, hz t⟩ : A)) :=
    ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const).subtype_mk _
  have h1 := PreconnectedSpace.constant (inferInstance : PreconnectedSpace ℝ) hc (x := 1) (y := 0)
  have h2 := congrArg Subtype.val h1
  simpa using h2
