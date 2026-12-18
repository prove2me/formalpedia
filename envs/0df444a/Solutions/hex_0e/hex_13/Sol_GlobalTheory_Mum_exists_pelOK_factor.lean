-- Prove2me | solution 1 for GlobalTheory.Mum.exists_pelOK_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:54:08.528743+00:00
-- url     : https://prove2.me/submissions/e9179a12-912b-4d5c-9bd2-692df68101fd

import Mathlib
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHost
import Definitions.hex_94.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodLatticeBarBar
import Definitions.hex_5f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorDegenerationDataOfUnimodularPosDefStatement
import Definitions.hex_43.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicFactorOfUnimodularTensorStatement
import Definitions.hex_1c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerRingActionOnTensorDegenerationDataAStatement
import Definitions.hex_c8.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegDataUnitaryTypeStatement
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FacAlg
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_3d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryPELTypeFactorDegData
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_7b.hex_b6.Thm_GlobalTheory_Mum_exists_host
import Theorems.hex_90.hex_bd.Thm_GlobalTheory_Mum_unimodLattice
import Theorems.hex_d4.hex_ca.Thm_GlobalTheory_T_exists_algebraic_factor_of_unimodular_tensor
import Theorems.hex_c8.hex_83.Thm_GlobalTheory_T_exists_ringOfIntegers_module_on_tensor_data
import Theorems.hex_97.hex_a1.Thm_GlobalTheory_T_exists_tensorDegenerationData_of_unimodular_posDef
import Theorems.hex_6c.hex_ea.Thm_GlobalTheory_T_tensorDegData_unitary_type


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum
namespace GlobalTheory.Mum
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ D : DegData R (maximalIdeal R), Nontrivial D.toPre.X → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E) (H : Host E) (Dm : Datum H) (D' : DegData R (maximalIdeal R)) (_ : Module (𝓞 E) D'.toPre.X) (o : letI := H.starRing; D'.toPre.OAct (𝓞 E)), PelOK Dm D'.toPre o ∧ (∃ F : Factor D.toPre D'.toPre, F.Alg) := by
  intro R _ _ _ hR D hX
  obtain ⟨E, _, _, _, ⟨H⟩⟩ := GlobalTheory.Mum.exists_host
  obtain ⟨r, W, ρ, hr, hpos, hdet, hadj, hW⟩ := GlobalTheory.Mum.unimodLattice E H
  obtain ⟨D', ⟨T⟩⟩ := GlobalTheory.T.exists_tensorDegenerationData_of_unimodular_posDef R hR.1 D W hpos hdet
  obtain ⟨_, o, hact, hψ⟩ := GlobalTheory.T.exists_ringOfIntegers_module_on_tensor_data R hR.1 E H D D' W hpos hdet T ρ hadj hW
  obtain ⟨Dm, hDm⟩ := GlobalTheory.T.tensorDegData_unitary_type R hR E H D D' W hpos hdet T ρ hadj hW hX hr o hact hψ
  exact ⟨E, _, _, _, H, Dm, D', _, o, hDm, GlobalTheory.T.exists_algebraic_factor_of_unimodular_tensor R hR.1 D D' W hpos hdet T hr⟩
end GlobalTheory.Mum
