-- Prove2me | solution 1 for GlobalTheory.CosetTheta.psi_fin_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T10:52:52.020996+00:00
-- url     : https://prove2.me/submissions/b2ad60f8-0869-4c97-abe9-19e496f13976

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorCosetScaledIntegralEqRestrictedProduct
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTracePairingBilinearNondegenerate
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_a8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantDistributionCharactersStatement
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiFinRat
import Definitions.hex_ac.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxLatticeDiscreteStatement
import Definitions.hex_f8.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxLatticeIsZlatticeStatement
import Definitions.hex_43.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralTraceDualRationalStatement
import Definitions.hex_92.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMemScaledIffStatement
import Definitions.hex_86.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalApproxScaledStatement
import Definitions.hex_b0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxLatticeDualCharacterStatement
import Definitions.hex_55.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterDecomposeStatement
import Definitions.hex_43.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumCosetLatticeStatement
import Definitions.hex_f5.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqMulThetaSumCoset
import Theorems.hex_3e.hex_0f.Thm_GlobalTheory_T_box_lattice_dual_character


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
open GlobalTheory GlobalTheory.CosetTheta
open GlobalTheory.BoxLattice GlobalTheory.EvAdm
namespace GlobalTheory.CosetTheta
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (ψ : AddChar (AF F) ℂ), IsStd ψ →
    ∀ a : F, a ≠ 0 → ∀ z : κ → F, (∀ l ∈ boxLat F κ a, ∃ k : ℤ, GlobalTheory.VacLn.trPair F κ l (ratInf F κ z) = k) →
      ∀ u ∈ scaledInt F κ a, ψ (pairA F 0 (u ⬝ᵥ ratFin F κ z)) = 1 := GlobalTheory.T.box_lattice_dual_character
end GlobalTheory.CosetTheta
