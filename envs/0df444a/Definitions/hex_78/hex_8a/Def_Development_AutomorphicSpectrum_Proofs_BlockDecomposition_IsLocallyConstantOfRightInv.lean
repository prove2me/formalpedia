-- Prove2me | Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfRightInv
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfRightInv
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T18:04:13.759366+00:00
-- url     : https://prove2.me/theorems/788a5519-4d0d-5cc4-b840-8f1651d0a688
-- title:
--   Is Locally Constant Of Right Inv
-- statement:
--   Definitions and structural lemmas for Is Locally Constant Of Right Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.BCT PositivityTheory.Rg.BcB.G8
open scoped ENNReal Classical
noncomputable section
namespace GlobalTheory.CompanionTheory.QSplitPf
section Top
variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
variable [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
end Top
section Norm
variable {B : Type} [Group B]
def cc (Γ' K : Subgroup B) (x : B) : ℕ := Nat.card (Γ' ⊓ K.map (MulAut.conj x).toMonoidHom : Subgroup B)
def oo (Γ' K : Subgroup B) (y : B) : B :=
  Quotient.out (DoubleCoset.mk Γ' K y : DoubleCoset.Quotient (Γ' : Set B) (K : Set B))
def rr (Γ' K : Subgroup B) (y : B) : ℝ≥0∞ :=
  if (oo Γ' K y)⁻¹ * y ∈ K then ((cc Γ' K (oo Γ' K y) : ℕ) : ℝ≥0∞)⁻¹ else 0
end Norm
section Main
variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]
end Main
end GlobalTheory.CompanionTheory.QSplitPf


