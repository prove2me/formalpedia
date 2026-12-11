-- Prove2me | Definitions.hex_90.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePartialFourierBijective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePartialFourierBijective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T05:12:34.069557+00:00
-- url     : https://prove2.me/theorems/908d9215-e63c-5477-a973-8f0c64347a28
-- title:
--   Exists Finite Partial Fourier Bijective
-- statement:
--   Definitions and structural lemmas for Exists Finite Partial Fourier Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinitePartialFourierBijective.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_ec.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestriction
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_49.hex_31.Thm_GlobalTheory_SmallExtLift_Rel_slice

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar GlobalTheory.DblEval
open GlobalTheory.Doubling (absE)
open scoped Classical
attribute [local instance] GlobalTheory.AdelicUnitaryTop.locallyCompact_finiteAdele
  GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField
  GlobalTheory.DiagForm.measAf GlobalTheory.DiagForm.borelAf
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix
noncomputable section
namespace GlobalTheory.PartialFourierFin
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
def chiF (t : FiniteAdeleRing (𝓞 F) F) : ℂ := (finiteAdelicChar F t : ℂ)
def slice (g : (κ ⊕ κ → FiniteAdeleRing (𝓞 F) F) → ℂ) (v : κ → FiniteAdeleRing (𝓞 F) F) :
    (κ → FiniteAdeleRing (𝓞 F) F) → ℂ :=
  fun ξ => g (Sum.elim v ξ)
def pf (g : (κ ⊕ κ → FiniteAdeleRing (𝓞 F) F) → ℂ) (w : κ ⊕ κ → FiniteAdeleRing (𝓞 F) F) : ℂ :=
  finiteFourierPi F (slice g (w ∘ Sum.inl)) (w ∘ Sum.inr)
def gmap (c : κ ⊕ κ → FiniteAdeleRing (𝓞 F) F → ℂ) : κ ⊕ κ → FiniteAdeleRing (𝓞 F) F → ℂ :=
  Sum.elim (c ∘ Sum.inl) (fun j => finiteFourier F (c (Sum.inr j)))
def phi (u : κ ⊕ κ → FiniteAdeleRing (𝓞 F) F) : κ ⊕ κ → FiniteAdeleRing (𝓞 F) F :=
  Sum.elim (u ∘ Sum.inl - u ∘ Sum.inr) (u ∘ Sum.inr)
def phiInv (w : κ ⊕ κ → FiniteAdeleRing (𝓞 F) F) : κ ⊕ κ → FiniteAdeleRing (𝓞 F) F :=
  Sum.elim (w ∘ Sum.inl + w ∘ Sum.inr) (w ∘ Sum.inr)
def B0 (g : (κ ⊕ κ → FiniteAdeleRing (𝓞 F) F) → ℂ) : (κ ⊕ κ → FiniteAdeleRing (𝓞 F) F) → ℂ :=
  pf g ∘ phi
end GlobalTheory.PartialFourierFin


