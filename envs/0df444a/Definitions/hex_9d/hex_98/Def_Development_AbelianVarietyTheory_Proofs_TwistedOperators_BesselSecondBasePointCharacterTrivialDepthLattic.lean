-- Prove2me | Definitions.hex_9d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselSecondBasePointCharacterTrivialDepthLattic
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselSecondBasePointCharacterTrivialDepthLattic
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T05:45:15.240109+00:00
-- url     : https://prove2.me/theorems/9d98962a-b9cf-5079-a067-6a70cbfae874
-- title:
--   Bessel Second Base Point Character Trivial Depth Lattic
-- statement:
--   Definitions and structural lemmas for Bessel Second Base Point Character Trivial Depth Lattic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselSecondBasePointCharacterTrivialDepthLattic.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_ae.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_SignAntidiagonal_smul_mem__5661bbd89423
import Theorems.hex_6e.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_bnd
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
namespace GlobalTheory.SecondBaseChar
open GlobalTheory.StdFrames (cpt)
variable {D : D7}
def bnd (I : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) : AddSubgroup (AE D) where
  carrier := {t | infPart D t = 0 ∧ ∀ (Q : HeightOneSpectrum (𝓞 D.host.E)) (d : D.host.E),
    (∀ s ∈ I, Q.valuation D.host.E (d * s) ≤ 1) → Valued.v (cpt (D := D) Q (toEAf D (incA D d * t))) ≤ 1}
  zero_mem' := ⟨RingHom.map_zero _, fun Q d _ => by
    rw [mul_zero, RingHom.map_zero, RingHom.map_zero, Valuation.map_zero]; exact zero_le⟩
  add_mem' := fun {a b} ha hb => ⟨by rw [RingHom.map_add, ha.1, hb.1, add_zero], fun Q d h => by
    rw [mul_add, RingHom.map_add, RingHom.map_add]
    exact Valuation.map_add_le _ (ha.2 Q d h) (hb.2 Q d h)⟩
  neg_mem' := fun {a} ha => ⟨by rw [RingHom.map_neg, ha.1, neg_zero], fun Q d h => by
    rw [mul_neg, RingHom.map_neg, RingHom.map_neg, Valuation.map_neg]
    exact ha.2 Q d h⟩
def coefLat {m n : ℕ} (r : Fin m → D.host.E) (z : Fin n → D.host.E) (I : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) :
    Submodule (𝓞 D.host.E) (Matrix (Fin m) (Fin n) D.host.E) where
  carrier := {x | r ⬝ᵥ x *ᵥ z ∈ I}
  zero_mem' := by
    change _ ∈ I
    rw [zero_mulVec, dotProduct_zero]; exact I.zero_mem
  add_mem' := fun {a b} ha hb => by
    change _ ∈ I
    rw [add_mulVec, dotProduct_add]; exact I.val.add_mem ha hb
  smul_mem' := fun c x hx => by
    change _ ∈ I
    rw [smul_mulVec, dotProduct_smul]; exact I.val.smul_mem c hx
section SlopeTestRemainingChoices
variable {A B : HSp D} {c : ℕ} {ε : D.host.E} (d : HermitianOrthogonalExtensionData A B c ε) (Λ : Submodule (𝓞 D.host.E) (Fin A.rank → D.host.E))
  (𝔟 : Fin c → FractionalIdeal (𝓞 D.host.E)⁰ D.host.E)
end SlopeTestRemainingChoices
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
end GlobalTheory.SecondBaseChar
end


