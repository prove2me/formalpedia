-- Prove2me | Definitions.hex_14.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicStripSetMeasurableReadOnRealPart
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicStripSetMeasurableReadOnRealPart
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T00:08:34.774419+00:00
-- url     : https://prove2.me/theorems/14eecf8b-0c42-530e-9be4-0152b0dcb077
-- title:
--   Adelic Strip Set Measurable Read On Real Part
-- statement:
--   Definitions and structural lemmas for Adelic Strip Set Measurable Read On Real Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicStripSetMeasurableReadOnRealPart.lean

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodular
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
noncomputable section
namespace GlobalTheory.StripBorel
variable {D : D7}
def aInf (D : D7) : AF D.host.F := ((1 : Ainf D.host.F), (0 : Af D.host.F))
def aFin (D : D7) : AF D.host.F := ((0 : Ainf D.host.F), (1 : Af D.host.F))
def inlA (D : D7) : Ainf D.host.F →ₗ[D.host.F] AF D.host.F := LinearMap.inl D.host.F (Ainf D.host.F) (Af D.host.F)
def inrA (D : D7) : Af D.host.F →ₗ[D.host.F] AF D.host.F := LinearMap.inr D.host.F (Ainf D.host.F) (Af D.host.F)
def eInf (D : D7) : AE D := aInf D ⊗ₜ[D.host.F] (1 : D.host.E)
def eFin (D : D7) : AE D := aFin D ⊗ₜ[D.host.F] (1 : D.host.E)
def ιInf (D : D7) : Ainf D.host.F ⊗[D.host.F] D.host.E →ₗ[D.host.F] AE D := TensorProduct.map (inlA D) LinearMap.id
def ιFin (D : D7) : Af D.host.F ⊗[D.host.F] D.host.E →ₗ[D.host.F] AE D := TensorProduct.map (inrA D) LinearMap.id
def Qset {n ρ : ℕ} (X : Mx D n ρ) (Y : Mx D ρ n) : Set (Mx D n ρ) :=
  {w | X ⬝ (Y ⬝ w) = w ∧ (∀ i j : Fin ρ, j < i → (Y ⬝ w) i j = 0) ∧ ∀ i : Fin ρ, (Y ⬝ w) i i = eInf D}
def Sset (W : HSp D) {ρ : ℕ} (C : Set (GA D W)) (X : Mx D W.rank ρ) (Y : Mx D ρ W.rank) : Set (Mx D W.rank ρ) :=
  {z | ∃ c ∈ C, eInf D • (mt W c ⬝ z) ∈ Qset X Y}
end GlobalTheory.StripBorel
end


