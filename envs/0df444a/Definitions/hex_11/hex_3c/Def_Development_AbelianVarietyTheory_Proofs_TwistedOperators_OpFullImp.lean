-- Prove2me | Definitions.hex_11.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OpFullImp
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_OpFullImp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T16:36:12.110965+00:00
-- url     : https://prove2.me/theorems/113ce900-fde3-59da-b9b7-fc72f5743dbd
-- title:
--   Op Full Imp
-- statement:
--   Definitions and structural lemmas for Op Full Imp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OpFullImp.lean

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_dc.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairGluing_ExistsDenLe
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
import Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentMulNatPowOfMul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.IsometryCarriesCharacter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FinAdIdent
section Groups
variable {G G' : Type} [Group G] [Group G'] {H : Subgroup G} {H' : Subgroup G'}
def Corr (φ : H ≃* H') (A : Set G) (A' : Set G') : Prop :=
  (∀ g ∈ A, g ∈ H) ∧ (∀ g ∈ A', g ∈ H') ∧ ∀ g : H, (g : G) ∈ A ↔ (φ g : G') ∈ A'
theorem Corr.symm {φ : H ≃* H'} {A : Set G} {A' : Set G'} (h : Corr φ A A') : Corr φ.symm A' A := by
  refine ⟨h.2.1, h.1, fun g => ?_⟩
  rw [h.2.2 (φ.symm g), MulEquiv.apply_symm_apply]
end Groups
variable {D : D7}
structure Link (V V' : HSp D) (M : ℕ) (φ : GfC V ≃* GfC V')
    (J : Matrix (Fin V'.rank) (Fin V.rank) (Af D.host.F ⊗[D.host.F] D.host.E))
    (J' : Matrix (Fin V.rank) (Fin V'.rank) (Af D.host.F ⊗[D.host.F] D.host.E)) : Prop where
  rank : V.rank = V'.rank
  h1 : mmul J J' = 1
  h2 : mmul J' J = 1
  hc : ∀ g : GfC V, mmul (finMat D.sp.cm.sig V'.gram (φ g : GA D V')) J = mmul J (finMat D.sp.cm.sig V.gram (g : GA D V))
  lat : ∀ f, Good (D := D) M f → ∀ y, f • y ∈ Formalism.L2.NTheta.LamHat V ↔ f • J.mulVec y ∈ Formalism.L2.NTheta.LamHat V'
  loc : ∀ f, Good (D := D) M f → ∀ y ∈ Formalism.L2.NTheta.LamHat V, f • y ∈ Formalism.L2.NTheta.LamHat V
  loc' : ∀ f, Good (D := D) M f → ∀ y ∈ Formalism.L2.NTheta.LamHat V', f • y ∈ Formalism.L2.NTheta.LamHat V'
namespace Link
variable {V V' : HSp D} {M : ℕ} {φ : GfC V ≃* GfC V'}
  {J : Matrix (Fin V'.rank) (Fin V.rank) (Af D.host.F ⊗[D.host.F] D.host.E)}
  {J' : Matrix (Fin V.rank) (Fin V'.rank) (Af D.host.F ⊗[D.host.F] D.host.E)} (h : Link V V' M φ J J')
include h
variable {K : Set (GA D V)} {K' : Set (GA D V')} {χ : GA D V → ℂ} {χ' : GA D V' → ℂ} (hK : Corr φ K K')
  (hχ : ∀ g : GfC V, (g : GA D V) ∈ K → χ' (φ g : GA D V') = χ g)
include hK hχ
variable {R : Finset (GA D V)} {R' : Finset (GA D V')} (hR : Corr φ (R : Set (GA D V)) (R' : Set (GA D V')))
include hR
end Link
end GlobalTheory.FinAdIdent
end


