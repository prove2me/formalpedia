-- Prove2me | Definitions.hex_c8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTeichmullerOfFrobenius
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTeichmullerOfFrobenius
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:44:35.607922+00:00
-- url     : https://prove2.me/theorems/c8d79fce-83a9-5137-bb59-2ad3587555f1
-- title:
--   Eq Teichmuller Of Frobenius
-- statement:
--   Definitions and structural lemmas for Eq Teichmuller Of Frobenius, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTeichmullerOfFrobenius.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTeichSub
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLawsStatement
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL PowerSeries
noncomputable section
namespace GlobalTheory.HWL.IoLayer
section General
variable {O A E S : Type} [CommRing O] [CommRing A] [CommRing E] [CommRing S]
  [Algebra O A] [Algebra O E] [Algebra O S] [Algebra A E] [IsScalarTower O A E]
def cst (O : Type) [CommRing O] (n : ℕ) : (ZMod n → O) →ₐ[O] LetA O n :=
  AlgHom.pi fun i => (Algebra.ofId O O⟦X⟧).comp (Pi.evalAlgHom O (fun _ : ZMod n => O) i)
end General
section Witt
variable {l : ℕ} [Fact l.Prime]
end Witt
section Concrete
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
def φRA (LL : FinExt l) : RA LL →ₐ[↥(OL LL)] RA LL :=
  Algebra.TensorProduct.map (AlgHom.id _ _) (GlobalTheory.Cyc.IoMap.frobA l)
def gRA (LL : FinExt l) (g : GQ l) : RA LL →ₐ[↥(OL LL)] RA LL :=
  Algebra.TensorProduct.map (AlgHom.id _ _) (AI.actWHom g).toAlgHom
end Concrete
section Assemble
variable {O S : Type} [CommRing O] [CommRing S] [Algebra O S] {n : ℕ}
def shift (O : Type) [CommRing O] (n : ℕ) : (ZMod n → O) →ₐ[O] (ZMod n → O) :=
  AlgHom.pi fun i => Pi.evalAlgHom O (fun _ : ZMod n => O) (i - 1)
end Assemble
section Layer
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s}
end Layer
end GlobalTheory.HWL.IoLayer


