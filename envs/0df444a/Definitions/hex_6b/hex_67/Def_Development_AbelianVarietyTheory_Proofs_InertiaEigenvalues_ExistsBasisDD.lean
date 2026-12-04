-- Prove2me | Definitions.hex_6b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisDD
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisDD
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T13:59:37.864477+00:00
-- url     : https://prove2.me/theorems/6b672f14-703f-584c-8465-ef6cde76f385
-- title:
--   Exists Basis DD
-- statement:
--   Definitions and structural lemmas for Exists Basis DD, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBasisDD.lean

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnitDualParts
import Definitions.hex_02.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GammaStableInverse
import Definitions.hex_c0.hex_41.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachLettersFree
import Definitions.hex_e9.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CrystallineSubrepresentation
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_35.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.WachTensor
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.UnitDualParts GlobalTheory.EtaleExact
section Ext
variable {O : Type} [CommRing O] (R : Type) [CommRing R] [Algebra O R] {M M' M'' : Type}
    [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M'] [AddCommGroup M''] [Module O M'']
def mulL (m : M ⊗[O] M' →ₗ[O] M'') : R ⊗[O] M →ₗ[R] R ⊗[O] M' →ₗ[R] R ⊗[O] M'' :=
  (TensorProduct.mk R _ _).compr₂
    (m.baseChange R ∘ₗ (AlgebraTensorModule.distribBaseChange O R M M').symm.toLinearMap)
def pairL (β : M →ₗ[O] M' →ₗ[O] O) : R ⊗[O] M →ₗ[R] R ⊗[O] M' →ₗ[R] R :=
  (mulL R (TensorProduct.lift β)).compr₂ (AlgebraTensorModule.rid O R R).toLinearMap
end Ext
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA)
def Descends : Prop :=
  ∀ (ι : Type) [Fintype ι] (M : ι → ι → W.EE) (w : ι → RW),
    (∀ g : G, W.resΓ g = 1 → ∀ i, gR g (w i) = w i) →
    (∀ i, w i = ∑ j, E.ioE (M i j) * φR (w j)) → ∀ i, ∃ e : W.EE, E.ioE e = w i
end Generic
end GlobalTheory.WachTensor


