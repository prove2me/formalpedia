-- Prove2me | Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeFullDescends
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeFullDescends
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:59:04.293729+00:00
-- url     : https://prove2.me/theorems/6225e688-0317-4bc5-ba57-741d3c99213d
-- title:
--   Wach Expansion Lattice Full Descends
-- statement:
--   Definitions and structural lemmas for Wach Expansion Lattice Full Descends, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeFullDescends.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
namespace GlobalTheory.NL.FullDown
section Series
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
def Bd (u : ℤ → M) : Prop := ∃ m : ℤ, ∀ k < m, u k = 0
theorem conv_low (e : PowerSeries L) {u : ℤ → M} {m : ℤ} (hm : ∀ k < m, u k = 0) :
    ∀ k < m, conv e u k = 0 := by
  intro k hk
  apply finsum_eq_zero_of_forall_eq_zero
  intro j
  rw [hm _ (by omega), smul_zero]
theorem Bd.conv {u : ℤ → M} (hu : Bd u) (e : PowerSeries L) : Bd (conv e u) :=
  let ⟨m, hm⟩ := hu
  ⟨m, conv_low e hm⟩
def Tw (p : L) (φ : M →ₗ[L] M) : (ℤ → M) →ₗ[L] (ℤ → M) :=
  LinearMap.pi fun k => (p ^ k) • φ.comp (LinearMap.proj k)
end Series
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
end Generic
end GlobalTheory.NL.FullDown


