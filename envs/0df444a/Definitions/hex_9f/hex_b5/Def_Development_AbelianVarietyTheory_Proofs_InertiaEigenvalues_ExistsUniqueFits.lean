-- Prove2me | Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:20:42.520908+00:00
-- url     : https://prove2.me/theorems/9fb56bb7-87bc-5994-89bf-b5d2d4560eeb
-- title:
--   Exists Unique Fits
-- statement:
--   Definitions and structural lemmas for Exists Unique Fits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueFits.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_b1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixedStatement
import Definitions.hex_58.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueCocycleStatement
import Definitions.hex_54.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinatesStatement
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.HerrClassMaps
section Core
variable {l : ℕ} [Fact l.Prime] {G LL O V M : Type} [Group G] [TopologicalSpace G] [Field LL] [CommRing O]
  [Algebra O LL] [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
  [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V] {ρ : Representation LL G V}
  [AddCommGroup M] [Module O M]
def Fits (L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ) (j : ↥L.T →ₗ[O] M) (a : G → M →ₗ[O] M)
    (lam : G →* Multiplicative ℤ_[l]) (b z : M) (c : ↥(latticeCocycles L)) : Prop :=
  ∀ (g : G) (t : ↥L.T), (t : V) = (c : G → V) g →
    (lam g = 1 → j t = -(a g b - b)) ∧ (lam g = Multiplicative.ofAdd 1 → j t = z - (a g b - b))
theorem mem_T {L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ} (c : ↥(latticeCocycles L)) (g : G) : (c : G → V) g ∈ L.T :=
  c.2.2 g (Set.mem_univ _)
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M]
end Core
section Tensor
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL] [Algebra Qp LL]
  [CommRing O] [Algebra O LL] [TopologicalSpace LL] {R : Type} [CommRing R] [Algebra O R]
end Tensor
section Generic
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
  [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] {RW : Type} [CommRing RW] [Algebra O RW]
  (φR : RW →ₐ[O] RW) (gR : G → (RW →ₐ[O] RW))
def Setup (l : ℕ) (T : LocLat G Qp LL O) : Prop :=
  ((∀ y : TW RW T, ∃ b, TWmap φR T b - b = y) ∧
    (∀ b : TW RW T, TWmap φR T b = b → ∃ t : ↥T.L.T, b = (1 : RW) ⊗ₜ[O] t)) ∧
  ∃ τ : TopologicalSpace (TW RW T), letI := τ; T2Space (TW RW T) ∧ IsTopologicalAddGroup (TW RW T) ∧
    Continuous (fun p : G × TW RW T => TWact (gR p.1) T p.1 p.2) ∧
    Topology.IsEmbedding (fun t : ↥T.L.T => (1 : RW) ⊗ₜ[O] t) ∧ CompactSpace ↥T.L.T ∧
    ∀ U ∈ nhds (0 : ↥T.L.T), ∃ k : ℕ, ∀ t : ↥T.L.T, l ^ k • t ∈ U
abbrev jT (RW : Type) [CommRing RW] [Algebra O RW] (T : LocLat G Qp LL O) : ↥T.L.T →ₗ[O] TW RW T :=
  TensorProduct.mk O RW ↥T.L.T 1
variable {φR gR} [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {K₀ K : Type} [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s} {R : WSer Γ} {RA : Type} [CommRing RA] [Algebra O RA]
    {inclR : RA →ₐ[O] RW} {πA : RA} {I : WIo R RA RW inclR φR gR πA}
end Generic
section Concrete
variable {l : ℕ} [Fact l.Prime]
end Concrete
end GlobalTheory.HerrClassMaps


