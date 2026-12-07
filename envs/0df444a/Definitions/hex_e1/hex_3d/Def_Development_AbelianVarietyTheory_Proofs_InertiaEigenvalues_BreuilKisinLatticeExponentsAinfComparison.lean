-- Prove2me | Definitions.hex_e1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeExponentsAinfComparison
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeExponentsAinfComparison
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:26:50.120545+00:00
-- url     : https://prove2.me/theorems/e13df87f-2a51-505c-ae0b-c40d4ac48ae9
-- title:
--   Breuil Kisin Lattice Exponents Ainf Comparison
-- statement:
--   Definitions and structural lemmas for Breuil Kisin Lattice Exponents Ainf Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinLatticeExponentsAinfComparison.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_c9.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerSubOneAinfPropertiesCompatibleRootsStatement
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeCoeffTensorAinfOfFrobeniusEqMatrixMulStatement
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.BKExp
section Int
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O]
  [Module.Finite ℤ_[l] O]
variable (l O) in

def jA : Ainf l →+* OW l O :=
  (inclO l O).toRingHom.comp (Algebra.TensorProduct.includeRight : Ainf l →ₐ[ℤ_[l]] OA l O).toRingHom
variable {ξ ν μ : Ainf l} (hμ : μ = ξ * ν) (hφ : WittVector.frobenius ν = μ)
include hμ hφ
end Int
end GlobalTheory.BKExp
end
noncomputable section
namespace GlobalTheory.BKExp
section Setup
variable {l : ℕ} [Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) {ι : Type} [Fintype ι] [DecidableEq ι]
end Setup
end GlobalTheory.BKExp
end
noncomputable section
namespace GlobalTheory.BKExp
section Coord
variable {l : ℕ} [Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  {t : Wq l a →ₐ[ℤ_[l]] O} {ϖ : PiSys l e} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] {P : PhiMod O K l e a ι} {T : LocLat G ℚ_[l] K O}
  {κ : Type} (b : Module.Basis κ O ↥T.L.T)
def crd (k : κ) : TW (OW l O) T →ₗ[OW l O] OW l O :=
  (Finsupp.lapply k).comp (Algebra.TensorProduct.basis (OW l O) b).repr.toLinearMap
variable (I : Ident t ϖ P T)
def rowv (k : κ) (i : ι) : OW l O := crd b k (I.j (fun j => if i = j then 1 else 0))
end Coord
end GlobalTheory.BKExp
end
noncomputable section
namespace GlobalTheory.BKExp
end GlobalTheory.BKExp
end


