-- Prove2me | solution 1 for GlobalTheory.GalTaylor.exists_pow_smul_mem_MM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:15.137153+00:00
-- url     : https://prove2.me/submissions/498ef05a-5b5a-4d7d-bf77-3ea08d92408f

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensorStatement
import Definitions.hex_f5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowGaloisSubOneMemTensorAcrisImage
import Theorems.hex_57.hex_4e.Thm_GlobalTheory_GalTaylor_pow_smul_mem_S_fin
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
import Theorems.hex_e9.hex_91.Thm_GlobalTheory_BK_mem_vecs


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
open GlobalTheory GlobalTheory.GalTaylor
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.GalTaylor
theorem _root_.solution (P : PhiMod O K l e a ι) {x : Vec K a ι} (hx : x ∈ P.MMl) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (l : K) ^ n • x ∈ P.MM := by
  obtain ⟨n₀, h⟩ := pow_smul_mem_S_fin (κ := ZMod a × ι) (f := fun p => (P.mxInv p.1 *ᵥ x p.1) p.2)
    (fun p => mem_vecs.1 (P.mem_extc_iff.1 (mem_tot.1 hx p.1)) p.2)
  refine ⟨n₀, fun n hn => mem_tot.2 fun τ => P.mem_extc_iff.2 (mem_vecs.2 fun j => ?_)⟩
  rw [Pi.smul_apply, Matrix.mulVec_smul, Pi.smul_apply]
  exact h n hn (τ, j)
end GlobalTheory.GalTaylor
