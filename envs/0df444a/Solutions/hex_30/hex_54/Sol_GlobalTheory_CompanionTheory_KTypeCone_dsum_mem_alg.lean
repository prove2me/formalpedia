-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTypeCone.dsum_mem_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:30:07.584683+00:00
-- url     : https://prove2.me/submissions/839f9a83-2bd3-4a38-9205-b78d84420949

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
variable {n : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
local notation "𝐘" => WithLp 2 (V × W)
variable {E1 E2 : Fin n → Fin n → Module.End ℂ V} {F1 F2 : Fin n → Fin n → Module.End ℂ W}
namespace GlobalTheory.CompanionTheory.KTypeCone
theorem _root_.solution {p : Module.End ℂ V × Module.End ℂ W} (hp : p ∈ pairAlg E1 E2 F1 F2) :
    dsum p ∈ alg (sumF E1 F1) (sumF E2 F2) := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl | rfl⟩ := hx
    · exact Algebra.subset_adjoin ⟨a, b, Or.inl rfl⟩
    · exact Algebra.subset_adjoin ⟨a, b, Or.inr rfl⟩
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy
end GlobalTheory.CompanionTheory.KTypeCone
