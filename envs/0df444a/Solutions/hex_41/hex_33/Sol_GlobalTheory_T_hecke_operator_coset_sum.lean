-- Prove2me | solution 1 for GlobalTheory.T.hecke_operator_coset_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:19:24.586124+00:00
-- url     : https://prove2.me/submissions/2bf04daf-6530-4474-b1cd-67f46f44e3d1

import Mathlib
import Definitions.hex_62.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorCosetSum
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_fd.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorCosetSumStatement
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_64.hex_55.Thm_GlobalTheory_CompanionTheory_HeckeAvg_hecke_eq_average


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N : ℕ) (J : Subgroup (GL (Fin N) k)), IsCompact (J : Set (GL (Fin N) k)) → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → ∀ (g : GL (Fin N) k) (T : Module.End ℂ (fixed π J)), IsHeckeOp π J g T → ∀ (r : ℕ) (x : Fin r → GL (Fin N) k), 0 < r → (∀ i, x i ∈ J) → (∀ y ∈ J, ∃! i, (x i)⁻¹ * y ∈ J ⊓ J.map (MulAut.conj g).toMonoidHom) → ∀ v : fixed π J, ((T v : fixed π J) : V) = ((r : ℂ)⁻¹) • ∑ i, π (x i * g) (v : V) := by
  first | exact @GlobalTheory.CompanionTheory.HeckeAvg.hecke_eq_average | exact GlobalTheory.CompanionTheory.HeckeAvg.hecke_eq_average | (intros; apply GlobalTheory.CompanionTheory.HeckeAvg.hecke_eq_average <;> assumption)
end _root_.GlobalTheory.T
