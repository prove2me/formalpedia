-- Prove2me | solution 1 for GlobalTheory.Mem.LevFin.levQ_finiteIndex_and_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:28:51.183147+00:00
-- url     : https://prove2.me/submissions/8225a01d-1724-44d9-9550-fe9a7bd8e25e

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Theorems.hex_b0.hex_70.Thm_GlobalTheory_Mem_LevFin_lev_finiteIndex
import Theorems.hex_bf.hex_84.Thm_GlobalTheory_Mem_LevFin_lam_root_G
import Theorems.hex_ff.hex_66.Thm_GlobalTheory_GO_ChRoot_lam_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.CongLevel GlobalTheory.GO.ChRoot
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevFin
namespace GlobalTheory.Mem.LevFin
theorem _root_.solution : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))) (G : ChGlob X R.m) (m2 : ℕ), X.Ok → Pr.Ok → L.Ok Ch sel mu cst G m2 → ∀ j, j < R.m → ∀ b P, (L.levQ j b P).H.FiniteIndex ∧ ∀ g, ∃ m : ℕ, 0 < m ∧ (L.levQ j b P).lam g ^ m = 1 := by
  intro X Pr R Ch sel S mu cst L G m2 _ _ hL j hj b P
  refine ⟨lev_finiteIndex hL j b P, fun g => ?_⟩
  by_cases hP : P.1 ∈ Pr.vGs
  · exact lam_root_G hL b P hP g
  · exact lam_root hL (by have := hL.hm; omega) b P hP g
end GlobalTheory.Mem.LevFin
