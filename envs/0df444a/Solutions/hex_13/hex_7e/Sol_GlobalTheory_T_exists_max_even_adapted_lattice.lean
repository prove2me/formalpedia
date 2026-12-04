-- Prove2me | solution 1 for GlobalTheory.T.exists_max_even_adapted_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:23:49.011829+00:00
-- url     : https://prove2.me/submissions/b0f82fa9-57f8-45f3-ad3e-7bf598e9b960

import Mathlib
import Definitions.hex_3f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMaxEvenAdaptedLattice
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_d6.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMaxEvenAdaptedLatticeStatement
import Theorems.hex_ae.hex_53.Thm_GlobalTheory_CompanionTheory_KFin_Adapted_exists_maxEven_adapted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] (c : R →+* R) (𝔬 : Subring R), IsHermRing c 𝔬 → ∀ {V : Type} [AddCommGroup V] [Module R V] [Module.Finite R V] (h : V → V → R), IsHerm c h → IsPerfect h → ∀ {r : ℕ} (x y : Fin r → V), IsFrame h x y → ∃ L : Submodule 𝔬 V, IsMaxEven c 𝔬 h L ∧ IsAdapted 𝔬 h x y L := by
  first | exact @GlobalTheory.CompanionTheory.KFin.Adapted.exists_maxEven_adapted | exact GlobalTheory.CompanionTheory.KFin.Adapted.exists_maxEven_adapted | (intros; apply GlobalTheory.CompanionTheory.KFin.Adapted.exists_maxEven_adapted <;> assumption)
end _root_.GlobalTheory.T
