-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.H0_le_finitely_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:34:03.10338+00:00
-- url     : https://prove2.me/submissions/b49e58e5-3b9c-43be-be91-b2a81745fc71

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_29.hex_62.Thm_Formalism_MainNotions_G_LatticeSystems_la_extO_G
import Theorems.hex_03.hex_20.Thm_Formalism_MainNotions_G_LatticeSystems_la_basis
import Theorems.hex_4a.hex_8e.Thm_Formalism_MainNotions_G_LatticeSystems_fn_inj
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (s : Fin (G.P.n' v))
    (Lv : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)) (hLv : IsLattice (G.P.W v) Lv) :
    ∃ N : Submodule G.O (MvPolynomial (Fin (G.P.m + 1) × Fin (G.P.m + 1)) G.Kf), N.FG ∧
      H0 G.O G.P.m (lamAt (G.P.lam0 v) s) (extO G.O (G.P.ι v) (G.P.σ v) s.val Lv) ≤ N := by
  obtain ⟨g, hg, rfl⟩ := hLv
  rw [la_extO_G]
  have hg' := la_tw_det (G.P.ι v) (G.P.σ v) s.val g hg
  obtain ⟨B, -, hB, -, -⟩ := la_basis (fn_inj G v) G.P.m (lamAt (G.P.lam0 v) s) _ hg'
  refine ⟨nablaLTw G.O G.Kf G.P.m (lamAt (G.P.lam0 v) s) (la_tw (G.P.ι v) (G.P.σ v) s.val g), ?_, ?_⟩
  · rw [← hB]
    have : Finite ↥(ssIdx (G.P.m + 1) (G.P.m + 1) (nuOf (lamAt (G.P.lam0 v) s))) :=
      (sSIdxFinite _ _ _).to_subtype
    exact Submodule.fg_span (Set.finite_range B)
  · unfold H0
    split_ifs with h
    · exact iInf₂_le _ ⟨hg', rfl⟩
    · exact bot_le
end Formalism.MainNotions.G.LatticeSystems
