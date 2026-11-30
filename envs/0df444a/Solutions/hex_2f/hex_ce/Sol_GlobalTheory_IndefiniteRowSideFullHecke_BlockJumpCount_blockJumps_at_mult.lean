-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BlockJumpCount.blockJumps_at.mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:54:27.898057+00:00
-- url     : https://prove2.me/submissions/37fa3ea2-d22b-4114-9f4e-aa9e0dc78b5c

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_c6.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockJumpCount
import Theorems.hex_79.hex_5e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockJumpCount_count_blockJumps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BlockJumpCount
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain
namespace GlobalTheory.IndefiniteRowSideFullHecke.BlockJumpCount
namespace blockJumps_at
theorem _root_.solution {D : D7} (h : blockJumps_at D) (i : D.nd.Loc)
    (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
    (hπ : π ∈ D.nd.Z i) (hr : IsHeckeGalois D.nd i π (r π)) (hs : IsBlockSum D.nd i r ρ π)
    (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (τ : Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] Br.LL D.nbr i w hw) (a : ℤ) :
    multV (Br.PD D.loc D.nbr i w hw) (matRep (Br.loc D.nbr i w hw (rTwO D.nd i r π))) τ a =
      multV (Br.PD D.loc D.nbr i w hw) (matRep (Br.loc D.nbr i w hw (WpO D.nd i ρ π))) τ a +
        (if 0 ≤ a ∧ a < D.R.t then 1 else 0) := by
  obtain ⟨J, h1, h2⟩ := h i r ρ π hπ hr hs w hw τ
  rw [h1.2, h2.2, Multiset.count_add, count_blockJumps]
  push_cast
  rfl
end blockJumps_at
end GlobalTheory.IndefiniteRowSideFullHecke.BlockJumpCount
