-- Prove2me | Definitions.hex_5d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SecondClosedOfFirstClosed
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SecondClosedOfFirstClosed
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:23:34.86005+00:00
-- url     : https://prove2.me/theorems/5d23068d-a815-49d3-b8a4-8b3728bf2928
-- title:
--   Second Closed Of First Closed
-- statement:
--   Definitions and structural lemmas for Second Closed Of First Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SecondClosedOfFirstClosed.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_35.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockHodgeTateJumps
import Definitions.hex_c6.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockJumpCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
namespace GlobalTheory.BlockJumpsCompare
section Continuity
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
  [IsTopologicalRing O] {X : Type} [TopologicalSpace X]
end Continuity
section Glob
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc)
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i)))
def HasGalois : Prop := ∃ r₀ : N.X i → (GE N →* GL (Fin R.nV) (N.O i)), GoodR N i r₀
end Glob
def FirstAt (D : D7) (i : D.nd.Loc) : Prop :=
  ∀ (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i),
    π ∈ D.nd.Z i → IsHeckeGalois D.nd i π (r π) → GlobalTheory.IndefiniteRowSideFullHecke.BlockJumpCount.IsBlockSum D.nd i r ρ π →
    ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
      (τ : Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] Br.LL D.nbr i w hw),
      ∃ J : Multiset ℤ,
        GlobalTheory.IndefiniteRowSideFullHecke.BlockJumpCount.IsJumpMultiset (Br.PD D.loc D.nbr i w hw)
          (matRep (Br.loc D.nbr i w hw (WpO D.nd i ρ π))) τ J ∧
        GlobalTheory.IndefiniteRowSideFullHecke.BlockJumpCount.IsJumpMultiset (Br.PD D.loc D.nbr i w hw)
          (matRep (Br.loc D.nbr i w hw (rTwO D.nd i r π))) τ (J + GlobalTheory.IndefiniteRowSideFullHecke.BlockJumpCount.blockJumps D.R.t)
end GlobalTheory.BlockJumpsCompare
end


