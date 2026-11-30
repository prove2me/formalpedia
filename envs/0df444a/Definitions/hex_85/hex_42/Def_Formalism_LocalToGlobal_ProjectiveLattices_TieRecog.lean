-- Prove2me | Definitions.hex_85.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieRecog
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_TieRecog
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:05:39.609147+00:00
-- url     : https://prove2.me/theorems/8542a165-7828-5f11-b217-8d1daf6d895d
-- title:
--   Tie Recog
-- statement:
--   Definitions and structural lemmas for Tie Recog, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/TieRecog.lean

import Definitions.hex_33.hex_a7.Def_Formalism_LocalToGlobal_ProjectiveLattices_RatRgOfSecRat
import Definitions.hex_62.hex_e8.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecDesc
import Definitions.hex_ab.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ExpBCChart
import Definitions.hex_b6.hex_3e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreProofs
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
section Fr
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
end Fr
open IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.T0
variable {D : D7} {T : Top D}
def SpreadRgSt {j : ℕ} (hG : GenFrEx (T.Q.Xo j) T.Q.c) (κ : Comp (T.Q.Xo j) T.Q.c → (T.U j T.σ₀).Comp) : Prop :=
  ∀ (Z : Comp (T.Q.Xo j) T.Q.c) (x : Frame ((T.U j T.σ₀).X (κ Z)).Ψ D.R.r)
    (hx : x ∈ ((T.U j T.σ₀).X (κ Z)).dom),
    ∃ (A : TRing T.Q.c.F) (yA : FrPt (T.Q.Xo j) T.Q.c A.R) (io : A.R →ₐ[T.Q.c.F] Om Z)
      (ev : A.R →ₐ[T.Q.c.F] CAt T.σ₀) (w : FrPt (T.Q.Xo j) T.Q.c (CAt T.σ₀)) (t : Ix (T.Q.Dw j) → (CAt T.σ₀)ˣ)
      (wO : FrPt (T.Q.Xo j) T.Q.c (Om Z)) (tO : Ix (T.Q.Dw j) → (Om Z)ˣ),
      Function.Injective io ∧ FrMap ev yA w ∧ FrBor t w ((T.U j T.σ₀).un (κ Z) ⟨x, hx⟩) ∧
        FrMap io yA wO ∧ FrBor tO wO (genFr hG Z)
end Formalism.L2.Pj


