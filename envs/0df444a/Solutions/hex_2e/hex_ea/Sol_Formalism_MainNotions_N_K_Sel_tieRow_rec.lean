-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Sel.tieRow_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:47:37.449835+00:00
-- url     : https://prove2.me/submissions/14c723aa-b52e-4898-9eef-a30d3b513024

import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Definitions.hex_a6.hex_e2.Def_Formalism_AdmissibleDesigns_InertiaActsTrivially
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_db.hex_f4.Def_Formalism_AdmissibleDesigns_LengthSemilinear
import Theorems.hex_47.hex_7b.Thm_Formalism_MainNotions_N_K_Sel_tieRow_of
import Theorems.hex_c7.hex_dd.Thm_Formalism_MainNotions_N_K_Sel_lenOlSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Sel
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
namespace Formalism.MainNotions.N.K.Sel
theorem _root_.solution {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
    (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
    (rowLen : ℕ → ℕ∞) (lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ)
    (hG : K.SelfGood i) (hadm : TruncatedSeriesCountingIdentities.LengthBoundAtPlaces i r ρ π dc lenRow) (hT : RowTie i dc r ρ π rowLen) :
    TieRow i dc rowLen lenRow := by
  first
  | exact tieRow_of i dc r ρ π rowLen lenRow hG hadm (lenOlSelf i) hT
  | exact tieRow_of _ _ _ _ _ rowLen lenRow hG hadm (lenOlSelf i) hT
end Formalism.MainNotions.N.K.Sel
