-- Prove2me | solution 1 for Formalism.L2.G.Cmp.mRatSpan_of_rat_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:47:40.786343+00:00
-- url     : https://prove2.me/submissions/5f0e3c46-f537-40a0-81dd-7941065bf815

import Definitions.hex_88.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_HRatInvOfTriv
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Theorems.hex_d3.hex_d1.Thm_Formalism_L2_G_Cmp_hRatInv_of
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e7.hex_ed.Thm_Formalism_L2_G_Cmp_equivSys_HtupW
import Theorems.hex_da.hex_2f.Thm_Formalism_L2_G_Cmp_mRatSpan_inv
import Theorems.hex_f7.hex_0f.Thm_Formalism_L2_G_Cmp_ratActG_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems NumberField IsDedekindDomain
variable {p : ℕ} (G : GAtP p) {LL : Type} [Field LL] [NumberField LL] (e : LL →+* G.Kf)
namespace Formalism.L2.G.Cmp
theorem _root_.solution [IsFractionRing G.O G.Kf] (w : HeightOneSpectrum (𝓞 LL))
    (hσ : ∀ x : LL, w.valuation LL x ≤ 1 ↔ e x ∈ Set.range (algebraMap G.O G.Kf)) (h2 : G.FinClasses) (hL : RatLev G e) (hB : RatBasis G e) :
    MRatSpan G.P G.comp e G.M :=
  mRatSpan_inv G e h2 (Formalism.L2.G.Cmp.equivSys_HtupW G) (ratActG_of G e hL) (hRatInv_of G e w hσ (ratActG_of G e hL) hB)
end Formalism.L2.G.Cmp
