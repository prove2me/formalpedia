-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.secRatio_secMono_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:42:18.032067+00:00
-- url     : https://prove2.me/submissions/ea727b2f-f189-4f9d-ba38-5045658c7d75

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_3e.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VeryAmpleTensorPowerSections
import Theorems.hex_34.hex_ac.Thm_GlobalTheory_CompanionTheory_FormalAlg_prod_update_eq_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg
namespace GlobalTheory.CompanionTheory.FormalAlg
theorem _root_.solution {X : Scheme.{0}} {L : LB X} {τ : Type} {d D : ℤ} {k : ℕ} (h : d * k = D)
    (a : τ → LB.Sec (pw L d)) (w : Fin k → τ) (l : Fin k) (c : τ)
    (hl : nonzeroLocus (secMono h a w) ≤ nonzeroLocus (a (w l))) :
    secRatio (secMono h a w) (secMono h a (Function.update w l c)) = resG X hl (secRatio (a (w l)) (a c)) := by
  refine (eq_secRatio _ _ fun κ => ?_).symm
  have key := secRatio_on (a (w l)) (a c) κ
    (W := nonzeroLocus (secMono h a w) ⊓ (pw L D).U κ) (inf_le_left.trans hl) inf_le_right
  have := prod_update_eq_mul (fun t => resG X (inf_le_right : nonzeroLocus (secMono h a w) ⊓ (pw L D).U κ ≤ L.U κ)
    (chartFn (a t) κ)) w l c _ key
  change resG X _ (∏ l', chartFn (a (Function.update w l c l')) κ) = _ * resG X _ (∏ l', chartFn (a (w l')) κ)
  rw [map_prod, map_prod, resG_resG]
  exact this
end GlobalTheory.CompanionTheory.FormalAlg
