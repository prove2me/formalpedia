-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.eq_of_resG_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:36:01.17525+00:00
-- url     : https://prove2.me/submissions/5a84e397-a9f7-4ae1-90ff-1595f0505cc4

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_c1.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativelyAmpleTwistDifference
import Theorems.hex_6e.hex_06.Thm_GlobalTheory_Cartier_ext_germ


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
variable {X : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.FormalAlg
theorem _root_.solution {U : X.Opens} {a b : Γ(X, U)}
    (h : ∀ y ∈ U, ∃ (W : X.Opens) (_ : y ∈ W) (hW : W ≤ U), resG X hW a = resG X hW b) : a = b :=
  ext_germ fun y hy => by
    obtain ⟨W, hyW, hW, e⟩ := h y hy
    rw [← germ_resG hW y hyW a, ← germ_resG hW y hyW b, e]
end GlobalTheory.CompanionTheory.FormalAlg
