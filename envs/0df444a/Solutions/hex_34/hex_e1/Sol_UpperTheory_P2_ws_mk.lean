-- Prove2me | solution 1 for UpperTheory.P2.ws_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T23:52:55.723681+00:00
-- url     : https://prove2.me/submissions/7474c1b9-96ae-4cc6-b859-98fcdb12c467

import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
import Definitions.hex_ad.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AffineLineHomExistsUniqueOfGlobalSection
import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplicativeGroupHomExistsUniqueOfUnit
import Definitions.hex_3f.hex_e2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyIsUnitOrIsUnitOfSpanPairEqTop
import Definitions.hex_07.hex_0d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EpiFreeBiprodDescOfZariskiLocallySurjective
import Definitions.hex_ee.hex_57.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoChart
import Theorems.hex_ca.hex_b7.Thm_UpperTheory_P2_prod_sx_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {E : Spc}
namespace UpperTheory.P2
theorem _root_.solution {S : Scheme.{0}} {p : ℕ} {T : Scheme.{0}} (s : T ⟶ S) (e : Sx E p T) (c : Sx (Dv 1) p T) :
    ∃ x : Sx (WS E S) p T, pt ps x = s ∧ x.map pe = e ∧ x.map pc = c := by
  obtain ⟨z, h1, h2⟩ := prod_sx_mk (A := sch.obj S) (p := p) (T := T) s e
  obtain ⟨x, h3, h4⟩ := prod_sx_mk z c
  refine ⟨x, ?_, ?_, h4⟩
  · change (x.map prod.fst).map prod.fst = s
    rw [h3, h1]
  · change (x.map prod.fst).map prod.snd = e
    rw [h3, h2]
end UpperTheory.P2
