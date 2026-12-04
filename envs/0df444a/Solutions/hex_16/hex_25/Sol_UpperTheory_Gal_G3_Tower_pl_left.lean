-- Prove2me | solution 1 for UpperTheory.Gal.G3.Tower.pl_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:51:56.307828+00:00
-- url     : https://prove2.me/submissions/90f32759-352d-4d98-8f23-2097d1d4c7a0

import Definitions.hex_77.hex_02.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_BcMapFst
import Definitions.hex_36.hex_05.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsWtZero
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_f5.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_IsAdmissibleIntegralBasisChangeOne
import Theorems.hex_ec.hex_2b.Thm_UpperTheory_Gal_G3_Tower_tower_admissible_self
import Theorems.hex_57.hex_ff.Thm_UpperTheory_Gal_G3_Tower_pl_pl
import Theorems.hex_81.hex_e1.Thm_UpperTheory_Gal_G3_Tower_pl_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV GlobalTheory.HodgeCoh TensorProduct
universe u v
open UpperTheory UpperTheory.Gal UpperTheory.Gal.G3
open UpperTheory.Gal.G3.Tower
variable {B : Scheme.{0}} {G : Type} [Group G] (X : Tower B G) {R : Type} [Field R] (T : Th.{u} B R)
namespace UpperTheory.Gal.G3.Tower
theorem _root_.solution {i j : X.ι} {h k : G} (a : X.admitted i j h) (hk : k ∈ X.K j) (x : T.H (X.q j)) :
    X.pl T i j (k * h) x = X.pl T i j h x := by
  rw [← X.pl_pl T a (X.tower_admissible_self hk), X.pl_self T hk]
end UpperTheory.Gal.G3.Tower
