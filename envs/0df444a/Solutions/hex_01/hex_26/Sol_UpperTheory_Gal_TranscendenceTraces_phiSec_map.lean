-- Prove2me | solution 1 for UpperTheory.Gal.TranscendenceTraces.phiSec_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:30:04.591382+00:00
-- url     : https://prove2.me/submissions/88ad02fd-da89-425a-bd14-2ae273a2466c

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_59.hex_94.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PhiSecRes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped DirectSum Classical
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TranscendenceTraces
variable {R : Type} [CommRing R] {Z S : Scheme.{0}} (p : Z ⟶ S)
namespace UpperTheory.Gal.TranscendenceTraces
theorem _root_.solution {G G' : Shv R} (f : G ⟶ G') (U : Scheme.{0}) (x : DS p G U) :
    Sec.map ((phi p R).map f) (phiSec p G U x) = phiSec p G' U (DS.map p f U x) :=
  (congrArg (fun h => (h.app (op U)).hom x) (toSheafify_naturality Scheme.etaleTopology ((phiPF p R).map f))).symm
end UpperTheory.Gal.TranscendenceTraces
