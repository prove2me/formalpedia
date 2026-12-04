-- Prove2me | Definitions.hex_7f.hex_82.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_UntwZero
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_UntwZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T21:04:26.780483+00:00
-- url     : https://prove2.me/theorems/7f826f41-74a2-58a2-bf78-49c66ad76dbe
-- title:
--   Untw Zero
-- statement:
--   Definitions and structural lemmas for Untw Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/DiagonalPullbacks/UntwZero.lean

import Definitions.hex_94.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_ProjectiveBundleFormulaTorsion
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open scoped TensorProduct
namespace UpperTheory.Gal.KunnethLefschetz.Di
structure Steps : Prop where
  ring : RingL
  geoPB : GeoPB
  geoM : GeoM
  c1BC : FirstChernClassBaseChange
  rootNat : RootNat
  powRoot : PowRoot
  untw : Untw
  lim : PBLim
  pbq : PBQOf
  sq : DiagSq
  clear : Clear
  blowBC : G.BlowBC
  blowE : G.BlowE
  pbe : G.PBE
end UpperTheory.Gal.KunnethLefschetz.Di


