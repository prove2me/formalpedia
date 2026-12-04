-- Prove2me | Definitions.hex_48.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenHom
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenHom
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T20:30:34.773538+00:00
-- url     : https://prove2.me/theorems/48277d35-b52a-5836-bad1-223046de714f
-- title:
--   Gen Hom
-- statement:
--   Definitions and structural lemmas for Gen Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GenHom.lean

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace GlobalTheory.CompanionTheory.GE.TwGen
variable {X : Scheme.{0}} {H : ReciprocityTheory.ChartRestriction.G.Semi.LB X}
def genHom (hH : H.IsLB) {P : X.Modules} (n : ℤ) (b : Γ(GlobalTheory.twistZ P H n, ⊤)) :
    GlobalTheory.twistZ (SheafOfModules.unit X.ringCatSheaf) H (-n) ⟶ P :=
  GlobalTheory.Twist.map (GlobalTheory.lbZPow H (-n)) (GlobalTheory.QCoh.sectionHom b) ≫
    (GlobalTheory.Twist.twistZAddIso P hH (add_neg_cancel n)).hom ≫ (GlobalTheory.Twist.twistZZeroIso P hH).inv
def genSub (hH : H.IsLB) {P : X.Modules} (n : ℤ) (b : Γ(GlobalTheory.twistZ P H n, ⊤)) : Subobject P :=
  imageSubobject (genHom hH n b)
end GlobalTheory.CompanionTheory.GE.TwGen


