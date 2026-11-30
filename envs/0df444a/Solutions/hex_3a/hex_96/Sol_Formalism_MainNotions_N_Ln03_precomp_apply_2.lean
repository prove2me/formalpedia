-- Prove2me | solution 2 for Formalism.MainNotions.N.Ln03.precomp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T09:29:49.740346+00:00
-- url     : https://prove2.me/submissions/afa067bb-2f76-44c2-b9f6-5b2c413723b9

import Definitions.hex_22.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingEveryOrdering
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_96.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_LinkRing
import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct
variable (LL : Type) [Field LL] (l : ℕ) [Fact l.Prime]

set_option maxHeartbeats 400000 in
theorem solution (s : ℕ) (a : (ZMod (l ^ (s + 1)))ˣ) (f : LevelStatements.Link.Ks LL l s) (ζ : Rs LL l s) :
    precomp LL l s a f ζ = f (powR LL l s a ζ) := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [LL, LevelStatements.Link.Ks, Rs, ZMod, powR, precomp]; done)
  | (simp [LL, LevelStatements.Link.Ks, Rs, ZMod, powR, precomp] <;> ring)
  | (unfold LL LevelStatements.Link.Ks Rs ZMod powR precomp <;> simp)
  | (simp only [LL, LevelStatements.Link.Ks, Rs, ZMod, powR, precomp] <;> rfl)
