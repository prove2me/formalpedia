-- Prove2me | Definitions.hex_cd.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PPSemichar
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PPSemichar
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T21:16:57.33522+00:00
-- url     : https://prove2.me/theorems/cd909f48-10ae-5d7b-a46b-592f676acd80
-- title:
--   PPSemichar
-- statement:
--   Definitions and structural lemmas for PPSemichar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/PPSemichar.lean

import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_af.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_Semichar
import Definitions.hex_16.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnFrameA
import Definitions.hex_49.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnFrameB
import Definitions.hex_44.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnHolFamOfHolTo
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_52.hex_41.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPrim
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj MonObj
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
def mulTy {g : ℕ} (ty : Fin g → E →+* ℂ) (a : 𝓞 E) (z : Fin g → ℂ) : Fin g → ℂ := fun i => ty i (a : E) * z i
section Prim
variable {U : Unf Xo c σ r} {k : U.Comp} {x : (U.X k).dom} (W : UnfAt U k x)
def qW (z : Fin W.g → ℂ) : Sp ℂ ⟶ Xo.univ.t.G.left := (W.F.ex (W.ik k) W.Pm z).left
def tyW' : Fin W.g → E →+* ℂ := fun j => relab c σ (W.e j).1
def linI (I : Finset (Fin 2)) (z : Fin W.g → ℂ) : Fin W.g → ℂ :=
  (if (0 : Fin 2) ∈ I then z else 0) + (if (1 : Fin 2) ∈ I then mulTy (tyW' W) H.w0 z else 0)
def linB (I : Finset (Fin 2)) (b : (W.F.Di (W.ik k)).La) : (W.F.Di (W.ik k)).La :=
  (if (0 : Fin 2) ∈ I then b else 0) + (if (1 : Fin 2) ∈ I then H.w0 • b else 0)
abbrev phiP : Fin 1 ⊕ ULift.{0} (Finset (Fin 2)) → (Xo.univ.t.G.left ⟶ Xo.univ.t.G.left) :=
  Sum.elim (fun _ => 𝟙 Xo.univ.t.G.left) (cφG Xo.univ.t ![𝟙 Xo.univ.t.G, Xo.univ.t.act.act H.w0])
abbrev epsP : Fin 1 ⊕ ULift.{0} (Finset (Fin 2)) → ℤ := Sum.elim (fun _ => 1) fun I => -cε 2 I
def linK : Fin 1 ⊕ ULift.{0} (Finset (Fin 2)) → (Fin W.g → ℂ) → (Fin W.g → ℂ) :=
  Sum.elim (fun _ z => z) fun I z => linI W I.down z
def linBK : Fin 1 ⊕ ULift.{0} (Finset (Fin 2)) → (W.F.Di (W.ik k)).La → (W.F.Di (W.ik k)).La :=
  Sum.elim (fun _ b => b) fun I b => linB W I.down b
end Prim
end ReciprocityTheory.ChartRestriction.G.PullbackSections


