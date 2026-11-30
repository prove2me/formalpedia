-- Prove2me | Definitions.hex_92.hex_f0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridge
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridge
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:33:28.495158+00:00
-- url     : https://prove2.me/theorems/92f07dc9-8426-56d5-9079-cdf94b53510e
-- title:
--   Gen Bridge
-- statement:
--   Definitions and structural lemmas for Gen Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/GenBridge.lean

import Definitions.hex_bc.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeA
import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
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
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
def idIso {Y : Scheme.{0}} (M : LB Y) : LB.Iso M M := ⟨fun p => M.g p.1 p.2⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
section Gx
variable {S : Type} [CommRing S] (x : Sp S ⟶ Xo.X)
def gxLift {Z : Scheme.{0}} (a : Z ⟶ Sp S) (b : Z ⟶ Xo.univ.t.G.left) (w : b ≫ Xo.univ.t.G.hom = a ≫ x) :
    Z ⟶ Gx x :=
  (lift (Over.homMk a rfl : Over.mk (a ≫ x) ⟶ Over.mk x) (Over.homMk b w : Over.mk (a ≫ x) ⟶ Xo.univ.t.G)).left
theorem gx_w : (snd (Over.mk x) Xo.univ.t.G).left ≫ Xo.univ.t.G.hom = (fst (Over.mk x) Xo.univ.t.G).left ≫ x := by
  exact (Over.w (snd (Over.mk x) Xo.univ.t.G)).trans (Over.w (fst (Over.mk x) Xo.univ.t.G)).symm
def gxU : pullback Xo.univ.t.G.hom x ⟶ Gx x := gxLift x (pullback.snd _ _) (pullback.fst _ _) pullback.condition
def gxV : Gx x ⟶ pullback Xo.univ.t.G.hom x :=
  pullback.lift (snd (Over.mk x) Xo.univ.t.G).left (fst (Over.mk x) Xo.univ.t.G).left (gx_w x)
theorem gxV_snd : gxV x ≫ pullback.snd _ _ = (fst (Over.mk x) Xo.univ.t.G).left := by
  exact pullback.lift_snd _ _ _
end Gx
section BC
variable {S T : Type} [CommRing S] [CommRing T] (ψ : S →+* T) (x : Sp S ⟶ Xo.X)
theorem bcU_w : (pullback.fst (pullback.snd Xo.univ.t.G.hom x) (spMap ψ) ≫ pullback.fst Xo.univ.t.G.hom x) ≫
    Xo.univ.t.G.hom = pullback.snd (pullback.snd Xo.univ.t.G.hom x) (spMap ψ) ≫ spMap ψ ≫ x := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc]
def bcU : pullback (pullback.snd Xo.univ.t.G.hom x) (spMap ψ) ⟶ Gx (spMap ψ ≫ x) :=
  gxLift (spMap ψ ≫ x) (pullback.snd _ _) (pullback.fst _ _ ≫ pullback.fst _ _) (bcU_w ψ x)
theorem bcV_w : (bcPm ψ x ≫ gxV x) ≫ pullback.snd Xo.univ.t.G.hom x =
    (fst (Over.mk (spMap ψ ≫ x)) Xo.univ.t.G).left ≫ spMap ψ := by
  rw [Category.assoc, gxV_snd, bcPm, ← Over.comp_left, whiskerRight_fst, Over.comp_left] <;> rfl
def bcV : Gx (spMap ψ ≫ x) ⟶ pullback (pullback.snd Xo.univ.t.G.hom x) (spMap ψ) :=
  pullback.lift (bcPm ψ x ≫ gxV x) (fst (Over.mk (spMap ψ ≫ x)) Xo.univ.t.G).left (bcV_w ψ x)
end BC
end ReciprocityTheory.ChartRestriction.G.PullbackSections


