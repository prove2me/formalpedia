-- Prove2me | Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:01:44.36453+00:00
-- url     : https://prove2.me/theorems/6374c212-2852-5b51-bab8-a74df3283c20
-- title:
--   Relations Are Functions
-- statement:
--   Definitions and structural lemmas for Relations Are Functions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/RelationsAreFunctions.lean

import Mathlib
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Theorems.hex_2c.hex_68.Thm_GlobalTheory_TorusExt_gtExt_iota
import Theorems.hex_79.hex_64.Thm_GlobalTheory_TorusExt_iota_smul
import Theorems.hex_0d.hex_15.Thm_GlobalTheory_TorusExt_isIota_iff_eq
import Theorems.hex_c6.hex_5f.Thm_GlobalTheory_TorusExt_isIota_iota
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_e1.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_qk_equiv_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable (hB : D.TauBimult) {k : ℕ}
theorem qk_nsmul (p : QkPt D F k) : k • p.g = iota hB F p.y := by
  obtain ⟨h, h₁, h₂⟩ := p.eq
  exact ((isNsmul_iff_eq _ _ _).1 h₁).symm.trans ((isIota_iff_eq hB _ _).1 h₂)
def qkMk (y : D.X) (g : GtPtF D F) (h : k • g = iota hB F y) : QkPt D F k :=
  ⟨y, g, k • g, (isNsmul_iff_eq _ _ _).2 rfl, (isIota_iff_eq hB _ _).2 h⟩
theorem equiv_iff (p p' : QkPt D F k) :
    QkPt.Equiv D F p p' ↔ ∃ z : D.X, p'.y = p.y + k • z ∧ p'.g = p.g + iota hB F z :=
  exists_congr fun z => and_congr Iff.rfl
    ⟨fun ⟨_, h₁, h₂⟩ => ((isAdd_iff_eq _ _ _).1 h₂).trans (congrArg (p.g + ·) ((isIota_iff_eq hB _ _).1 h₁)),
      fun h => ⟨_, isIota_iota hB z, (isAdd_iff_eq _ _ _).2 h⟩⟩
include hB in
theorem equiv_symm {p p' : QkPt D F k} (h : QkPt.Equiv D F p p') : QkPt.Equiv D F p' p := by
  obtain ⟨z, hy, hg⟩ := (equiv_iff hB _ _).1 h
  exact (equiv_iff hB _ _).2 ⟨-z, by rw [hy, smul_neg, add_neg_cancel_right], by rw [hg, map_neg, add_neg_cancel_right]⟩
include hB in
theorem equiv_trans {p p' p'' : QkPt D F k} (h : QkPt.Equiv D F p p') (h' : QkPt.Equiv D F p' p'') :
    QkPt.Equiv D F p p'' := by
  obtain ⟨z, hy, hg⟩ := (equiv_iff hB _ _).1 h
  obtain ⟨z', hy', hg'⟩ := (equiv_iff hB _ _).1 h'
  exact (equiv_iff hB _ _).2 ⟨z + z', by rw [hy', hy, smul_add, add_assoc], by rw [hg', hg, map_add, add_assoc]⟩
include hB in
theorem equiv_equivalence : Equivalence (QkPt.Equiv D F (k := k)) :=
  ⟨qk_equiv_refl hB, equiv_symm hB, equiv_trans hB⟩
def qkSetoid (F : Type) [Field F] [Algebra (FractionRing R) F] (k : ℕ) : Setoid (QkPt D F k) :=
  ⟨QkPt.Equiv D F, equiv_equivalence hB⟩
def qkZero (F : Type) [Field F] [Algebra (FractionRing R) F] (k : ℕ) : QkPt D F k :=
  qkMk hB 0 0 (by rw [nsmul_zero, map_zero])
def qkAdd (p p' : QkPt D F k) : QkPt D F k :=
  qkMk hB (p.y + p'.y) (p.g + p'.g) (by rw [nsmul_add, qk_nsmul hB, qk_nsmul hB, map_add])
def qkNeg (p : QkPt D F k) : QkPt D F k :=
  qkMk hB (-p.y) (-p.g) (by rw [smul_neg, qk_nsmul hB, map_neg])
def qkShift (p : QkPt D F k) (z : D.X) : QkPt D F k :=
  qkMk hB (p.y + k • z) (p.g + iota hB F z) (by rw [nsmul_add, qk_nsmul hB, map_add, map_nsmul])
section Action
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] (hG : GlobalFnsSt) (oa : D.OAct O)
def qkSmul (a : O) (p : QkPt D F k) : QkPt D F k :=
  qkMk hB (a • p.y) (gtSmul hG oa a p.g) (by
    rw [iota_smul hG oa, ← qk_nsmul hB]; exact (map_nsmul (gtSmulHom hG oa F a) k p.g).symm)
end Action
section Extension
variable {F' : Type} [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F')
  (hf : f.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F')
def qkExt (p : QkPt D F k) : QkPt D F' k :=
  qkMk hB p.y (gtExt D f hf p.g) (by rw [← map_nsmul, qk_nsmul hB, gtExt_iota])
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] (hG : GlobalFnsSt) (oa : D.OAct O)
end Extension
end GlobalTheory.TorusExt


