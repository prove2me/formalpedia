-- Prove2me | Definitions.hex_db.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFrameThinAffineBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFrameThinAffineBasis
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:30:48.16915+00:00
-- url     : https://prove2.me/theorems/db0993c3-a606-580f-bab7-182aaab8f826
-- title:
--   Exists Line Bundle Frame Thin Affine Basis
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Frame Thin Affine Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleFrameThinAffineBasis.lean

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LBFrameEx
variable {X : Scheme.{0}}
structure Ch (L : LB X) where
  U : X.affineOpens
  m : L.ι
  le : (U : X.Opens) ≤ L.U m
instance (L : LB X) : Preorder (Ch L) where
  le a b := (b.U : X.Opens) ≤ a.U
  le_refl _ := le_rfl
  le_trans _ _ _ h h' := h'.trans h
abbrev opF (L : LB X) : Ch L ⥤ AffOp X where
  obj T := Opposite.op T.U
  map a := (homOfLE (leOfHom a)).op
def unit (L : LB X) (T T' : Ch L) (a : T ⟶ T') : Γ(X, opOf (opF L) T')ˣ :=
  res (le_inf T'.le ((show (T'.U : X.Opens) ≤ T.U from leOfHom a).trans T.le) : (T'.U : X.Opens) ≤ L.U T'.m ⊓ L.U T.m) (L.g T'.m T.m)
def gen (L : LB X) (T : Ch L) (m : L.ι) : Γ(X, opOf (opF L) T ⊓ L.U m)ˣ :=
  res (le_inf inf_le_right (inf_le_left.trans T.le) : (T.U : X.Opens) ⊓ L.U m ≤ L.U m ⊓ L.U T.m) (L.g m T.m)
end GlobalTheory.LBFrameEx


