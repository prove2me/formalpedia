-- Prove2me | Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:11:17.051015+00:00
-- url     : https://prove2.me/theorems/422374f4-14b7-58b3-b44b-19dd537f0fd2
-- title:
--   Span Image Eq
-- statement:
--   Definitions and structural lemmas for Span Image Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/SpanImageEq.lean

import Definitions.hex_74.hex_cb.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainKMem
import Definitions.hex_36.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanRec
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
section Gen
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) (α : Type) {LL : Type} [Field LL] (e : LL →+* Kf) (Mi : Submodule O (FnP P α))
end Gen
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
abbrev FormsJ (j : ℕ) : Type := FormsLL (Fl.Pj j) (Lv.comp j) (c.embW u w h) (Lv.Int j)
structure UpData where

  phi : ∀ j, j + 1 ≤ D.R.m → (((Tw.fm u (D.what₂.muAt w)).lat (j + 1)).V ≃ₗ[D.what₂.LL] FormsJ c u w h Lv (j + 1))

  lat : ∀ j (hj : j + 1 ≤ D.R.m) x, (phi j hj x).1 ∈ Lv.Int (j + 1) ↔
    x ∈ locW D.what₂.places w ((Tw.fm u (D.what₂.muAt w)).lat (j + 1)).L
variable {c Tw u w h Lv}
def UpData.cmpI (X : UpData c Tw u w h Lv) (j : ℕ) (hj : j + 1 ≤ D.R.m) :
    ((Tw.fm u (D.what₂.muAt w)).lat (j + 1)).V →ₛₗ[c.embW u w h] Lv.Fm (j + 1) where
  toFun x := (X.phi j hj x).1
  map_add' x y := by rw [map_add]; rfl
  map_smul' a x := by rw [map_smul]; rfl
open Classical in

def UpData.cmpS (X : UpData c Tw u w h Lv) (j : ℕ) :
    ((Tw.fm u (D.what₂.muAt w)).lat (j + 1)).V →ₛₗ[c.embW u w h] Lv.Fm (j + 1) :=
  if hj : j + 1 ≤ D.R.m then X.cmpI j hj else 0
theorem UpData.cmpS_apply (X : UpData c Tw u w h Lv) (j : ℕ) (hj : j + 1 ≤ D.R.m)
    (x : ((Tw.fm u (D.what₂.muAt w)).lat (j + 1)).V) : X.cmpS j x = (X.phi j hj x).1 := by
  unfold UpData.cmpS
  rw [dif_pos hj]
  rfl
def UpData.up (X : UpData c Tw u w h Lv) : CmpUp c Tw u w h Lv :=
  CmpUp.ofRat X.cmpS
    (fun j hj x y hxy => (X.phi j hj).injective (Subtype.ext (by rw [← X.cmpS_apply j hj, ← X.cmpS_apply j hj]; exact hxy)))
    (fun j hj x => by rw [X.cmpS_apply j hj]; exact (X.phi j hj x).2.2)
def DescUp (c : LatCmp D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl) : Prop :=
  ∀ j, j + 1 ≤ D.R.m → MRatSpan (Fl.Pj (j + 1)) (Lv.comp (j + 1)) (c.embW u w h) (Lv.Int (j + 1))
end Formalism.L2.G.Cmp


