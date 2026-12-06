-- Prove2me | solution 1 for Tile.Construction.Head.Vacant.std_ne_head
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:17:05.954789+00:00
-- url     : https://prove2.me/submissions/e9c10c45-4fe8-48f2-8bcf-65d76ef95b67

import Definitions.hex_c7.hex_02.Def_Tile_Construction_Chain_CrossSplit
import Definitions.hex_80.hex_36.Def_Tile_Construction_Progress_ContextUnique_grp
import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

/-- The station row fits inside half a block: `32L + 20 < H`. -/
theorem width_lt_half (n : ℕ) : 32 * Lz n + 20 < 17 * hz n + 170 := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold Lz hz
  omega

end Tile.Construction.Chain.RetentionHome



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

theorem inCube_of_inStrip {H : ℤ} (hH : 124 ≤ H) {f : Fin 4} {w : Pt} (h : InStrip H f w) :
    InCube H w := by
  fin_cases f <;> simp only [InStrip, InCube] at h ⊢ <;> omega

/-- **The four strips are pairwise disjoint** (`H ≥ 124`). -/
theorem strip_face_unique {H : ℤ} (hH : 124 ≤ H) {f f' : Fin 4} {w : Pt}
    (h : InStrip H f w) (h' : InStrip H f' w) : f = f' := by
  fin_cases f <;> fin_cases f' <;> simp only [InStrip] at h h' <;> first | rfl | omega

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

theorem half_ge' (n : ℕ) : 124 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have := half_ge n; omega

/-- **The strip certificate** (affine, pass index explicit, every `n`, all four
sides): a crossing-pass cell that leaves its sender's cube lies in the receiving
strip of the face it crosses. -/
theorem strip_of_outside (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ) (u : Pt)
    (hlo : (leg n s).lo ≤ i) (hhi : i ≤ (leg n s).hi)
    (hbox : -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧
      -8 ≤ u.2.2 ∧ u.2.2 ≤ 18)
    (hout : ¬ InCube (Tile.Construction.Model.Repr.halfScale n) (rot ((leg n s).place i u) side)) :
    InStrip (Tile.Construction.Model.Repr.halfScale n) (face side s)
      (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
          (rot ((leg n s).place i u) side)) := by
  have hH := halfScale_eq n
  have hc := scale_eq n
  have hw := width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbox
  rw [hH] at hout ⊢
  rw [hc]
  fin_cases side <;> cases s <;>
    simp [face, faceIdx, InStrip, InCube, recv, dirOf, leg, Leg.place, rot, rot1,
      Tile.Construction.Model.Scale.px] at hlo hhi hout ⊢ <;>
    omega

theorem ediv_block (c H b x : ℤ) (hc : c = 2 * H) (h0 : -H ≤ x) (h1 : x < H) :
    (c * b + H + x) / c = b := by
  have hpos : 0 < c := by omega
  rw [show c * b + H + x = (H + x) + b * c by ring,
    Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem scaleInt_eq (n : ℕ) :
    scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl

/-- A centred offset in the cube stays in its block. -/
theorem blockIndex_at (n : ℕ) (q : Position 3) {w : Pt}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) w) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (at_ n q w) = q := by
  have hc := scale_eq_two_half n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext k
  change (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q k +
      Tile.Construction.Model.Repr.halfScale n + vec w k) /
    scaleInt (Tile.Construction.Model.Repr.blockScale n) = q k
  rw [scaleInt_eq]
  fin_cases k
  · exact ediv_block _ _ _ _ hc h1 h2
  · exact ediv_block _ _ _ _ hc h3 h4
  · exact ediv_block _ _ _ _ hc h5 h6

/-- Moving to the neighbour block in direction `f`. -/
theorem at_recv (n : ℕ) (b : Position 3) (f : Fin 4) (w : Pt) :
    at_ n b w = at_ n (b + vec (dirOf f)) (recv (Tile.Construction.Model.Scale.scaleR5 n) f w) := by
  funext k
  simp only [at_, scaleInt_eq, recv, Pi.add_apply]
  fin_cases k <;> simp [vec] <;> ring

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Chain.Footprint
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Footprint

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.Construction.Model.Scale (Pt rot rot1)

section Legs

variable (n : ℕ)

local notation "P" => Tile.Construction.Model.Scale.px (Lz n)

local notation "h" => hz n

local notation "R" => Rz n

local notation "L" => Lz n

local notation "Y" => yF n

local notation "D" => dlyLast n

end Legs

/-- `dlyLast` bounds: `17·D ≤ 32(L-1) + 16`. -/
theorem dlyLast_le (n : ℕ) : 17 * dlyLast n ≤ 32 * (Lz n - 1) + 16 := by
  unfold dlyLast; omega

end Tile.Construction.Chain.Footprint



end

-- source: Tile.Construction.Native.RetentionNotch
section

set_option autoImplicit false

namespace Tile.Construction.Native.RetentionNotch

open Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- **Only TDN_12 reaches the notch** (affine, pass index explicit, every `n`, all
four sides, box templates).  A crossing cell outside its sender at receiver depth
at least 113 is a cell of the last TDN pass of chain 0, 1 or 3, at depth
`97 + u.y`, so `u.y ≥ 16`. -/
theorem notch_is_tdn12 (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ) (u : Pt)
    (hlo : (leg n s).lo ≤ i) (hhi : i ≤ (leg n s).hi)
    (hbox : -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧
      -8 ≤ u.2.2 ∧ u.2.2 ≤ 18)
    (hout : ¬ InCube (Tile.Construction.Model.Repr.halfScale n) (rot ((leg n s).place i u) side))
    (hd : 113 ≤ depthOf (Tile.Construction.Model.Repr.halfScale n) (face side s)
      (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
          (rot ((leg n s).place i u) side))) :
    ((s = .c0tdn ∧ i = 11) ∨ (s = .c1tdn ∧ i = 8) ∨ (s = .c3tdn ∧ i = 2)) ∧
      depthOf (Tile.Construction.Model.Repr.halfScale n) (face side s)
        (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
            (rot ((leg n s).place i u) side)) =
          97 + u.2.1 ∧
      16 ≤ u.2.1 := by
  have hH := halfScale_eq n
  have hc := scale_eq n
  have hw := width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbox
  rw [hH] at hout hd ⊢
  rw [hc] at hd ⊢
  fin_cases side <;> cases s <;>
    simp [face, faceIdx, depthOf, InCube, recv, dirOf, leg, Leg.place, rot, rot1,
      Tile.Construction.Model.Scale.px] at hlo hhi hout hd ⊢ <;>
    omega

end Tile.Construction.Native.RetentionNotch



end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

theorem destination_incoming (b : Macro) (s : Side) :
    destination (incoming b s) = b ∧ receivingSide (incoming b s) = s := by
  refine ⟨?_, opp_opp s⟩
  simp only [destination, incoming, Position.translate, sideStep_opp]
  abel

/-- On `Tile.Construction.Encoding.GridLayout.slice` the planar step embeds as `vec (dirOf s)`. -/
theorem embed_sideStep (s : Side) : slice.embed (sideStep s) = vec (dirOf s) := by
  fin_cases s <;> (funext k; fin_cases k <;> rfl)

/-- **The destination is the geometric neighbour across the face** used by
`Tile.Construction.Chain.RetentionCommit.transit_strip`. -/
theorem embed_destination (e : Edge) :
    slice.embed (destination e) = slice.embed e.1 + vec (dirOf e.2) := by
  simp only [destination, Position.translate, map_add, embed_sideStep]
  exact add_comm _ _

theorem rot_eq_rotSide (s : Side) (p : Pt) : rot p s.val = rotSide s p := by
  fin_cases s
  · rfl
  · rfl
  · rfl
  · show (-p.2.1, -(-p.1), p.2.2) = (-p.2.1, p.1, p.2.2)
    rw [neg_neg]

/-- Chain 0's final landing (`leg n .c0tdn).landing 12`) in the sender's
unrotated frame: `(px L − 1, 17h + 285, 0)`. -/
theorem landing12_eq (n : ℕ) :
    (leg n .c0tdn).landing 12 = (-32 * Lz n - 18, 17 * hz n + 285, 0) := by
  simp only [leg, Leg.landing, rot, Nat.zero_mod, Function.iterate_zero, id,
    Tile.Construction.Model.Scale.px]
  ext <;> simp <;> ring

theorem recv_rotSide (n : ℕ) (s : Side) (z : ℤ) :
    recv (Tile.Construction.Model.Scale.scaleR5 n) s (rotSide s
        (-32 * Lz n - 18, 17 * hz n + 285, z)) =
      rotSide s (gX n, gY n, z) := by
  have hc := Tile.Construction.Chain.RetentionHome.scale_eq n
  fin_cases s <;>
    simp only [recv, rotSide, dirOf, gX, gY,
      Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The reader as a cube offset of the destination block. -/
theorem readerCell_eq_at (n : ℕ) (b : Macro) (s : Side) :
    readerCell n b s = at_ n (slice.embed (destination (b, s))) (rotSide s (gX n, gY n, 1)) := by
  rw [readerCell, Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n _ s,
    embed_destination, rot_eq_rotSide, landing12_eq]
  have : Tile.Construction.Model.Scale.lift ((-32 * Lz n - 18, 17 * hz n + 285, (0 : ℤ)) : Pt) =
      (-32 * Lz n - 18, 17 * hz n + 285, 1) := by
    simp [Tile.Construction.Model.Scale.lift]
  rw [this, recv_rotSide]

theorem embed_injective : Function.Injective slice.embed :=
  slice.project_embed.injective

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Chain.CrossSplit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossSplit

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.TemplatesAll (chainTemplates)

open Tile.Construction.Chain.RetentionHome (Lz hz Leg Leg.place Site leg PassTemplates outCells r5Transit place)

open Tile.Construction.Chain.RetentionCommit (InCube place_eq_at blockIndex_at)

open Tile.Construction.Model.ServiceInstallLayout (slice portOwn)

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- The site leg places pass `i` exactly as the crossing leg does. -/
theorem siteLeg_place (n : ℕ) (s : Site) (i : ℤ) (u : Pt) :
    (siteLeg n s).leg.place i u = (leg n s).place i u := by
  cases s <;> rfl

theorem chain0_split (n : ℕ) : ∀ l ∈ chain0 n, LegSplit n l := by
  simp only [chain0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (4 : ℤ) ≤ i
            · right
              refine ⟨Site.c0tdn, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))

theorem chain1_split (n : ℕ) : ∀ l ∈ chain1 n, LegSplit n l := by
  simp only [chain1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (1 : ℤ) ≤ i
            · right
              refine ⟨Site.c1tdn, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))

theorem chain3_split (n : ℕ) : ∀ l ∈ chain3 n, LegSplit n l := by
  simp only [chain3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (hz n + 14) ≤ i
            · right
              refine ⟨Site.c3stage4, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (0 : ℤ) ≤ i
            · right
              refine ⟨Site.c3stage5, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (0 : ℤ) ≤ i
            · right
              refine ⟨Site.c3tdn, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))

/-- **Every own-chain pass stays home or is a crossing-site pass** (every `n`, side,
leg, pass, template cell in the leg's box). -/
theorem chain_split (n : ℕ) (side : Fin 4) {l : ChainLeg} (hl : l ∈ chainLegs n)
    {i : ℤ} (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi) {u : Pt} (hu : kindBox n l.kind u) :
    InCube (Tile.Construction.Model.Repr.halfScale n) (rot (l.leg.place i u) side) ∨
      ∃ s, siteLeg n s = l ∧ (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi := by
  simp only [chainLegs, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · exact chain0_split n l hl side i u hlo hhi hu
  · exact chain1_split n l hl side i u hlo hhi hu
  · exact chain3_split n l hl side i u hlo hhi hu

end Tile.Construction.Chain.CrossSplit

open Tile.Construction.Chain.CrossSplit in
#print axioms passTemplates

open Tile.Construction.Chain.CrossSplit in
#print axioms chain_split



end

-- source: Tile.Construction.Intake.Lane
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Lane

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 SpatialOwner)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Model.Witness

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

theorem laneCell_reader (n : ℕ) (e : Edge) {q : Position 3} (h0 : q 0 = -1) (h1 : q 1 = 1)
    (h2 : q 2 = 1) : laneCell n e q = readerCell n e.1 e.2 := by
  rw [readerCell_eq_at, laneCell, lanePt, h0, h1, h2]
  have : ((gX n + -1 + 1, gY n + 1 - 1, (1 : ℤ)) : Pt) = (gX n, gY n, 1) :=
    Prod.ext (by ring) (Prod.ext (by ring) rfl)
  rw [this]

variable {SL : Type} [DecidableEq SL]

section Cube

variable {TL : Type} [DecidableEq TL] {U : System 3 SL} {n C Mw : ℕ}

end Cube

end

end Tile.Construction.Intake.Lane

namespace Tile.Construction.Intake.Lane

end Tile.Construction.Intake.Lane



end

-- source: Tile.Construction.Passes.Out.OutgoingFrames
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingFrames

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Chain.RetentionHome (vec place Leg)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

theorem rot_mod (u : Pt) (s : ℕ) : Tile.Construction.Model.Scale.rot u s =
    Tile.Construction.Model.Scale.rot u (s % 4) := by
  unfold Tile.Construction.Model.Scale.rot; rw [Nat.mod_mod]

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

section Seams

variable (n : ℕ)

local notation "L" => Tile.Construction.Chain.RetentionHome.Lz n

end Seams

end Root

end Tile.Construction.Passes.Out.OutgoingFrames



end

end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

theorem place_mod (n : ℕ) (b : Position 3) (s : ℕ) (v : Tile.Construction.Model.Scale.Pt) :
    Tile.Construction.Chain.RetentionHome.place n b s v =
        Tile.Construction.Chain.RetentionHome.place n b (s % 4) v := by
  unfold Tile.Construction.Chain.RetentionHome.place; rw
      [Tile.Construction.Passes.Out.OutgoingFrames.rot_mod v s]

theorem two_le_L (n : ℕ) : 2 ≤ Tile.Construction.Model.Scale.wordLengthR5 n :=
    Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Head.Vacant
section

set_option autoImplicit false

namespace Tile.Construction.Head.Vacant

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Model.ServiceInstallLayout (destination exitSide incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame ptOf)

/-- The HEAD reader site of side `side` of `y` in the cube coordinates of `y`. -/
theorem head_at (n : ℕ) (y : Position 2) (side : Fin 4) :
    Tile.Construction.Progress.CaseNoHead.headSite n y side =
      Tile.Construction.Chain.RetentionCommit.at_ n
          (Tile.Construction.Encoding.GridLayout.slice.embed y)
          (rotSide (side + 2) (gX n, gY n, 1)) := by
  unfold Tile.Construction.Progress.CaseNoHead.headSite
  rw [Tile.Construction.Intake.Lane.laneCell_reader _ _ rfl rfl rfl,
      Tile.Construction.Model.ServiceInstallLayout.readerCell_eq_at]
  rw [show ((incoming y side).1, (incoming y side).2) = incoming y side from rfl,
    (Tile.Construction.Model.ServiceInstallLayout.destination_incoming y side).1]
  rfl

/-- The HEAD lies in the receiving strip of its face. -/
theorem head_strip (n : ℕ) (f : Fin 4) :
    Tile.Construction.Chain.RetentionCommit.InStrip (Tile.Construction.Model.Repr.halfScale n) f
        (rotSide f (gX n, gY n, 1)) := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hw := Tile.Construction.Chain.RetentionHome.width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  have hL : (0 : ℤ) ≤ Lz n := by unfold Lz; positivity
  fin_cases f <;> simp only [Tile.Construction.Chain.RetentionCommit.InStrip, rotSide, gX,
                      gY] <;> rw [hH] <;> omega

/-- The HEAD is at depth `115` on every face. -/
theorem head_depth (n : ℕ) (f : Fin 4) :
    Tile.Construction.Native.RetentionNotch.depthOf (Tile.Construction.Model.Repr.halfScale n) f
        (rotSide f (gX n, gY n, 1)) = 115 := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  fin_cases f <;> simp only [Tile.Construction.Native.RetentionNotch.depthOf, rotSide, gX,
                      gY] <;> rw [hH] <;> ring

/-- `at_` is injective on cube coordinates. -/
theorem at_inj (n : ℕ) {q q' : Position 3} {w w' : Tile.Construction.Model.Scale.Pt}
    (hw : Tile.Construction.Chain.RetentionCommit.InCube (Tile.Construction.Model.Repr.halfScale n)
        w)
    (hw' : Tile.Construction.Chain.RetentionCommit.InCube (Tile.Construction.Model.Repr.halfScale n)
        w')
    (h : Tile.Construction.Chain.RetentionCommit.at_ n q w =
        Tile.Construction.Chain.RetentionCommit.at_ n q' w') : q = q' ∧ w = w' := by
  have hq : q = q' := by
    rw [← Tile.Construction.Chain.RetentionCommit.blockIndex_at n q
        hw, ← Tile.Construction.Chain.RetentionCommit.blockIndex_at n q' hw', h]
  subst hq
  refine ⟨rfl, ?_⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Tile.Construction.Chain.RetentionCommit.at_, Tile.Construction.Chain.RetentionHome.vec]
      at h0 h1 h2
  simp at h0 h1 h2
  obtain ⟨a, b, c⟩ := w
  obtain ⟨a', b', c'⟩ := w'
  simp only at h0 h1 h2
  rw [h0, h1, h2]

/-- The face directions are the quarter turns of `(0, 1, 0)`. -/
theorem dirOf_eq_rot (f : Fin 4) : Tile.Construction.Chain.RetentionCommit.dirOf f =
    Tile.Construction.Model.Scale.rot (0, 1, 0) f.val := by
  fin_cases f <;> rfl

/-- The coordinates of a last-TDN-pass cell landing on the HEAD of the crossed face. -/
theorem tdn_coords (n : ℕ) (t : Fin 4) {s' : Tile.Construction.Chain.RetentionHome.Site} {i : ℤ}
    (hsite : (s' = .c0tdn ∧ i = 11) ∨ (s' = .c1tdn ∧ i = 8) ∨ (s' = .c3tdn ∧ i = 2))
    (u : Tile.Construction.Model.Scale.Pt)
    (hw : Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
        (Tile.Construction.Chain.RetentionCommit.face t s')
        (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg n s').place i
            u) t.val) =
      rotSide (Tile.Construction.Chain.RetentionCommit.face t s') (gX n, gY n, 1)) :
    u.1 = -1 ∧ u.2.2 = -6 := by
  have hc := Tile.Construction.Chain.RetentionHome.scale_eq n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  have hL : (2 : ℤ) ≤ Lz n := by
    unfold Lz; exact_mod_cast Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L n
  have hwid := Tile.Construction.Chain.RetentionHome.width_lt_half n
  have i0 : ∀ p : Tile.Construction.Model.Scale.Pt, Tile.Construction.Model.Scale.rot1^[0] p = p :=
      fun _ => rfl
  have i1 : ∀ p : Tile.Construction.Model.Scale.Pt, Tile.Construction.Model.Scale.rot1^[1] p =
      Tile.Construction.Model.Scale.rot1 p := fun _ => rfl
  have i2 : ∀ p : Tile.Construction.Model.Scale.Pt, Tile.Construction.Model.Scale.rot1^[2] p =
      Tile.Construction.Model.Scale.rot1 (Tile.Construction.Model.Scale.rot1 p) := fun _ => rfl
  have i3 : ∀ p : Tile.Construction.Model.Scale.Pt, Tile.Construction.Model.Scale.rot1^[3] p =
      Tile.Construction.Model.Scale.rot1 (Tile.Construction.Model.Scale.rot1
          (Tile.Construction.Model.Scale.rot1 p)) := fun _ => rfl
  have v2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  obtain ⟨a, b, c⟩ := u
  rw [← Tile.Construction.Model.ServiceInstallLayout.rot_eq_rotSide] at hw
  unfold Tile.Construction.Chain.RetentionCommit.recv at hw
  rw [dirOf_eq_rot] at hw
  unfold Tile.Construction.Chain.RetentionCommit.face at hw
  rw [Fin.val_add] at hw
  obtain ⟨_ | _ | _ | _ | k, ht⟩ := t
  rotate_left 4
  · omega
  all_goals rcases hsite with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [i0, i1, i2, i3, v2, v3, Tile.Construction.Chain.RetentionCommit.faceIdx,
        Tile.Construction.Chain.RetentionHome.leg, Tile.Construction.Chain.RetentionHome.Leg.place,
      Tile.Construction.Model.Scale.rot, Tile.Construction.Model.Scale.rot1, gX, gY,
          Tile.Construction.Model.Scale.px, Fin.val_zero, Fin.val_one, Fin.isValue,
      Nat.reduceAdd, Nat.reduceMod, Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, id_eq, Prod.mk.injEq] at hw
    rw [hc] at hw
    simp only
    omega

/-- **A standard chain cell is never a HEAD of another block** unless it is a last-TDN-pass
cell at local `(-1, 18, -6)`. -/
theorem std_ne_head_proof (n : ℕ) (B : Position 2) (s : ℕ)
    {l : Tile.Construction.Chain.Footprint.ChainLeg}
    (hl' : l ∈ Tile.Construction.Chain.Footprint.chainLegs n) (hk : l.kind = .std) {i : ℤ}
    (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi) {u : Tile.Construction.Model.Scale.Pt}
    (hu : Tile.Construction.Chain.Footprint.stdBox n u) (y : Position 2) (side : Fin 4) (hy : y ≠ B)
    (heq : Tile.Construction.Chain.RetentionHome.place n
        (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u) =
      Tile.Construction.Progress.CaseNoHead.headSite n y side) :
    ∃ s' : Tile.Construction.Chain.RetentionHome.Site,
        Tile.Construction.Chain.CrossSplit.siteLeg n s' = l ∧
      ((s' = .c0tdn ∧ i = 11) ∨ (s' = .c1tdn ∧ i = 8) ∨ (s' = .c3tdn ∧ i = 2)) ∧
      u = (-1, 18, -6) := by
  have hsd : s % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hhead := head_strip n (side + 2)
  have hheadC := Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
      (Tile.Construction.Chain.RetentionCommit.half_ge' n) hhead
  rw [head_at, place_mod, Tile.Construction.Chain.RetentionCommit.place_eq_at] at heq
  have hcontra : ¬ Tile.Construction.Chain.RetentionCommit.InCube
      (Tile.Construction.Model.Repr.halfScale n) (Tile.Construction.Model.Scale.rot
      (l.leg.place i u) (s % 4)) := by
    intro hin
    obtain ⟨hq, -⟩ := at_inj n hin hheadC heq
    exact hy (Tile.Construction.Model.ServiceInstallLayout.embed_injective hq).symm
  rcases Tile.Construction.Chain.CrossSplit.chain_split n ⟨s % 4, hsd⟩ hl' hlo hhi
      (by rw [hk]; exact hu) with
    hin | ⟨s', hs', h1, h2⟩
  · exact absurd hin hcontra
  have hpl : l.leg.place i u = (Tile.Construction.Chain.RetentionHome.leg n s').place i u := by
    rw [← hs', Tile.Construction.Chain.CrossSplit.siteLeg_place]
  rw [hpl] at heq hcontra
  have hs := Tile.Construction.Chain.RetentionCommit.strip_of_outside n ⟨s % 4, hsd⟩ s' i u h1 h2 hu
      hcontra
  rw [Tile.Construction.Chain.RetentionCommit.at_recv n _
      (Tile.Construction.Chain.RetentionCommit.face ⟨s % 4, hsd⟩ s')] at heq
  obtain ⟨-, hw⟩ := at_inj n (Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
      (Tile.Construction.Chain.RetentionCommit.half_ge' n) hs)
    hheadC heq
  have hF : Tile.Construction.Chain.RetentionCommit.face ⟨s % 4, hsd⟩ s' = side + 2 := by
    rw [hw] at hs
    exact Tile.Construction.Chain.RetentionCommit.strip_face_unique
        (Tile.Construction.Chain.RetentionCommit.half_ge' n) hs hhead
  have hd : 113 ≤ Tile.Construction.Native.RetentionNotch.depthOf
      (Tile.Construction.Model.Repr.halfScale n)
      (Tile.Construction.Chain.RetentionCommit.face ⟨s % 4, hsd⟩ s')
      (Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
          (Tile.Construction.Chain.RetentionCommit.face ⟨s % 4, hsd⟩ s')
        (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg n s').place i
            u) (s % 4))) := by
    rw [hw, hF, head_depth]; norm_num
  obtain ⟨hsite, hdep, -⟩ := Tile.Construction.Native.RetentionNotch.notch_is_tdn12 n ⟨s % 4, hsd⟩
      s' i u h1 h2 hu hcontra hd
  have hy18 : u.2.1 = 18 := by
    have : Tile.Construction.Native.RetentionNotch.depthOf
        (Tile.Construction.Model.Repr.halfScale n) (Tile.Construction.Chain.RetentionCommit.face
        ⟨s % 4, hsd⟩ s')
        (Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
            (Tile.Construction.Chain.RetentionCommit.face ⟨s % 4, hsd⟩ s')
          (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg n s').place
              i u) (s % 4))) = 115 := by
      rw [hw, hF, head_depth]
    rw [this] at hdep; omega
  have hw' := hw
  rw [← hF] at hw'
  obtain ⟨hx, hz⟩ := tdn_coords n ⟨s % 4, hsd⟩ hsite u hw'
  refine ⟨s', hs', hsite, ?_⟩
  obtain ⟨a, b, c⟩ := u
  simp only at hx hy18 hz
  rw [hx, hy18, hz]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end Tile.Construction.Head.Vacant



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Head in
open Tile.Construction.Head.Vacant in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Out.OutgoingEnvelope in
open Tile.Construction.Passes.Out.OutgoingLegs in
open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Model.ServiceInstallLayout (destination exitSide incoming gX gY rotSide) in
open Tile.Construction.Chain.RetentionHome (Lz hz) in
open Tile.Construction.Passes.Out.OutgoingFrames (legFrame ptOf) in
theorem solution :
    ∀ (n : ℕ) (B : Position 2) (s : ℕ)
    {l : Tile.Construction.Chain.Footprint.ChainLeg}
    (hl' : l ∈ Tile.Construction.Chain.Footprint.chainLegs n) (hk : l.kind = .std) {i : ℤ}
    (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi) {u : Tile.Construction.Model.Scale.Pt}
    (hu : Tile.Construction.Chain.Footprint.stdBox n u) (y : Position 2) (side : Fin 4) (hy : y ≠ B)
    (heq : Tile.Construction.Chain.RetentionHome.place n
        (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u) =
      Tile.Construction.Progress.CaseNoHead.headSite n y side),
    ∃ s' : Tile.Construction.Chain.RetentionHome.Site,
        Tile.Construction.Chain.CrossSplit.siteLeg n s' = l ∧
      ((s' = .c0tdn ∧ i = 11) ∨ (s' = .c1tdn ∧ i = 8) ∨ (s' = .c3tdn ∧ i = 2)) ∧
      u = (-1, 18, -6) :=
  @Tile.Construction.Head.Vacant.std_ne_head_proof
end
