-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise717.primrec_gStep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:24.532271+00:00
-- url     : https://prove2.me/submissions/b84966ac-e406-4c43-8d54-d2632e35ec92

import Definitions.hex_8b.hex_48.Def_Scott1980_Neighborhood_Exercise717
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_ad.hex_03.Thm_Domain_Recursive_primrec_div2
import Theorems.hex_80.hex_49.Thm_Domain_Recursive_primrec_mod2
import Theorems.hex_9e.hex_37.Thm_Domain_Recursive_primrec_selectFn
import Theorems.hex_07.hex_22.Thm_P2M_Domain_Recursive_primrec_mul__6ad2f675198e
import Theorems.hex_62.hex_f9.Thm_P2M_Domain_Recursive_primrec_sub__65ab16ca9c2d
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Example61 Exercise510 Proposition77
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
open Scott1980.Neighborhood.Exercise717
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}
variable (fe fU fV : ℕ → ℕ) (mIdx : ℕ)
namespace Scott1980.Neighborhood.Exercise717
theorem _root_.solution (hfe : Nat.Primrec fe) (hfU : Nat.Primrec fU) (hfV : Nat.Primrec fV) :
    Nat.Primrec (gStep fe fU fV mIdx) := by
  have hw : Nat.Primrec (fun p : ℕ => p.unpair.1) := Nat.Primrec.left
  have htbl : Nat.Primrec (fun p : ℕ => p.unpair.2) := Nat.Primrec.right
  have hnn : Nat.Primrec (fun p : ℕ => p.unpair.1.unpair.1) := Nat.Primrec.left.comp Nat.Primrec.left
  have hcert : Nat.Primrec (fun p : ℕ => p.unpair.1.unpair.2) :=
    Nat.Primrec.right.comp Nat.Primrec.left
  have hout : Nat.Primrec (fun p : ℕ => p.unpair.1.unpair.2.unpair.1) := Nat.Primrec.left.comp hcert
  have hwit : Nat.Primrec (fun p : ℕ => p.unpair.1.unpair.2.unpair.2.unpair.1) :=
    Nat.Primrec.left.comp (Nat.Primrec.right.comp hcert)
  have hlc : Nat.Primrec (fun p : ℕ => p.unpair.1.unpair.2.unpair.2.unpair.2.unpair.1) :=
    Nat.Primrec.left.comp (Nat.Primrec.right.comp (Nat.Primrec.right.comp hcert))
  have hrc : Nat.Primrec (fun p : ℕ => p.unpair.1.unpair.2.unpair.2.unpair.2.unpair.2) :=
    Nat.Primrec.right.comp (Nat.Primrec.right.comp (Nat.Primrec.right.comp hcert))
  have hb : Nat.Primrec (fun p : ℕ => p.unpair.1.unpair.1 / 2 - 1) :=
    primrec_sub₂ (primrec_div2.comp hnn) (Nat.Primrec.const 1)
  have hlpos : Nat.Primrec (fun p : ℕ =>
      p.unpair.1 - 1 - Nat.pair (p.unpair.1.unpair.1 / 2 - 1).unpair.1
        p.unpair.1.unpair.2.unpair.2.unpair.2.unpair.1) :=
    primrec_sub₂ (primrec_sub₂ hw (Nat.Primrec.const 1))
      ((Nat.Primrec.left.comp hb).pair hlc)
  have hrpos : Nat.Primrec (fun p : ℕ =>
      p.unpair.1 - 1 - Nat.pair (p.unpair.1.unpair.1 / 2 - 1).unpair.2
        p.unpair.1.unpair.2.unpair.2.unpair.2.unpair.2) :=
    primrec_sub₂ (primrec_sub₂ hw (Nat.Primrec.const 1))
      ((Nat.Primrec.right.comp hb).pair hrc)
  have hchildL : Nat.Primrec (fun p : ℕ => listGet p.unpair.2
      (p.unpair.1 - 1 - Nat.pair (p.unpair.1.unpair.1 / 2 - 1).unpair.1
        p.unpair.1.unpair.2.unpair.2.unpair.2.unpair.1)) :=
    primrec_listGet₂ htbl hlpos
  have hchildR : Nat.Primrec (fun p : ℕ => listGet p.unpair.2
      (p.unpair.1 - 1 - Nat.pair (p.unpair.1.unpair.1 / 2 - 1).unpair.2
        p.unpair.1.unpair.2.unpair.2.unpair.2.unpair.2)) :=
    primrec_listGet₂ htbl hrpos
  have hgamma : Nat.Primrec (fun p : ℕ =>
      Nat.pair (fe (Nat.pair p.unpair.1.unpair.2.unpair.1 mIdx)) p.unpair.1.unpair.2.unpair.1) :=
    (hfe.comp (hout.pair (Nat.Primrec.const mIdx))).pair hout
  have hleaf : Nat.Primrec (fun p : ℕ =>
      Nat.pair (fU (Nat.pair p.unpair.1.unpair.2.unpair.2.unpair.1
          (Nat.pair (p.unpair.1.unpair.1 / 2) p.unpair.1.unpair.2.unpair.1)))
        p.unpair.1.unpair.2.unpair.1) :=
    (hfU.comp (hwit.pair ((primrec_div2.comp hnn).pair hout))).pair hout
  have hfVcall : Nat.Primrec (fun p : ℕ =>
      fV (Nat.pair p.unpair.1.unpair.2.unpair.2.unpair.1
        (Nat.pair (Nat.pair
            (listGet p.unpair.2 (p.unpair.1 - 1 - Nat.pair (p.unpair.1.unpair.1 / 2 - 1).unpair.1
              p.unpair.1.unpair.2.unpair.2.unpair.2.unpair.1)).unpair.2
            (listGet p.unpair.2 (p.unpair.1 - 1 - Nat.pair (p.unpair.1.unpair.1 / 2 - 1).unpair.2
              p.unpair.1.unpair.2.unpair.2.unpair.2.unpair.2)).unpair.2)
          p.unpair.1.unpair.2.unpair.1))) :=
    hfV.comp (hwit.pair
      (((Nat.Primrec.right.comp hchildL).pair (Nat.Primrec.right.comp hchildR)).pair hout))
  have hnode : Nat.Primrec (fun p : ℕ =>
      Nat.pair ((listGet p.unpair.2 (p.unpair.1 - 1 - Nat.pair (p.unpair.1.unpair.1 / 2 - 1).unpair.1
              p.unpair.1.unpair.2.unpair.2.unpair.2.unpair.1)).unpair.1
          * (listGet p.unpair.2 (p.unpair.1 - 1 - Nat.pair (p.unpair.1.unpair.1 / 2 - 1).unpair.2
              p.unpair.1.unpair.2.unpair.2.unpair.2.unpair.2)).unpair.1
          * fV (Nat.pair p.unpair.1.unpair.2.unpair.2.unpair.1
              (Nat.pair (Nat.pair
                  (listGet p.unpair.2 (p.unpair.1 - 1 - Nat.pair (p.unpair.1.unpair.1 / 2 - 1).unpair.1
                    p.unpair.1.unpair.2.unpair.2.unpair.2.unpair.1)).unpair.2
                  (listGet p.unpair.2 (p.unpair.1 - 1 - Nat.pair (p.unpair.1.unpair.1 / 2 - 1).unpair.2
                    p.unpair.1.unpair.2.unpair.2.unpair.2.unpair.2)).unpair.2)
                p.unpair.1.unpair.2.unpair.1)))
        p.unpair.1.unpair.2.unpair.1) :=
    (primrec_mul₂ (primrec_mul₂ (Nat.Primrec.left.comp hchildL) (Nat.Primrec.left.comp hchildR))
      hfVcall).pair hout
  refine (primrec_selectFn (primrec_sub₂ (Nat.Primrec.const 1) hnn) hgamma
    (primrec_selectFn (primrec_mod2.comp hnn) hleaf hnode)).of_eq fun p => rfl
end Scott1980.Neighborhood.Exercise717
