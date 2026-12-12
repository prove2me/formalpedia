-- Prove2me | solution 1 for Airr_994VCY.OV100.bloch4_Ccross_from_vectors
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:26:44.223225+00:00
-- url     : https://prove2.me/submissions/d12c8232-f7f8-4dc7-80ea-590d30d5185a

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY
import Theorems.hex_a3.hex_e0.Thm_Airr_994VCY_OV100_vec3_lagrange_identity

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (b1 b2 b3 b4 : Vec3) (R2 : Int)
    (h1 : Vec3.norm2 b1 = R2) (h2 : Vec3.norm2 b2 = R2)
    (h3 : Vec3.norm2 b3 = R2) (h4 : Vec3.norm2 b4 = R2) :
    let s := Vec3.add (Vec3.add b1 b2) (Vec3.add b3 b4)
    let Ccross := Vec3.crossNorm2 b1 s + Vec3.crossNorm2 b2 s +
                  Vec3.crossNorm2 b3 s + Vec3.crossNorm2 b4 s
    let sMs := (Vec3.dot b1 s) * (Vec3.dot b1 s) + (Vec3.dot b2 s) * (Vec3.dot b2 s) +
               (Vec3.dot b3 s) * (Vec3.dot b3 s) + (Vec3.dot b4 s) * (Vec3.dot b4 s)
    Ccross = 4 * (R2 * Vec3.norm2 s) - sMs := by
  dsimp only
  have l1 := vec3_lagrange_identity b1 (Vec3.add (Vec3.add b1 b2) (Vec3.add b3 b4))
  have l2 := vec3_lagrange_identity b2 (Vec3.add (Vec3.add b1 b2) (Vec3.add b3 b4))
  have l3 := vec3_lagrange_identity b3 (Vec3.add (Vec3.add b1 b2) (Vec3.add b3 b4))
  have l4 := vec3_lagrange_identity b4 (Vec3.add (Vec3.add b1 b2) (Vec3.add b3 b4))
  rw [h1] at l1; rw [h2] at l2; rw [h3] at l3; rw [h4] at l4
  omega
