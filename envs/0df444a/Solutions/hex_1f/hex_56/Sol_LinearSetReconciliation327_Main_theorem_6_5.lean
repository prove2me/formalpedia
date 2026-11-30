-- Prove2me | solution 1 for LinearSetReconciliation327.Main.theorem_6_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:41:04.006064+00:00
-- url     : https://prove2.me/submissions/e86af756-d4ca-42df-ae87-224c000cd509

import Mathlib
import Definitions.hex_2a.hex_e9.Def_LinearSetReconciliation327_Main_Basic
import Definitions.hex_dc.hex_86.Def_LinearSetReconciliation327_Main_WordRAM
import Definitions.hex_d1.hex_e5.Def_LinearSetReconciliation327_Main_ZR_Final
import Definitions.hex_82.hex_ea.Def_LinearSetReconciliation327_Main_ZR_Emu
import Definitions.hex_be.hex_bc.Def_LinearSetReconciliation327_Main_ZR_Tog
import Definitions.hex_35.hex_dd.Def_LinearSetReconciliation327_Main_ZR_Dec01

open scoped ENNReal
open Finset
open LinearSetReconciliation327.Main LinearSetReconciliation327.Main.Z

theorem solution :
    ∃ (progUp progDec : Program) (cW Cl Cu Cd : ℝ) (pl pu : ℕ),
      0 < cW ∧ 0 ≤ Cl ∧ 0 < Cu ∧ 0 < Cd ∧
      ∀ (n d : ℕ) (ε : ℝ), 2 ≤ d → d ≤ n → 0 < ε → ε ≤ 1 / 2 →
        let lam : ℕ := ⌈lg (1 / ε)⌉₊
        ∃ (W M : ℕ) (spec : TableSpec) (det : ℕ → ℕ)
          (H : spec.Seed → (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2)),
          WidthOK W n cW (lg n) ∧ spec.Fits W ∧ wordsOf W M ≤ 2 ^ W ∧
          (M : ℝ) ≤ L n d + Cl * d + Cl * (lam : ℝ) * lg n ^ pl ∧
          (∀ r, ColumnWeightLE (H r) (Cu * lg n ^ pu)) ∧
          (∀ r, TogglesWithin progUp (spec.env W det r) (H r) (Cu * lg n ^ pu)) ∧
          (∀ (r : spec.Seed) (y : Fin M → ZMod 2), ∃ s' : RAMState,
            HaltsWithin progDec (spec.env W det r)
              (Cd * (d : ℝ) * Real.exp (Cd * lg (lg n) ^ 2)) (decoderStart W y []) s') ∧
          (∀ x : Fin n → ZMod 2, (univ.filter fun i => x i = 1).card ≤ d →
            1 - ε ≤ prU (fun r : spec.Seed => ∃ s' : RAMState,
              HaltsWithin progDec (spec.env W det r)
                (Cd * (d : ℝ) * Real.exp (Cd * lg (lg n) ^ 2)) (decoderStart W (H r x) []) s' ∧
              OutputsSupport s' x)) :=
  final_6_5 emuGen emuGen_ok tog0St tog1St tog2St dec0St dec1St dec2St
    (tog0_ok emuGen) (tog1_ok emuGen) (tog2_ok emuGen) (dec0_ok emuGen) (dec1time_ok emuGen)
    (dec1corr_ok emuGen) (dec2time_ok emuGen) (dec2corr_ok emuGen)
