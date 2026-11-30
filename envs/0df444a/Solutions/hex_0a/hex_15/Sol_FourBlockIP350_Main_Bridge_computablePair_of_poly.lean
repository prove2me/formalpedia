-- Prove2me | solution 1 for FourBlockIP350.Main.Bridge.computablePair_of_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:22:34.345385+00:00
-- url     : https://prove2.me/submissions/65906dd9-ef97-46aa-9948-b778e5f777d5

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_6e.hex_3b.Def_FourBlockIP350_Main_BinaryEncoding
import Theorems.hex_f7.hex_ce.Thm_FourBlockIP350_Main_Bridge_intmul_fpt_of_poly

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic FourBlockIP350.Main

theorem solution (g : ℕ → ℕ → ℕ) (κ : ℕ × ℕ → ℕ)
    (kf : List Bool → ℕ) (hk : Automatic.Poly kf)
    (hkf : ∀ a b, kf (encNat a ++ encNat b) = κ (a, b))
    (f : List Bool × List Unit → List Bool) (hf : Automatic.Poly f)
    (hfa : ∀ a b, f (encNat a ++ encNat b, List.replicate (2 ^ κ (a, b)) ()) = encNat (g a b)) :
    ComputablePairFunction g := by
  obtain ⟨C, P, hP⟩ := FourBlockIP350.Main.Bridge.intmul_fpt_of_poly
    (fun p : ℕ × ℕ => encNat p.1 ++ encNat p.2) κ (fun p => encNat (g p.1 p.2))
    kf hk (fun p => hkf p.1 p.2) f hf (fun p => hfa p.1 p.2)
  refine ⟨P, fun a b => ?_⟩
  obtain ⟨t, -, ht⟩ := hP (a, b)
  exact ⟨t, ht⟩
