-- Prove2me | Definitions.hex_fb.hex_b5.Def_Prove2MeSteinerbergerDelayPeriods
-- name    : Prove2MeSteinerbergerDelayPeriods
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:27:59.094415+00:00
-- url     : https://prove2.me/theorems/fbb57a87-e9bf-5c7a-b559-dea7ff2c6890
-- title:
--   Exact least periods in Steinerberger’s one-sided delay equation — definitions
-- statement:
--   Resonance means a whole-number shift by T gives one. The delay constraint applies at every x with strictly negative value and uses the two shifted derivatives exactly as stated. A mode is a sine and cosine at one frequency plus a real constant.
-- source:
--   Stefan Steinerberger, A rigidity phenomenon for the Hardy–Littlewood maximal function, §3.1, https://www.impan.pl/shop/en/publication/transaction/download/product/91307#page=13

import Mathlib

namespace Prove2MeSteinerbergerDelayPeriods

def Resonant (T : ℝ) : Prop := ∃ m : ℤ, (m : ℝ)*T=1

def OneSided (f : ℝ → ℝ) : Prop :=
  ∀ x, f x < 0 → deriv f (x+1)-f (x+1) = -deriv f (x-1)-f (x-1)

def Sinusoid (f : ℝ → ℝ) : Prop :=
  ∃ c a b ω : ℝ, ∀ x, f x=c+a*Real.cos (ω*x)+b*Real.sin (ω*x)

end Prove2MeSteinerbergerDelayPeriods


