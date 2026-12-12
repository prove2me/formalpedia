-- Prove2me | Definitions.hex_b7.hex_fd.Def_YuHalf_Cert_Check1Eval
-- name    : YuHalf_Cert_Check1Eval
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T08:06:50.597077+00:00
-- url     : https://prove2.me/theorems/b7fd97ea-ea31-557e-86ae-761c106f743a

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_26.hex_85.Def_YuHalf_Cert_KernelEval
import Definitions.hex_b9.hex_d2.Def_YuHalf_Cert_ProfileEval

/-!
# `YuHalf.Cert.Check1Eval`: Check 1 Pure-Core Verifier (`S_iso`, Curvature, Small-`x` & Half-Collar)

Pure Lean 4 core (`YuHalf.Cert.KernelEval` and `YuHalf.Cert.ProfileEval` only — zero Mathlib imports,
zero external data). Implements `check1All : Bool`, matching `run_check1()` in
`refs/adel_090_1_gm/cert_yu_gm_arb.py` (lines 660–751):
* **1a (`checkProfileProps`)**: `ρ_iso > 1`, `κ₀ > 0`, `0.002 · κ₀ < 2`, and `S_iso(a₁) < Y(a₁)`.
* **1b (`checkCurvatureBounds`)**: `K_sup = ub(π · ρ_iso / 4) < 79186 / 100000`,
  `s_ratio_lo = 1 - κ₀ / 1000 > 0`, and `K_eff = K_sup / s_ratio_lo ≤ 79715422 / 100000000`.
* **1c (`checkSmallXAllBands`)**: Across all 19 bands, certifies `2α - 1 > 0`, `δ_m < 1/2`,
  `c1_m > 0`, `c2_m_0 > 0`, `kap_hi ≥ 0`, `u_choice_max ≤ 1/200`, and `μ / (1 + kap_hi) - K_eff > 0`.
-/

namespace YuHalf.Cert.Check1Eval

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval

def uMax : B := B.ofRat 1 200

def tMin : B := B.sqrt (B.sub B.one (B.sq uMax))

def kSup : B := (B.div (B.mul B.pi rhoIso) B.four).upperBall

def sRatioLo : B := B.sub B.one (B.div kap0Iso (B.ofInt 1000))

def kEff : B := B.div kSup sRatioLo

def checkProfileProps : Bool :=
  band (B.lt B.one rhoIso)
    (band (B.pos kap0Iso)
      (band (B.lt (B.mul xSmallRatio kap0Iso) B.two)
        (B.lt (SValPt cA1) cY1)))

def checkCurvatureBounds : Bool :=
  band (B.lt kSup (B.ofRat 79186 100000))
    (band (B.pos sRatioLo)
      (B.le kEff (B.ofRat 79715422 100000000)))

def checkSmallXBand (b : BandSpec) : Bool :=
  let dHi := b.dHi.toB
  let al  := b.al.toB
  let mu  := b.mu.toB
  let lam := b.lam.toB
  let twoAlM1 := B.sub (B.mul B.two al) B.one
  let sHi := sArb dHi
  let rml := B.sqrt (B.div mu lam)
  let c0m := B.mul rml uMax
  let deltaM := B.div (B.sub B.one tMin) (B.mul B.two lam)
  let sh4 := B.div sHi fourL
  let c1m := B.sub (B.sub B.half (B.mul al deltaM)) (B.mul sh4 c0m)
  let c2m0 := B.sub B.half (B.mul (B.sub B.one al) deltaM)
  let c2mHi := B.add c2m0 (B.mul sh4 c0m)
  let dMin := B.add B.one (B.mul B.two (B.sqrt (B.mul c1m c2mHi)))
  let s2L := B.div sHi twoL
  let lam1t := B.mul lam (B.add B.one tMin)
  let term1 := B.div B.one lam1t
  let term2 := B.mul (B.div mu lam) (B.sq s2L)
  let term3 := B.mul (B.div twoAlM1 lam1t) (B.mul s2L c0m)
  let bracket := B.add term1 (B.add term2 term3)
  let kapHi := (B.sub (B.mul (B.div (B.mul B.four lam) dMin) bracket) B.one).upperBall
  let onePlusKap := B.add B.one kapHi
  let uChoiceMax := B.div (B.mul (B.mul B.two (B.sqrt (B.mul lam mu))) xSmallRatio) onePlusKap
  let margin := B.sub (B.div mu onePlusKap) kEff
  band (B.pos twoAlM1)
    (band (B.lt deltaM B.half)
      (band (B.pos c1m)
        (band (B.pos c2m0)
          (band (B.nonneg kapHi)
            (band (B.le uChoiceMax uMax)
              (B.pos margin))))))

def checkSmallXList : List BandSpec → Bool
  | [] => true
  | b :: bs => band (checkSmallXBand b) (checkSmallXList bs)

/-- Master Check 1 certificate predicate. -/
def check1All : Bool :=
  band checkProfileProps
    (band checkCurvatureBounds
      (checkSmallXList allBands))

theorem check1All_true : check1All = true := by decide +kernel

end YuHalf.Cert.Check1Eval


