-- Prove2me | Definitions.hex_f7.hex_20.Def_XQ9H00B
-- name    : XQ9H00B
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T16:14:52.490099+00:00
-- url     : https://prove2.me/theorems/f720847d-2874-5fb6-868f-ad6ad76375fe

import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001
import Definitions.hex_61.hex_ed.Def_YuQ9_E700
import Definitions.hex_0e.hex_ed.Def_YuHalf_C2002
import Definitions.hex_58.hex_4f.Def_YuHalf_C2003
import Definitions.hex_b5.hex_76.Def_YuQ9_E799
import Definitions.hex_29.hex_d5.Def_YuQ9_E805a
import Definitions.hex_5c.hex_94.Def_YuQ9_E801
import Definitions.hex_a0.hex_97.Def_YuQ9_E803
import Definitions.hex_cb.hex_4a.Def_YuQ9_E808
import Definitions.hex_1e.hex_7d.Def_YuQ9_E798
import Definitions.hex_23.hex_fd.Def_YuHalf_C2009
import Definitions.hex_c2.hex_6d.Def_YuQ9_E794c
import Definitions.hex_ed.hex_c6.Def_YuQ9_E795
import Definitions.hex_59.hex_01.Def_YuQ9_E796

/-!
# `XQ9H00R`: pollution-free reduced bundle.

Reduced port of the `XQ9H00` bundle keeping ONLY the members whose upstream import
closure is free of `YuQ9.Cert.*` declarations. `Definitions.Def_XQ9H00` also
carries `YuQ9.Exterior.BaseBridge`, whose closure reaches `Definitions.Def_YuQ9_E808`
-> E712 -> ... -> E703; E703 declares `YuQ9.Cert.band/bsel/qLe/...` over `QInt`.
Inside `namespace YuQ9.Cert.FourierSound` the enclosing-namespace chain is searched
BEFORE the opened namespaces, so those names shadowed `YuHalf.Cert.*` and
`YuQ9.Cert.FourierEval.*`, breaking `unfold qLe intLe` in `YuQ9.Cert.FourierSoundCore`.
This bundle keeps the environment clean so the upstream bodies compile unchanged.
-/

/-! upstream: YuQ9.Exterior.BaseBridge -/
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.BaseBridge`: Unconditional Exterior Claims 1, 2, 3, and 5b

Closes the `PeanoSteinKhintchine` interface of `YuQ9.Exterior.Claim1` directly from
`YuQ9.Base97.Stein.khintchine_stein_part2` (Lemma 3.2(2)) and exports 100% unconditional
exterior stability theorems with zero extra hypotheses:

- `peanoSteinKhintchine_proved` : `YuQ9.Exterior.PeanoSteinKhintchine`
- `claim1_structural_cap_uncond` : `d(g) ≥ 1/32 ⇒ (∀ i, ĝ({i}) ≤ 15/16) ∧ W_1(g) ≤ 29/32`
- `claim1_table2_envelope_uncond` : all 10 Table-2 low-`β` caps on `[k/20, (k+1)/20]`
- `claim2_small_rho_strict_uncond` : strict `< F_9(ρ)` on `0 < ρ ≤ 3/20` for non-dictators
- `claim3_near_dictator_strict_uncond` : strict `< F_9(ρ)` on `3/20 ≤ ρ < 1` when `¬ d(g) ≥ 1/32`
- `claim5b_high_rho_tail_uncond` : strict `< F_9(ρ)` on `99/100 ≤ ρ < 1` when `d(g) ≥ 1/32`
-/

namespace YuQ9.Exterior

open YuQ9.Exterior.Claim1Eval

/-- Equivalence between `YuQ9.Exterior.IsMonotone` and `YuQ9.Bridge.IsMonotone`. -/

theorem isMonotone_iff_bridge {N : ℕ} (g : (Fin N → Bool) → ℝ) :
    IsMonotone g ↔ YuQ9.Bridge.IsMonotone g :=
  Iff.rfl
theorem peanoSteinKhintchine_proved : PeanoSteinKhintchine := by
  intro N u δ hnorm hu hδ1
  have hδ0 : 0 < δ := by
    by_contra hle
    push Not at hle
    have hu0 : ∀ i : Fin N, u i = 0 := fun i => abs_nonpos_iff.mp (le_trans (hu i) hle)
    have hsum0 : (∑ i : Fin N, u i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hu0 i]; ring
    linarith
  simpa [YuQ9.Base97.Stein.a0] using
    YuQ9.Base97.Stein.khintchine_stein_part2 (u := u) (δ := δ) hnorm hδ0 hδ1 hu
theorem claim1_structural_cap_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hd : DistToDictatorsGe g (1 / 32)) :
    (∀ i : Fin N, QStab.fc g {i} ≤ 15 / 16) ∧ QStab.W1 g ≤ 29 / 32 :=
  claim1_structural_cap peanoSteinKhintchine_proved hB hmono hd
theorem claim1_low_beta_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : YuQ9.Spec.IsBoolean g)
    (hfc : ∀ i : Fin N, |QStab.fc g {i}| ≤ 1 / 2) :
    QStab.W1 g < 29 / 32 :=
  claim1_low_beta peanoSteinKhintchine_proved hB hfc
theorem claim1_table2_envelope_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : YuQ9.Spec.IsBoolean g)
    (k : Fin 10) (hfc : ∀ i : Fin N, |QStab.fc g {i}| ≤ ((k.val + 1 : ℕ) : ℝ) / 20) :
    QStab.W1 g < (table2CapNum k : ℝ) / 200 :=
  claim1_table2_envelope peanoSteinKhintchine_proved hB k hfc
theorem claim2_small_rho_strict_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hnd : ¬ YuQ9.Spec.IsDictator g)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 3 / 20) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ :=
  claim2_small_rho_strict peanoSteinKhintchine_proved hbal hB hmono hnd hρ0 hρ
theorem claim2_small_rho_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 3 / 20) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) ≤ YuQ9.Spec.F9 ρ :=
  claim2_small_rho peanoSteinKhintchine_proved hbal hB hmono hρ0 hρ
theorem claim3_near_dictator_strict_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hnotdict : ¬ YuQ9.Spec.IsDictator g)
    (hnear : ¬ DistToDictatorsGe g (1 / 32))
    {ρ : ℝ} (hρ_lo : 3 / 20 ≤ ρ) (hρ_hi : ρ < 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ :=
  claim3_near_dictator_of_not_distGe hbal hB hmono hnotdict hnear hρ_lo hρ_hi
theorem claim3_near_dictator_uncond {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hmono : IsMonotone g)
    (hnear : ¬ DistToDictatorsGe g (1 / 32))
    {ρ : ℝ} (hρ_lo : 3 / 20 ≤ ρ) (hρ_hi : ρ ≤ 1) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) ≤ YuQ9.Spec.F9 ρ :=
  claim3_near_dictator_of_not_distGe_Icc hbal hB hmono hnear hρ_lo hρ_hi
end YuQ9.Exterior


