-- Prove2me | Definitions.hex_63.hex_fd.Def_CVQC_CCZ_31a011bd93
-- name    : CVQC_CCZ_31a011bd93
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:06:54.006527+00:00
-- url     : https://prove2.me/theorems/63fdb161-9446-5d3d-8c6a-0d10b4ac2751
-- title:
--   CCZ One Bad Decoder Low Bell
-- statement:
--   - **CCZ One Bad Decoder Low Bell.** For every original pair of consumed keys the physical reconstructed Bell row and the effective Bell row have identical output density.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZOneBadDecoderLowBell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadDecoderLowBell.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadDecoderLowBell.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_1c.hex_0d.Def_CVQC_CCZ_66720b2dd3
import Definitions.hex_52.hex_e0.Def_CVQC_CCZ_63f3a84f67



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1050000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode Distillation PauliBinary CCZInjection
open scoped Matrix Classical

private abbrev T := 14*10
private abbrev Q (v k : ℕ) := (Fin (nativeUseLayerGroupWidth v k) → ZMod 2) ×
  (Fin (nativeUseLayerGroupWidth v k) → ZMod 2)
private abbrev DecoderKeyPair (v : ℕ) := (Report v × Report v) × (Report v × Report v)

private theorem sign_real_norm (x : ZMod 2) : ‖sign x‖ = 1 := by
  have h : x = 0 ∨ x = 1 := by decide +revert
  rcases h with rfl | rfl <;> simp

/-- For every original pair of consumed keys the physical reconstructed
Bell row and the effective Bell row have identical output density. -/
theorem reconstructedDecoderBell_density {Ref : Type*} (v : ℕ) (i : Fin 14)
    (π : Equiv.Perm (Positions v)) (syn : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (p r : Fin 11 → Pad (Positions v)) (ψ : (Fin 11 → BellLabel) → Ref → ℂ)
    (raw : Fin 11 → BellRecord v) (x y : Ref) :
    let d := decoderMeasuredControlPads i syn
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).2
    let A := readAttackedBellPairBank v 11 (fun j => (decoder j).1) (fun j => (decoder j).2)
      (bellPairBankDataFault v 11 d (encodeBellPairs v 11 π p r ψ)) raw
    A x * star (A y) = attackedBellPairs v 11 π p r e f ψ raw x *
      star (attackedBellPairs v 11 π p r e f ψ raw y) := by
  dsimp only
  rw [reconstructedDecoderBell_eq_effective,reconstructedDecoderBell_eq_effective]
  let d := decoderMeasuredControlPads i syn
  let c := ∏ j, sign ((decoder j).1.z ⬝ᵥ (d j).x + (decoder j).2.z ⬝ᵥ (d j).x)
  let e j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).1
  let f j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).2
  let H := attackedBellPairs v 11 π p r e f ψ raw
  have hc : ‖c‖ = 1 := by simp only [c,norm_prod,sign_real_norm,Finset.prod_const_one]
  have hcc : c * star c = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]
    norm_num
  change (c * H x) * star (c * H y) = H x * star (H y)
  rw [star_mul]
  calc
    _ = (c * star c) * (H x * star (H y)) := by ring
    _ = _ := by rw [hcc,one_mul]

/-- Low-weight one-bad reduction on the actual reconstructed original
decoder Bell read. The original raw transcript stays fixed while the
correctness comparison averages exactly the consumed native pad banks. -/
theorem reconstructedDecoderBell_low_weight_normalForm {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (i : Fin 14) (π : Equiv.Perm (Positions v))
    (q : ∀ k : Fin T, Q v k) (syn : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (ψ : (Fin 11 → BellLabel) → Ref → ℂ) (raw : Fin 11 → BellRecord v)
    (b : Fin 11 → BellLabel) (x y : Ref)
    (h : firstOneBadHighRead v split i q syn decoder = none) :
    let d := decoderMeasuredControlPads i syn
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput i syn) decoder j).2
    (∑ k : Fin 11 → DecoderKeyPair v,
      let p j := padComponents (Positions v) (k j).1
      let r j := padComponents (Positions v) (k j).2
      let A := readAttackedBellPairBank v 11 (fun j => (decoder j).1) (fun j => (decoder j).2)
        (bellPairBankDataFault v 11 d (encodeBellPairs v 11 π p r ψ)) raw
      if decodeBellPairs v 11 π p r raw = some b then A x * star (A y) else 0) =
    if bellPairHistoryPasses v 11 π e f then
      ∑ k : Fin 11 → DecoderKeyPair v,
        let p j := padComponents (Positions v) (k j).1
        let r j := padComponents (Positions v) (k j).2
        let H := measureRawPairs v 11 (encodeBellPairs v 11 π p r ψ) raw
        if decodeBellPairs v 11 π p r raw = some b then H x * star (H y) else 0
    else 0 := by
  dsimp only
  simp only [reconstructedDecoderBell_density v i π syn decoder]
  exact decoderEffectiveBell_normalForm v i π syn decoder ψ raw b x y
    (firstOneBadHighRead_none_effectiveDecoderLowWeight v split i q syn decoder h)

end QSampVerif.TriorthogonalCCZ


