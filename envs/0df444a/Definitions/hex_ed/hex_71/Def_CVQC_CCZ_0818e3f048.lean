-- Prove2me | Definitions.hex_ed.hex_71.Def_CVQC_CCZ_0818e3f048
-- name    : CVQC_CCZ_0818e3f048
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:38:36.626375+00:00
-- url     : https://prove2.me/theorems/ed71a41a-e1fc-52ed-8a5f-fc1c0c7065d5
-- title:
--   CCZ One Bad Decoder Trap
-- statement:
--   - **CCZ One Bad Decoder Trap.** The actual simultaneous decoder Bell branch is zero when an effective fault hits the checked trap at one of the 22 relevant decoder readouts. The fault includes the reconstructed incoming Pauli from the earlier accepted syndrome, and the input Bell amplitudes may be entangled.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZOneBadDecoderTrap](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadDecoderTrap.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadDecoderTrap.lean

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

import Definitions.hex_f8.hex_40.Def_CVQC_CCZ_0e375c6865
import Definitions.hex_89.hex_72.Def_CVQC_Authentication_e05bbf2760



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Classical

private abbrev Tape (v : ℕ) :=
  ∀ k : Fin (14*10), (Fin ((nativeUseLayerGroup k).width v) → ZMod 2) ×
    (Fin ((nativeUseLayerGroup k).width v) → ZMod 2)

/-- The actual simultaneous decoder Bell branch is zero when an effective
fault hits the checked trap at one of the 22 relevant decoder readouts.
The fault includes the reconstructed incoming Pauli from the earlier
accepted syndrome, and the input Bell amplitudes may be entangled. -/
theorem oneBadDecoder_accepted_trap_zero {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) (π : Equiv.Perm (Positions v))
    (q : Tape v) (syndrome : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (p r : Fin 11 → Pad (Positions v)) (ψ : (Fin 11 → BellLabel) → Ref → ℂ)
    (raw : Fin 11 → BellRecord v) (b : Fin 11 → BellLabel) (j : Fin 11 × Fin 2)
    (hAccept : decodeBellPairs v 11 π p r raw = some b)
    (hTrap : ¬ (oneBadReadSupport v split bad q syndrome decoder (.inr j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked) :
    let e i := (decoderEffectiveFaults (reconstructedDecoderInput bad syndrome) decoder i).1
    let f i := (decoderEffectiveFaults (reconstructedDecoderInput bad syndrome) decoder i).2
    attackedBellPairs v 11 π p r e f ψ raw = 0 := by
  dsimp only
  let e i := (decoderEffectiveFaults (reconstructedDecoderInput bad syndrome) decoder i).1
  let f i := (decoderEffectiveFaults (reconstructedDecoderInput bad syndrome) decoder i).2
  change attackedBellPairs v 11 π p r e f ψ raw = 0
  apply attackedBellPairs_accepted_trap_zero v 11 π p r e f ψ raw b hAccept j.1
  by_cases hx : j.2 = 0
  · left
    simpa only [oneBadReadSupport,oneBadReadBasis,hx,if_true,e] using hTrap
  · right
    simpa only [oneBadReadSupport,oneBadReadBasis,hx,if_false,f] using hTrap

/-- The exact accepted effective decoder density is zero through any
subsequent physical operator at a checked-trap hit, even for arbitrary
Fourier weight and arbitrary fixed original Bell keys. -/
theorem oneBadDecoder_accepted_trap_density_zero {Ref Out : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) (π : Equiv.Perm (Positions v))
    (q : Tape v) (syndrome : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (p r : Fin 11 → Pad (Positions v)) (ψ : (Fin 11 → BellLabel) → Ref → ℂ)
    (raw : Fin 11 → BellRecord v) (b : Fin 11 → BellLabel) (j : Fin 11 × Fin 2)
    (G : Matrix Out Ref ℂ)
    (hTrap : ¬ (oneBadReadSupport v split bad q syndrome decoder (.inr j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked) :
    let e i := (decoderEffectiveFaults (reconstructedDecoderInput bad syndrome) decoder i).1
    let f i := (decoderEffectiveFaults (reconstructedDecoderInput bad syndrome) decoder i).2
    (if decodeBellPairs v 11 π p r raw = some b then
      amplitudeDensity (G *ᵥ attackedBellPairs v 11 π p r e f ψ raw) else 0) = 0 := by
  dsimp only
  split
  next hAccept =>
    have hz := oneBadDecoder_accepted_trap_zero v split bad π q syndrome decoder p r ψ raw b j hAccept hTrap
    dsimp only at hz
    rw [hz,Matrix.mulVec_zero]
    ext a b
    simp [amplitudeDensity,Matrix.vecMulVec_apply]
  next => rfl

end QSampVerif.CCZInjection


