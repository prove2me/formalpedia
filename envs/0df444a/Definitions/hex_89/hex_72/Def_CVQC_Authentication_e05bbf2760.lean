-- Prove2me | Definitions.hex_89.hex_72.Def_CVQC_Authentication_e05bbf2760
-- name    : CVQC_Authentication_e05bbf2760
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:16:44.243731+00:00
-- url     : https://prove2.me/theorems/89723212-8d6a-5c1c-9baf-2b96b4acb979
-- title:
--   Uniform target code and low-weight authenticated Bell readout
-- statement:
--   - **Uniform Target Code.** The target description is the second field of the published common input.
--   - **Trap Code Low Weight Bell.** The affine update of two pads for the physical Bell CNOT is a permutation.
--   - **Trap Code Low Weight Parallel Bell.** Literal product of the decoder's disjoint physical Bell circuits, with the fixed Pauli history immediately before the prescribed X and Z measurements.
--
--   The corresponding formal source files are [Lem_QSampVerif_UniformTargetCode](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_UniformTargetCode.lean), [Lem_QSampVerif_TrapCodeLowWeightBell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TrapCodeLowWeightBell.lean), [Lem_QSampVerif_TrapCodeLowWeightParallelBell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TrapCodeLowWeightParallelBell.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_UniformTargetCode.lean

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

import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_9e.hex_3e.Def_CVQC_Authentication_38f8c303ce
import Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_UniformTargetCode


set_option autoImplicit false

namespace QSampVerif.UniformTargetCode

open QAlgorithms.Complexity RealCompilerLayout

/-- The target description is the second field of the published common input. -/
theorem inputTarget_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) = C.encode := by
  obtain ⟨f, hf, hs⟩ := TupleFieldEmitter.extractField_polytime 1
  refine ⟨f, hf, fun lam C => ?_⟩
  have hInput : commonInput lam C = tup [unary lam] ++ selfDelim C.encode ++ [] := by
    simp [commonInput, tup, selfDelim, List.append_assoc]
  rw [hInput, hs [unary lam] rfl]

/-- The original readout codes travel unchanged through realification. -/
theorem inputReadout_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) = wireList C.outW := by
  obtain ⟨target, hTarget, ht⟩ := inputTarget_polytime
  obtain ⟨readout, hReadout, hr⟩ := TupleFieldEmitter.extractField_polytime 2
  refine ⟨readout ∘ target, hReadout.comp hTarget, fun lam C => ?_⟩
  have hCode : C.encode = tup [unary C.n, encCirc C.circ] ++ selfDelim (wireList C.outW) ++ [] := by
    simp [TargetCircuit.encode, tup, List.append_assoc]
  change readout (target (commonInput lam C)) = _
  rw [ht lam C, hCode, hr [unary C.n, encCirc C.circ] rfl]

/-- Read and terminate the input circuit width. -/
theorem inputWidth_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) = encNat C.n := by
  obtain ⟨target, hTarget, ht⟩ := inputTarget_polytime
  obtain ⟨width, hWidth, hw⟩ := TupleFieldEmitter.extractField_polytime 0
  let close := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hClose : PolyTimeComputable close := StringTransducers.rewriteBits_polytime _ _ _
  refine ⟨close ∘ (width ∘ target), hClose.comp (hWidth.comp hTarget), fun lam C => ?_⟩
  have hCode : C.encode = tup [] ++ selfDelim (unary C.n) ++ tup [encCirc C.circ, wireList C.outW] := by
    rfl
  change close (width (target (commonInput lam C))) = _
  rw [ht lam C, hCode, hw [] rfl]
  simp [close, StringTransducers.rewriteBits, encNat, unary]

/-- The exact published target encoding is a polynomial-time result once a precision
encoder and a serializer for the real compiler word are supplied. This construction
routes the dynamic width and readout from the original common input. -/
theorem compiledTargetCode_polytime
    (hBits : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (lam : ℕ) (C : TargetCircuit),
      f (commonInput lam C) = encNat (targetTicketBits lam C))
    (hReal : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (lam : ℕ) (C : TargetCircuit),
      f (commonInput lam C) = PhysicalEmitter.encodeWord (compiledTargetWord lam C)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (lam : ℕ) (C : TargetCircuit),
      f (commonInput lam C) = (compiledTargetCircuit lam C).encode := by
  obtain ⟨bits, hBits, hb⟩ := hBits
  obtain ⟨gates, hGates, hg⟩ := NativeCircuitEmitter.compiledTargetGates_polytime_ofRealCode hReal
  obtain ⟨width, hWidth, hw⟩ := inputWidth_polytime
  obtain ⟨readout, hReadout, hr⟩ := inputReadout_polytime
  obtain ⟨finish, hFinish, hs⟩ := DynamicTargetMetadata.wrapCompiledTarget_polytime
  let fields (w : Str) := tup [gates w, readout w]
  let request (w : Str) := width w ++ (bits w ++ fields w)
  have hFields : PolyTimeComputable fields := hGates.tup2 hReadout
  have hRequest : PolyTimeComputable request := hWidth.append (hBits.append hFields)
  refine ⟨finish ∘ request, hFinish.comp hRequest, fun lam C => ?_⟩
  change finish (width (commonInput lam C) ++ (bits (commonInput lam C) ++
    tup [gates (commonInput lam C), readout (commonInput lam C)])) = _
  rw [hw lam C, hb lam C, hg lam C, hr lam C]
  exact hs lam C

end QSampVerif.UniformTargetCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TrapCodeLowWeightBell


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- The affine update of two pads for the physical Bell CNOT is a permutation. -/
def cnotPadEquiv (ι : Type*) : Equiv.Perm (Pad ι × Pad ι) :=
  Function.Involutive.toPerm (fun pq => cnotPadUpdate pq.1 pq.2) (by
    intro pq
    rcases pq with ⟨⟨a,b⟩,⟨x,z⟩⟩
    have h (y : BinaryWord ι) : y + y = 0 :=
      funext fun i => (show ∀ t : ZMod 2, t + t = 0 by decide) (y i)
    simp [cnotPadUpdate, add_assoc, h])

/-- Physical X and Z readout on the two packets after their Bell CNOT. -/
noncomputable def measureXZ {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (φ : BinaryWord ι → BinaryWord ι → Ref → ℂ) (a b : BinaryWord ι) (r : Ref) : ℂ :=
  fourier (fun x t => φ x b t) a r

private theorem cvqcPrivate2_encrypt_scale {ι Ref : Type*} [Fintype ι] (π : Equiv.Perm ι) (p : Pad ι)
    (s : ℂ) (φ : BinaryWord ι → Ref → ℂ) :
    encrypt π p (fun x r => s * φ x r) = fun x r => s * encrypt π p φ x r := by
  funext x r
  simp only [encrypt]
  ring

private theorem cvqcPrivate2_fourier_scale {ι Ref : Type*} [Fintype ι] [DecidableEq ι] (s : ℂ)
    (φ : BinaryWord ι → Ref → ℂ) (x : BinaryWord ι) (r : Ref) :
    fourier (fun y t => s * φ y t) x r = s * fourier φ x r := by
  simp only [fourier, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Both Bell records are kept. Their Pauli labels translate exactly the two consumed
pads while preserving every reference amplitude up to the product of unit phases. -/
theorem measureXZ_translateKeys {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) (p q e f : Pad ι) (φ : BinaryWord ι → BinaryWord ι → Ref → ℂ)
    (a b : BinaryWord ι) (r : Ref) :
    measureXZ (encryptPair (Equiv.refl _) e f (encryptPair π p q φ)) a b r =
      (MeasurementBasis.x.reportPhase e p a * MeasurementBasis.z.reportPhase f q b) *
        measureXZ (encryptPair π (MeasurementBasis.x.translateKey e p)
          (MeasurementBasis.z.translateKey f q) φ) a b r := by
  let q' := MeasurementBasis.z.translateKey f q
  let p' := MeasurementBasis.x.translateKey e p
  let z₁ := MeasurementBasis.x.reportPhase e p a
  let z₂ := MeasurementBasis.z.reportPhase f q b
  let ξ := fun x t => encrypt (Equiv.refl _) f (encrypt π q (φ x)) b t
  let η := fun x t => encrypt π q' (φ x) b t
  have hNested : (fun x t => encryptPair (Equiv.refl _) e f (encryptPair π p q φ) x b t) =
      encrypt (Equiv.refl _) e (encrypt π p ξ) := by
    funext x t
    simp only [ξ, encrypt, encryptPair, rawZIndex, sign_add, Equiv.coe_refl, Function.comp_id]
    ring
  have hZ : ξ = fun x t => z₂ * η x t := by
    funext x t
    exact MeasurementBasis.z.amplitude_translateKey π f q (φ x) b t
  have hX : fourier (encrypt (Equiv.refl _) e (encrypt π p η)) a r =
      z₁ * fourier (encrypt π p' η) a r :=
    MeasurementBasis.x.amplitude_translateKey π e p η a r
  have hFlat : encrypt π p' η = fun x t => encryptPair π p' q' φ x b t := by
    funext x t
    simp only [η, encrypt, encryptPair, sign_add]
    ring
  unfold measureXZ
  rw [hNested, hZ, cvqcPrivate2_encrypt_scale, cvqcPrivate2_encrypt_scale, cvqcPrivate2_fourier_scale, hX, hFlat]
  ring

/-- Match the two actual decoders to the corrected raw Bell record. -/
noncomputable def decodeXZ (v : ℕ) (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v))
    (raw : Report v × Report v) : Option (Bool × Bool) :=
  decodeBoth (MeasurementBasis.x.decode v π p) (MeasurementBasis.z.decode v π q) raw

private theorem cvqcPrivate2_decodeXZ_correctedBell (v : ℕ) (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v))
    (raw : Report v × Report v) :
    decodeBell v π p q raw =
      decodeXZ v π (cnotPadUpdate p q).1 (cnotPadUpdate p q).2 raw := by
  unfold decodeBell decodeXZ decodeBoth MeasurementBasis.decode
  dsimp only
  cases decodeRawX (strictDecX (Steane.checks v)) π (cnotPadUpdate p q).1 raw.1 <;>
    cases decodeRawZ (strictDecZ (Steane.checks v)) π (cnotPadUpdate p q).2 raw.2 <;> rfl

private theorem cvqcPrivate2_decodeXZ_some (v : ℕ) (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v))
    (raw : Report v × Report v) (b : Bool × Bool) :
    decodeXZ v π p q raw = some b ↔ MeasurementBasis.x.decode v π p raw.1 = some b.1 ∧
      MeasurementBasis.z.decode v π q raw.2 = some b.2 := by
  rcases b with ⟨x,z⟩
  unfold decodeXZ decodeBoth
  cases MeasurementBasis.x.decode v π p raw.1 <;>
    cases MeasurementBasis.z.decode v π q raw.2 <;> simp

private theorem cvqcPrivate2_measureXZ_encoded_zero {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ) (raw : Report v × Report v) (r : Ref)
    (h : decodeXZ v π p q raw = none) :
    measureXZ (encodedPair v π p q ψ) raw.1 raw.2 r = 0 := by
  let ks := cnotPadUpdate p q
  have hk : cnotPadUpdate ks.1 ks.2 = (p,q) := (cnotPadEquiv (Positions v)).symm_apply_apply (p,q)
  let ψ' : Bool × Bool → Ref → ℂ := fun a t => ψ (a.1, xor a.1 a.2) t
  have hDecode : decodeBell v π ks.1 ks.2 raw = none := by rw [cvqcPrivate2_decodeXZ_correctedBell, hk, h]
  have hCircuit : encryptedBell v π ks.1 ks.2 ψ' raw r =
      measureXZ (encodedPair v π p q ψ) raw.1 raw.2 r := by
    unfold encryptedBell measureXZ fourier
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    dsimp only
    rw [homomorphicCNOT_encoded, hk]
    have hx (a b : Bool) : xor a (xor a b) = b := by cases a <;> cases b <;> rfl
    simp only [ψ', hx, encodedPair]
  rw [← hCircuit, encryptedBell_branch, hDecode]

/-- Identity/erasure normal form for the two actual post-CNOT measurements. It keeps both
raw records and the remaining reference and jointly translates the two consumed keys. -/
theorem lowWeightBell_rawDensity {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (raw : Report v × Report v) (b : Bool × Bool) (r s : Ref)
    (he : (MeasurementBasis.x.flipSupport e).card < 3 ^ v)
    (hf : (MeasurementBasis.z.flipSupport f).card < 3 ^ v) :
    let attacked := measureXZ (encryptPair (Equiv.refl _) e f (encodedPair v π p q ψ)) raw.1 raw.2
    let p' := MeasurementBasis.x.translateKey e p
    let q' := MeasurementBasis.z.translateKey f q
    let honest := measureXZ (encodedPair v π p' q' ψ) raw.1 raw.2
    (if decodeXZ v π p q raw = some b then attacked r * star (attacked s) else 0) =
      if (MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f) ∧
        decodeXZ v π p' q' raw = some b then honest r * star (honest s) else 0 := by
  dsimp only
  let p' := MeasurementBasis.x.translateKey e p
  let q' := MeasurementBasis.z.translateKey f q
  let z₁ := MeasurementBasis.x.reportPhase e p raw.1
  let z₂ := MeasurementBasis.z.reportPhase f q raw.2
  let z := z₁ * z₂
  let honest := measureXZ (encodedPair v π p' q' ψ) raw.1 raw.2
  have hU : z * star z = 1 := by
    rw [show z = z₁ * z₂ from rfl, star_mul]
    calc
      _ = (z₁ * star z₁) * (z₂ * star z₂) := by ring
      _ = _ := by rw [MeasurementBasis.x.reportPhase_unit, MeasurementBasis.z.reportPhase_unit, one_mul]
  have hA (t : Ref) : measureXZ (encryptPair (Equiv.refl _) e f (encodedPair v π p q ψ)) raw.1 raw.2 t =
      z * honest t := measureXZ_translateKeys π p q e f (attachTrapsPair (steanePairAmplitude v ψ)) raw.1 raw.2 t
  have hR : (z * honest r) * star (z * honest s) = honest r * star (honest s) := by
    rw [star_mul]
    calc
      _ = (z * star z) * (honest r * star (honest s)) := by ring
      _ = _ := by rw [hU, one_mul]
  rw [hA r, hA s, hR]
  cases h : decodeXZ v π p' q' raw with
  | none =>
    have hz : honest r = 0 := cvqcPrivate2_measureXZ_encoded_zero v π p' q' ψ raw r h
    simp [hz]
  | some t =>
    obtain ⟨hx,hz⟩ := (cvqcPrivate2_decodeXZ_some v π p' q' raw t).mp h
    have hx' := MeasurementBasis.x.decode_lowWeight π e p raw.1 t.1 he hx
    have hz' := MeasurementBasis.z.decode_lowWeight π f q raw.2 t.2 hf hz
    by_cases ex : MeasurementBasis.x.undetectedFlip v π e <;>
      by_cases ez : MeasurementBasis.z.undetectedFlip v π f <;>
      simp [cvqcPrivate2_decodeXZ_some, hx', hz', ex, ez, Prod.ext_iff, honest, p', q']

/-- Translate the two consumed keys in the original pre-CNOT key table. -/
def bellRekeyEquiv {ι : Type*} (e f : Pad ι) : Equiv.Perm (Pad ι × Pad ι) :=
  (cnotPadEquiv ι).trans
    (((MeasurementBasis.x.translateKeyEquiv e).prodCongr (MeasurementBasis.z.translateKeyEquiv f)).trans
      (cnotPadEquiv ι).symm)

private theorem cvqcPrivate2_cnotPadUpdate_bellRekey {ι : Type*} (e f p q : Pad ι) :
    let K := bellRekeyEquiv e f (p,q)
    cnotPadUpdate K.1 K.2 =
      (MeasurementBasis.x.translateKey e (cnotPadUpdate p q).1,
       MeasurementBasis.z.translateKey f (cnotPadUpdate p q).2) := by
  change (cnotPadEquiv ι) ((cnotPadEquiv ι).symm
      (MeasurementBasis.x.translateKey e (cnotPadUpdate p q).1,
       MeasurementBasis.z.translateKey f (cnotPadUpdate p q).2)) = _
  exact Equiv.apply_symm_apply _ _

private theorem cvqcPrivate2_encryptedBell_eq_postCnot {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (raw : Report v × Report v) (r : Ref) :
    encryptedBell v π p q ψ raw r =
      measureXZ (encodedPair v π (cnotPadUpdate p q).1 (cnotPadUpdate p q).2
        (fun ij t => ψ (ij.1, xor ij.1 ij.2) t)) raw.1 raw.2 r := by
  unfold encryptedBell measureXZ fourier
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  rw [homomorphicCNOT_encoded]
  rfl

/-- Actual physical encrypted Bell branch when fixed Pauli errors occur just before
the two prescribed measurements. -/
noncomputable def attackedEncryptedBell {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (raw : Report v × Report v) (r : Ref) : ℂ :=
  measureXZ (encryptPair (Equiv.refl _) e f (cnot (encodedPair v π p q ψ))) raw.1 raw.2 r

/-- Exact attacked Bell branch, including both raw records, with the translated
pre-CNOT pads and the original decoded logical result. Applies in particular to
Hadamard teleportation with the third ciphertext in the reference. -/
theorem attackedEncryptedBell_rawDensity {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (raw : Report v × Report v) (b : Bool × Bool) (r s : Ref)
    (he : (MeasurementBasis.x.flipSupport e).card < 3 ^ v)
    (hf : (MeasurementBasis.z.flipSupport f).card < 3 ^ v) :
    (if decodeBell v π p q raw = some b then attackedEncryptedBell v π p q e f ψ raw r *
      star (attackedEncryptedBell v π p q e f ψ raw s) else 0) =
    let K := bellRekeyEquiv e f (p,q)
    if (MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f) ∧
      decodeBell v π K.1 K.2 raw = some b then
        encryptedBell v π K.1 K.2 ψ raw r * star (encryptedBell v π K.1 K.2 ψ raw s) else 0 := by
  dsimp only
  have hc : cnot (encodedPair v π p q ψ) =
      encodedPair v π (cnotPadUpdate p q).1 (cnotPadUpdate p q).2 (fun ij t => ψ (ij.1, xor ij.1 ij.2) t) := by
    funext a b t
    exact homomorphicCNOT_encoded v π p q ψ a b t
  unfold attackedEncryptedBell
  rw [hc, cvqcPrivate2_decodeXZ_correctedBell, cvqcPrivate2_decodeXZ_correctedBell,
    cvqcPrivate2_encryptedBell_eq_postCnot, cvqcPrivate2_encryptedBell_eq_postCnot, cvqcPrivate2_cnotPadUpdate_bellRekey]
  exact lowWeightBell_rawDensity v π _ _ e f _ raw b r s he hf

-- Both ciphertext errors are expressed in the output coordinates of the physical CNOT.
/-- Before selecting records, the attacked physical Bell circuit equals the honest one
under the two translated consumed keys, with an explicit unit phase. -/
theorem attackedEncryptedBell_translateKeys {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (p q e f : Pad (Positions v))
    (ψ : Bool × Bool → Ref → ℂ) (raw : Report v × Report v) (r : Ref) :
    let K := bellRekeyEquiv e f (p,q)
    let keys := cnotPadUpdate p q
    attackedEncryptedBell v π p q e f ψ raw r =
      (MeasurementBasis.x.reportPhase e keys.1 raw.1 *
       MeasurementBasis.z.reportPhase f keys.2 raw.2) * encryptedBell v π K.1 K.2 ψ raw r := by
  dsimp only
  have hc : cnot (encodedPair v π p q ψ) =
      encodedPair v π (cnotPadUpdate p q).1 (cnotPadUpdate p q).2 (fun ij t => ψ (ij.1, xor ij.1 ij.2) t) := by
    funext a b t
    exact homomorphicCNOT_encoded v π p q ψ a b t
  unfold attackedEncryptedBell
  rw [hc, cvqcPrivate2_encryptedBell_eq_postCnot, cvqcPrivate2_cnotPadUpdate_bellRekey]
  exact measureXZ_translateKeys π _ _ e f _ raw.1 raw.2 r

/-- Retaining an originally accepted report is incompatible with a
checked trap hit under either of the exact translated Bell keys. -/
theorem decodeBell_translate_trap_zero (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Pad (Positions v)) (raw : Report v × Report v) (b : Bool × Bool)
    (h : decodeBell v π p q raw = some b)
    (hTrap : ¬ (MeasurementBasis.x.flipSupport e).map π.symm.toEmbedding ⊆ MeasurementBasis.x.unchecked ∨
      ¬ (MeasurementBasis.z.flipSupport f).map π.symm.toEmbedding ⊆ MeasurementBasis.z.unchecked) :
    let K := bellRekeyEquiv e f (p,q)
    decodeBell v π K.1 K.2 raw = none := by
  rw [cvqcPrivate2_decodeXZ_correctedBell,cvqcPrivate2_decodeXZ_some] at h
  dsimp only
  rw [cvqcPrivate2_decodeXZ_correctedBell,cvqcPrivate2_cnotPadUpdate_bellRekey]
  cases hTrap with
  | inl hx =>
    have hz := MeasurementBasis.x.decode_translate_trap_zero π e (cnotPadUpdate p q).1 raw.1 b.1 h.1 hx
    simp only [decodeXZ,decodeBoth,hz]
  | inr hz =>
    have hx := MeasurementBasis.z.decode_translate_trap_zero π f (cnotPadUpdate p q).2 raw.2 b.2 h.2 hz
    unfold decodeXZ decodeBoth
    rw [hx]
    cases MeasurementBasis.x.decode v π (MeasurementBasis.x.translateKey e (cnotPadUpdate p q).1) raw.1 <;> rfl

/-- Low-weight checks preserve the honest Bell label whenever they accept. Their joint
decision depends only on the fixed physical flips and the common permutation. -/
theorem decodeBell_lowWeight_rekey (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Pad (Positions v)) (raw : Report v × Report v) (b : Bool × Bool)
    (he : (MeasurementBasis.x.flipSupport e).card < 3 ^ v)
    (hf : (MeasurementBasis.z.flipSupport f).card < 3 ^ v)
    (h : decodeBell v π (bellRekeyEquiv e f (p,q)).1 (bellRekeyEquiv e f (p,q)).2 raw = some b) :
    decodeBell v π p q raw =
      if MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f then some b else none := by
  rw [cvqcPrivate2_decodeXZ_correctedBell, cvqcPrivate2_cnotPadUpdate_bellRekey, cvqcPrivate2_decodeXZ_some] at h
  have hx := MeasurementBasis.x.decode_lowWeight π e (cnotPadUpdate p q).1 raw.1 b.1 he h.1
  have hz := MeasurementBasis.z.decode_lowWeight π f (cnotPadUpdate p q).2 raw.2 b.2 hf h.2
  rw [cvqcPrivate2_decodeXZ_correctedBell]
  unfold decodeXZ decodeBoth
  rw [hx, hz]
  by_cases hd₁ : MeasurementBasis.x.undetectedFlip v π e <;>
    by_cases hd₂ : MeasurementBasis.z.undetectedFlip v π f <;> simp [hd₁, hd₂]

/-- Mark the live part of a complete encrypted Bell record. -/
noncomputable def checkedBellDensity {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (raw : Report v × Report v) (b : Bool × Bool)
    (F : Ref → ℂ) (r s : Ref) : ℂ :=
  if decodeBell v π p q raw = some b then F r * star (F s) else 0

private theorem cvqcPrivate2_sum_rekey_if {A M : Type*} [Fintype A] [AddCommMonoid M]
    (f g : A → M) (e : Equiv.Perm A) (pass : Prop) [Decidable pass]
    (h : ∀ a, f a = if pass then g (e a) else 0) :
    (∑ a, f a) = if pass then ∑ a, g a else 0 := by
  by_cases hp : pass
  · simp only [h, hp, if_true]
    exact Equiv.sum_comp e g
  · simp [h, hp]

/-- The paired consumed pads can be averaged away without changing any public raw
record, any accepted logical controls, or the retained output density. -/
theorem sumAttackedEncryptedBell_rawDensity {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (e f : Pad (Positions v)) (ψ : Bool × Bool → Ref → ℂ)
    (raw : Report v × Report v) (b : Bool × Bool) (r s : Ref)
    (he : (MeasurementBasis.x.flipSupport e).card < 3 ^ v)
    (hf : (MeasurementBasis.z.flipSupport f).card < 3 ^ v) :
    let I := padComponents (Positions v)
    (∑ w : ((Report v × Report v) × (Report v × Report v)),
      let p := I w.1
      let q := I w.2
      checkedBellDensity v π p q raw b (attackedEncryptedBell v π p q e f ψ raw) r s) =
    if MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f then
      ∑ w : ((Report v × Report v) × (Report v × Report v)),
        let p := I w.1
        let q := I w.2
        checkedBellDensity v π p q raw b (encryptedBell v π p q ψ raw) r s
    else 0 := by
  dsimp only
  let I := padComponents (Positions v)
  let P := I.prodCongr I
  let J := bellRekeyEquiv e f
  let z (pq : Pad (Positions v) × Pad (Positions v)) :=
    checkedBellDensity v π pq.1 pq.2 raw b (encryptedBell v π pq.1 pq.2 ψ raw) r s
  let Ok := MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f
  have h (pq : Pad (Positions v) × Pad (Positions v)) :
      checkedBellDensity v π pq.1 pq.2 raw b (attackedEncryptedBell v π pq.1 pq.2 e f ψ raw) r s =
      if Ok then z (J pq) else 0 := by
    dsimp only [z, checkedBellDensity]
    rw [attackedEncryptedBell_rawDensity v π pq.1 pq.2 e f ψ raw b r s he hf]
    by_cases h : Ok <;> simp only [J, Prod.eta, Ok, h, true_and, false_and, if_true, if_false]
  let g (w : (Report v × Report v) × (Report v × Report v)) := z (P w)
  let e' := P.trans (J.trans P.symm)
  have hCompose (w : (Report v × Report v) × (Report v × Report v)) :
      g (e' w) = z (J (P w)) := by
    simp only [g, e', Equiv.trans_apply, Equiv.apply_symm_apply]
  let F (w : (Report v × Report v) × (Report v × Report v)) :=
    checkedBellDensity v π (I w.1) (I w.2) raw b (attackedEncryptedBell v π (I w.1) (I w.2) e f ψ raw) r s
  have hp (w) : F w = if Ok then g (e' w) else 0 := by
    rw [hCompose]
    exact h (P w)
  have hs := cvqcPrivate2_sum_rekey_if F g e' Ok hp
  by_cases hdet : Ok
  · rw [if_pos hdet] at hs
    rw [if_pos (show MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f from hdet)]
    exact hs
  · rw [if_neg hdet] at hs
    rw [if_neg (show ¬(MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f) from hdet)]
    exact hs

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TrapCodeLowWeightParallelBell


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open PauliBinary
open scoped Matrix Classical

private noncomputable def cvqcPrivate3_basisLabel (k l : BellLabel) (_ : Unit) : ℂ :=
  if l = k then 1 else 0

private def cvqcPrivate3_physicalPairBeforeCnot {v : ℕ} (e f : Pad (Positions v)) (x z : Report v) : BellRecord v :=
  (x + e.x, (z + f.x) + (x + e.x))

private noncomputable def cvqcPrivate3_bellFaultCoefficient {v : ℕ} (e f : Pad (Positions v))
    (raw : BellRecord v) (a : Report v) : ℂ :=
  plusTrapScale (Positions v) * sign (raw.1 ⬝ᵥ a) *
    sign ((e.z ⬝ᵥ (a + e.x)) + (f.z ⬝ᵥ (raw.2 + f.x)))

/-- Literal product of the decoder's disjoint physical Bell circuits, with the fixed
Pauli history immediately before the prescribed X and Z measurements. -/
noncomputable def attackedBellPairs {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (r : Ref) : ℂ :=
  ∑ a : Fin n → Report v, (∏ i, cvqcPrivate3_bellFaultCoefficient (e i) (f i) (raw i) (a i)) *
    encodeBellPairs v n π p q ψ (fun i => cvqcPrivate3_physicalPairBeforeCnot (e i) (f i) (a i) (raw i).2) r

/-- Read the actual simultaneous disjoint Bell CNOTs and measured Pauli
rows on any physical input pair bank. -/
noncomputable def readAttackedBellPairBank {Ref : Type*} (v n : ℕ) (e f : Fin n → Pad (Positions v))
    (Φ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) : ℂ :=
  ∑ a : Fin n → Report v, (∏ i, cvqcPrivate3_bellFaultCoefficient (e i) (f i) (raw i) (a i)) *
    Φ (fun i => cvqcPrivate3_physicalPairBeforeCnot (e i) (f i) (a i) (raw i).2) r

theorem readAttackedBellPairBank_encoded {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (r : Ref) :
    readAttackedBellPairBank v n e f (encodeBellPairs v n π p q ψ) raw r =
      attackedBellPairs v n π p q e f ψ raw r := rfl

/-- Apply the incoming data-control Pauli before the native simultaneous
Bell CNOTs. Every other Bell input and arbitrary reference stays put. -/
noncomputable def bellPairBankDataFault {Ref : Type*} (v n : ℕ) (d : Fin n → Pad (Positions v))
    (Φ : (Fin n → BellRecord v) → Ref → ℂ) (a : Fin n → BellRecord v) (r : Ref) : ℂ :=
  (∏ i, sign ((d i).z ⬝ᵥ ((a i).1 + (d i).x))) *
    Φ (fun i => ((a i).1 + (d i).x,(a i).2)) r

private theorem cvqcPrivate3_bell_bank_binary_cancel {v : ℕ} (x : Report v) : x+x = 0 := by
  funext u
  exact (by decide : ∀ b : ZMod 2, b+b=0) (x u)

private theorem cvqcPrivate3_bellDataFault_word {v : ℕ} (d e f : Pad (Positions v)) (a z : Report v) :
    ((cvqcPrivate3_physicalPairBeforeCnot e f a z).1+d.x,(cvqcPrivate3_physicalPairBeforeCnot e f a z).2) =
      cvqcPrivate3_physicalPairBeforeCnot ⟨e.x+d.x,e.z+d.z⟩ ⟨f.x+d.x,f.z⟩ a z := by
  unfold cvqcPrivate3_physicalPairBeforeCnot
  refine Prod.ext (add_assoc _ _ _) ?_
  change z+f.x+(a+e.x) = z+(f.x+d.x)+(a+(e.x+d.x))
  calc
    _ = z+f.x+(a+e.x)+(d.x+d.x) := by rw [cvqcPrivate3_bell_bank_binary_cancel,add_zero]
    _ = _ := by abel

private theorem cvqcPrivate3_bellDataFault_phase {v : ℕ} (d e f : Pad (Positions v)) (raw : BellRecord v) (a : Report v) :
    cvqcPrivate3_bellFaultCoefficient e f raw a * sign (d.z ⬝ᵥ ((cvqcPrivate3_physicalPairBeforeCnot e f a raw.2).1+d.x)) =
      sign (e.z ⬝ᵥ d.x + f.z ⬝ᵥ d.x) *
        cvqcPrivate3_bellFaultCoefficient ⟨e.x+d.x,e.z+d.z⟩ ⟨f.x+d.x,f.z⟩ raw a := by
  unfold cvqcPrivate3_bellFaultCoefficient cvqcPrivate3_physicalPairBeforeCnot
  dsimp only
  calc
    _ = (plusTrapScale (Positions v) * sign (raw.1 ⬝ᵥ a)) *
        (sign ((e.z ⬝ᵥ (a+e.x)) + (f.z ⬝ᵥ (raw.2+f.x)) + (d.z ⬝ᵥ (a+e.x+d.x)))) := by
      simp only [sign_add]
      ring
    _ = (plusTrapScale (Positions v) * sign (raw.1 ⬝ᵥ a)) *
        sign ((e.z ⬝ᵥ d.x + f.z ⬝ᵥ d.x) +
          ((e.z+d.z) ⬝ᵥ (a+(e.x+d.x)) + f.z ⬝ᵥ (raw.2+(f.x+d.x)))) := by
      congr 1
      apply congrArg sign
      simp only [dotProduct_add,add_dotProduct]
      have h (x : ZMod 2) : x+x=0 := by decide +revert
      let E := e.z ⬝ᵥ d.x
      let F := f.z ⬝ᵥ d.x
      have ha : E+E+(F+F)=0 := by rw [h,h,add_zero]
      calc
        _ = _ + (E+E+(F+F)) := by rw [ha,add_zero]
        _ = _ := by unfold E F; abel
    _ = _ := by simp only [sign_add]; ring

/-- Propagate an arbitrary incoming data-control Pauli through the
actual disjoint Bell networks. The effective X/Z decoder history has
exactly the two prescribed translated masks, up to a scalar sign. -/
theorem readAttackedBellPairBank_dataFault {Ref : Type*} (v n : ℕ)
    (d e f : Fin n → Pad (Positions v)) (Φ : (Fin n → BellRecord v) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (r : Ref) :
    let E i : Pad (Positions v) := ⟨(e i).x+(d i).x,(e i).z+(d i).z⟩
    let F i : Pad (Positions v) := ⟨(f i).x+(d i).x,(f i).z⟩
    readAttackedBellPairBank v n e f (bellPairBankDataFault v n d Φ) raw r =
      (∏ i, sign ((e i).z ⬝ᵥ (d i).x + (f i).z ⬝ᵥ (d i).x)) * readAttackedBellPairBank v n E F Φ raw r := by
  dsimp only
  unfold readAttackedBellPairBank bellPairBankDataFault
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc,← Finset.prod_mul_distrib]
  have hWord : (fun i => ((cvqcPrivate3_physicalPairBeforeCnot (e i) (f i) (a i) (raw i).2).1 + (d i).x,
      (cvqcPrivate3_physicalPairBeforeCnot (e i) (f i) (a i) (raw i).2).2)) =
      fun i => cvqcPrivate3_physicalPairBeforeCnot ⟨(e i).x+(d i).x,(e i).z+(d i).z⟩ ⟨(f i).x+(d i).x,(f i).z⟩ (a i) (raw i).2 :=
    funext fun i => cvqcPrivate3_bellDataFault_word (d i) (e i) (f i) (a i) (raw i).2
  simp only [cvqcPrivate3_bellDataFault_phase,hWord,Finset.prod_mul_distrib,mul_assoc]

private theorem cvqcPrivate3_attackedEncryptedBell_kernel (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Pad (Positions v)) (raw : BellRecord v) (l : BellLabel) :
    attackedEncryptedBell v π p q e f (cvqcPrivate3_basisLabel l) raw () =
      ∑ a : Report v, let ab := cvqcPrivate3_physicalPairBeforeCnot e f a raw.2
        cvqcPrivate3_bellFaultCoefficient e f raw a * encodedPairKernel v π p q ab.1 ab.2 l := by
  have h (a b : Report v) :
      encodedPair v π p q (cvqcPrivate3_basisLabel l) a b () = encodedPairKernel v π p q a b l := by
    rw [encodedPair_as_kernel]
    simp only [cvqcPrivate3_basisLabel, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [attackedEncryptedBell, measureXZ, fourier, encryptPair, rawZIndex, Equiv.coe_refl,
    Function.comp_id, cnot, h, cvqcPrivate3_bellFaultCoefficient, cvqcPrivate3_physicalPairBeforeCnot, Finset.mul_sum, mul_assoc]

private theorem cvqcPrivate3_attackedBellPairs_factor {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (r : Ref) :
    attackedBellPairs v n π p q e f ψ raw r =
      ∑ l : Fin n → BellLabel,
        (∏ i, attackedEncryptedBell v π (p i) (q i) (e i) (f i) (cvqcPrivate3_basisLabel (l i)) (raw i) ()) * ψ l r := by
  simp only [attackedBellPairs, encodeBellPairs, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp only [cvqcPrivate3_attackedEncryptedBell_kernel]
  rw [Fintype.prod_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib, mul_assoc]

private def cvqcPrivate3_zeroPad {ι : Type*} : Pad ι := ⟨0, 0⟩

private theorem cvqcPrivate3_bell_zero (v : ℕ) (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v))
    (raw : BellRecord v) (l : BellLabel) :
    attackedEncryptedBell v π p q cvqcPrivate3_zeroPad cvqcPrivate3_zeroPad (cvqcPrivate3_basisLabel l) raw () =
      encryptedBell v π p q (cvqcPrivate3_basisLabel l) raw () := by
  simp only [attackedEncryptedBell, encryptedBell, measureXZ, fourier, encryptPair,
    rawZIndex, cvqcPrivate3_zeroPad, Equiv.coe_refl, Function.comp_id, add_zero,
    zero_dotProduct, PauliBinary.sign_zero, one_mul]
  rfl

private theorem cvqcPrivate3_attackedBellPairs_zero {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (r : Ref) :
    attackedBellPairs v n π p q (fun _ => cvqcPrivate3_zeroPad) (fun _ => cvqcPrivate3_zeroPad) ψ raw r =
      measureRawPairs v n (encodeBellPairs v n π p q ψ) raw r := by
  simp only [attackedBellPairs, measureRawPairs, cvqcPrivate3_bellFaultCoefficient, cvqcPrivate3_physicalPairBeforeCnot,
    cvqcPrivate3_zeroPad, zero_dotProduct, add_zero, PauliBinary.sign_zero, mul_one]
  rfl

/-- The affine rekeying of the measured data/first-endpoint pad table in each Bell circuit. -/
def rekeyBellPairTable {ι : Type*} {n : ℕ} (e f : Fin n → Pad ι) :
    Equiv.Perm (Fin n → Pad ι × Pad ι) :=
  Equiv.piCongrRight (fun i => bellRekeyEquiv (e i) (f i))

/-- All local low-weight checks are determined by the fixed Pauli history and permutation. -/
def bellPairHistoryPasses (v n : ℕ) (π : Equiv.Perm (Positions v)) (e f : Fin n → Pad (Positions v)) : Prop :=
  ∀ i : Fin n, MeasurementBasis.x.undetectedFlip v π (e i) ∧ MeasurementBasis.z.undetectedFlip v π (f i)

/-- The actual accepted simultaneous Bell row is zero at an arbitrary
weight whenever one of its translated physical flips hits a checked trap. -/
theorem attackedBellPairs_accepted_trap_zero {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (b : Fin n → BellLabel)
    (h : decodeBellPairs v n π p q raw = some b) (i : Fin n)
    (hTrap : ¬ (MeasurementBasis.x.flipSupport (e i)).map π.symm.toEmbedding ⊆ MeasurementBasis.x.unchecked ∨
      ¬ (MeasurementBasis.z.flipSupport (f i)).map π.symm.toEmbedding ⊆ MeasurementBasis.z.unchecked) :
    attackedBellPairs v n π p q e f ψ raw = 0 := by
  have hPair := (decodeBellPairs_eq_some v n π p q raw b).1 h i
  have hZero := decodeBell_translate_trap_zero v π (p i) (q i) (e i) (f i) (raw i) (b i) hPair hTrap
  dsimp only at hZero
  funext r
  rw [cvqcPrivate3_attackedBellPairs_factor]
  apply Finset.sum_eq_zero
  intro a _
  have hFactor : attackedEncryptedBell v π (p i) (q i) (e i) (f i) (cvqcPrivate3_basisLabel (a i)) (raw i) () = 0 := by
    rw [attackedEncryptedBell_translateKeys,encryptedBell_branch,hZero]
    simp
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hFactor,zero_mul]

/-- Multi-Bell normal form with all original raw records retained. A tableau of local
key translations is enough for the entire nonadaptive decoder Bell layer. -/
theorem attackedBellPairs_rawDensity {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (b : Fin n → BellLabel) (r s : Ref)
    (he : ∀ i, (MeasurementBasis.x.flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, (MeasurementBasis.z.flipSupport (f i)).card < 3 ^ v) :
    let K := rekeyBellPairTable e f (fun j => (p j,q j))
    let A := attackedBellPairs v n π p q e f ψ raw
    let H := measureRawPairs v n (encodeBellPairs v n π (fun j => (K j).1) (fun j => (K j).2) ψ) raw
    (if decodeBellPairs v n π p q raw = some b then A r * star (A s) else 0) =
      if bellPairHistoryPasses v n π e f ∧
        decodeBellPairs v n π (fun j => (K j).1) (fun j => (K j).2) raw = some b then H r * star (H s) else 0 := by
  dsimp only
  let K := rekeyBellPairTable e f (fun j => (p j,q j))
  let P : Fin n → Pad (Positions v) := fun j => (K j).1
  let Q : Fin n → Pad (Positions v) := fun j => (K j).2
  let H := measureRawPairs v n (encodeBellPairs v n π P Q ψ) raw
  let B (i : Fin n) :=
    MeasurementBasis.x.reportPhase (e i) (cnotPadUpdate (p i) (q i)).1 (raw i).1 *
    MeasurementBasis.z.reportPhase (f i) (cnotPadUpdate (p i) (q i)).2 (raw i).2
  let z := ∏ i, B i
  have hz : z * star z = 1 := by
    have hu (i : Fin n) : B i * star (B i) = 1 := by
      dsimp only [B]
      rw [star_mul]
      rw [show ∀ (a b : ℂ), a * b * (star b * star a) = (a * star a) * (b * star b) by intro a b; ring,
        MeasurementBasis.reportPhase_unit, MeasurementBasis.reportPhase_unit, one_mul]
    simp only [z, star_prod, ← Finset.prod_mul_distrib, hu, Finset.prod_const_one]
  have hA (t : Ref) : attackedBellPairs v n π p q e f ψ raw t = z * H t := by
    have hh (i : Fin n) (l : BellLabel) :
        attackedEncryptedBell v π (p i) (q i) (e i) (f i) (cvqcPrivate3_basisLabel l) (raw i) () =
        B i * encryptedBell v π (P i) (Q i) (cvqcPrivate3_basisLabel l) (raw i) () :=
      attackedEncryptedBell_translateKeys v π (p i) (q i) (e i) (f i) (cvqcPrivate3_basisLabel l) (raw i) ()
    simp only [cvqcPrivate3_attackedBellPairs_factor, hh, H, ← cvqcPrivate3_attackedBellPairs_zero v n π P Q ψ raw t,
      cvqcPrivate3_bell_zero, z, Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]
  have hR : (z * H r) * star (z * H s) = H r * star (H s) := by
    rw [star_mul]
    calc
      _ = (z * star z) * (H r * star (H s)) := by ring
      _ = _ := by rw [hz, one_mul]
  rw [hA r, hA s, hR]
  cases hd : decodeBellPairs v n π P Q raw with
  | none =>
    have hr : H r = 0 := measureRawPairs_reject_zero v n π P Q ψ raw r hd
    simp [hr, P, Q] at *
  | some c =>
    have hc := (decodeBellPairs_eq_some v n π P Q raw c).1 hd
    have hnorm (i : Fin n) : decodeBell v π (p i) (q i) (raw i) =
        if MeasurementBasis.x.undetectedFlip v π (e i) ∧
          MeasurementBasis.z.undetectedFlip v π (f i) then some (c i) else none :=
      decodeBell_lowWeight_rekey v π (p i) (q i) (e i) (f i) (raw i) (c i) (he i) (hf i) (hc i)
    have hd' : decodeBellPairs v n π p q raw = some b ↔ bellPairHistoryPasses v n π e f ∧ c = b := by
      rw [decodeBellPairs_eq_some]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · intro i
          have hi := h i
          rw [hnorm] at hi
          split at hi
          · assumption
          · cases hi
        · funext i
          have hi := h i
          rw [hnorm] at hi
          split at hi
          · exact Option.some.inj hi
          · cases hi
      · rintro ⟨h, rfl⟩ i
        rw [hnorm, if_pos (h i)]
    have hh : (if decodeBellPairs v n π p q raw = some b then H r * star (H s) else 0) =
        if bellPairHistoryPasses v n π e f ∧ c = b then H r * star (H s) else 0 :=
      if_congr hd' rfl rfl
    rw [hh]
    by_cases ht : bellPairHistoryPasses v n π e f ∧ c = b <;>
      simp [ht, P, Q, H, K]


private abbrev cvqcPrivate3_PairPadCoordinates (v : ℕ) := (Report v × Report v) × (Report v × Report v)

private def cvqcPrivate3_tablePads (v n : ℕ) :
    (Fin n → cvqcPrivate3_PairPadCoordinates v) ≃ (Fin n → Pad (Positions v) × Pad (Positions v)) :=
  Equiv.piCongrRight fun _ => (padComponents (Positions v)).prodCongr (padComponents (Positions v))

/-- The native many-Bell measurement layer can average all consumed pads while retaining
every raw record, each accepted logical label and the arbitrary reference density. -/
theorem sumAttackedBellPairs_rawDensity {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (e f : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (b : Fin n → BellLabel) (r s : Ref)
    (he : ∀ i, (MeasurementBasis.x.flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, (MeasurementBasis.z.flipSupport (f i)).card < 3 ^ v) :
    (∑ C : Fin n → cvqcPrivate3_PairPadCoordinates v,
      let K := cvqcPrivate3_tablePads v n C
      let p i := (K i).1
      let q i := (K i).2
      let A := attackedBellPairs v n π p q e f ψ raw
      if decodeBellPairs v n π p q raw = some b then A r * star (A s) else 0) =
    if bellPairHistoryPasses v n π e f then
      ∑ C : Fin n → cvqcPrivate3_PairPadCoordinates v,
        let K := cvqcPrivate3_tablePads v n C
        let p i := (K i).1
        let q i := (K i).2
        let H := measureRawPairs v n (encodeBellPairs v n π p q ψ) raw
        if decodeBellPairs v n π p q raw = some b then H r * star (H s) else 0
    else 0 := by
  let E := cvqcPrivate3_tablePads v n
  let K := rekeyBellPairTable e f
  let e' := E.trans (K.trans E.symm)
  let F (C : Fin n → cvqcPrivate3_PairPadCoordinates v) :=
    let p i := (E C i).1
    let q i := (E C i).2
    let H := measureRawPairs v n (encodeBellPairs v n π p q ψ) raw
    if decodeBellPairs v n π p q raw = some b then H r * star (H s) else 0
  have hE (C : Fin n → cvqcPrivate3_PairPadCoordinates v) : E (e' C) = K (E C) := by
    simp only [e', Equiv.trans_apply, Equiv.apply_symm_apply]
  have h (C : Fin n → cvqcPrivate3_PairPadCoordinates v) :
      (let p i := (E C i).1
       let q i := (E C i).2
       let A := attackedBellPairs v n π p q e f ψ raw
       if decodeBellPairs v n π p q raw = some b then A r * star (A s) else 0) =
      if bellPairHistoryPasses v n π e f then F (e' C) else 0 := by
    have hr := attackedBellPairs_rawDensity v n π (fun i => (E C i).1) (fun i => (E C i).2)
      e f ψ raw b r s he hf
    by_cases hp : bellPairHistoryPasses v n π e f
    · simpa only [F, hE, K, hp, true_and, if_true, Prod.eta] using hr
    · simpa only [hp, false_and, if_false] using hr
  dsimp only
  by_cases hp : bellPairHistoryPasses v n π e f
  · rw [if_pos hp]
    calc
      _ = ∑ C, F (e' C) := Finset.sum_congr rfl (fun C _ => (h C).trans (if_pos hp))
      _ = _ := Equiv.sum_comp e' F
  · rw [if_neg hp]
    exact Finset.sum_eq_zero (fun C _ => (h C).trans (if_neg hp))

end QSampVerif.TrapCode

end


