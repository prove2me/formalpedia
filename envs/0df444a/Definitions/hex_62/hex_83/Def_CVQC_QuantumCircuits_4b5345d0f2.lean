-- Prove2me | Definitions.hex_62.hex_83.Def_CVQC_QuantumCircuits_4b5345d0f2
-- name    : CVQC_QuantumCircuits_4b5345d0f2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:50:53.694567+00:00
-- url     : https://prove2.me/theorems/62831ce4-adf2-57dd-9c10-2a7d7003086a
-- title:
--   Four Original Roster Clean Average
-- statement:
--   - **Four Original Roster Clean Average.** An entering product of clear graph leaves with assigned physical faults forms the original live Four frontier.
--   - **Four Original Roster Root Reference.** The last Four chart contains one surviving word at each original roster job, with its own physical width.
--   - **Four Original Roster Clean Mass.** All original complete Four histories together spend at most the entering clear weight times the one shared ciphertext reference. The count includes the complete raw path and every hidden Pauli label.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeFourOriginalRosterCleanAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterCleanAverage.lean), [Lem_QSampVerif_NativeFourOriginalRosterRootReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterRootReference.lean), [Lem_QSampVerif_NativeFourOriginalRosterCleanMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterCleanMass.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalRosterCleanAverage.lean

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

import Definitions.hex_31.hex_95.Def_CVQC_Cryptography_9ae98a2153
import Definitions.hex_8a.hex_15.Def_CVQC_QuantumCircuits_0cae396bcb
import Definitions.hex_88.hex_c7.Def_CVQC_Authentication_ddfefb2b0b
import Definitions.hex_51.hex_cd.Def_CVQC_QuantumCircuits_6600a8c027


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalRosterCleanAverage


set_option autoImplicit false
set_option maxHeartbeats 2550000
set_option maxRecDepth 10400
set_option cleanup.letToHave false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Classical Matrix

private abbrev cvqcPrivate1_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate1_Key (n : ℕ) := cvqcPrivate1_Word n × cvqcPrivate1_Word n
private abbrev cvqcPrivate1_Order (d : ℕ) := fourTreeNodeOrder d
private abbrev cvqcPrivate1_W {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) := 3*fourOriginalRosterWidth d width k

variable {jobs d ambient : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
    {V : ∀ j, AddSubgroup (cvqcPrivate1_Word (width j))} {s : Fin jobs → ℂ}

/-- An entering product of clear graph leaves with assigned physical
faults forms the original live Four frontier. -/
noncomputable def fourOriginalRosterEnteringClear
    (columns : ∀ j : Fin jobs, Fin (4^d) → cvqcPrivate1_Word (width j) → ℂ)
    (fault : Fin jobs → Fin (4^d) → Bool)
    (hClean : ∀ j l, fault j l = false → ∃ c : ℂ,
      mixedSingleWalsh (publicFrameSplit (pattern j)) (columns j l) = fun x => cssAmplitudes (V j) (s j) x * c) :
    FourOriginalRosterClear d width pattern V s 0 :=
  fun j => ⟨fun l => columns j l.val,fun l => fault j l.val,fun l => hClean j l.val⟩

theorem fourOriginalRosterEnteringClear_support
    (columns : ∀ j : Fin jobs, Fin (4^d) → cvqcPrivate1_Word (width j) → ℂ)
    (fault : Fin jobs → Fin (4^d) → Bool)
    (hClean : ∀ j l, fault j l = false → ∃ c : ℂ,
      mixedSingleWalsh (publicFrameSplit (pattern j)) (columns j l) = fun x => cssAmplitudes (V j) (s j) x * c)
    (j : Fin jobs) :
    (fourOriginalRosterEnteringClear columns fault hClean j).SupportBound (fault j) := by
  intro l hl
  let i : Fin (4^d) := l.val
  have hTime : (fourTreeNodeOrder d).take (fourOriginalRosterProgress d 0 j) = [] := by
    simp [fourOriginalRosterProgress]
  change 2^fourOriginalLeafHeight ((fourTreeNodeOrder d).take (fourOriginalRosterProgress d 0 j)) i ≤
    (originalFourIntervalFaults (fault j) i.val
      (fourOriginalLeafHeight ((fourTreeNodeOrder d).take (fourOriginalRosterProgress d 0 j)) i)).card
  rw [hTime]
  change 1 ≤ (originalFourIntervalFaults (fault j) l.val.val 0).card
  exact Finset.card_pos.mpr ⟨l.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,le_rfl,by simp⟩⟩

private def cvqcPrivate1_extendPauli {N : ℕ} (q : ∀ i : Fin N, cvqcPrivate1_Key (cvqcPrivate1_W d width i.val)) (k : ℕ) : cvqcPrivate1_Key (cvqcPrivate1_W d width k) :=
  if hk : k < N then q ⟨k,hk⟩ else 0

/-- The uniform original leaf-pad average through a fixed full raw
Four path is an average over the original kept root pads. The same
bounded clear coefficient works for all kept keys and linear later
readouts once the ciphertext continuation is fixed. -/
theorem nativeFourOriginalRosterLeafAverage_cleanDensity {S A : Type*}
    [Fintype S] [DecidableEq S] [AddCommMonoid A] [Module ℂ A]
    (aux : S → ℂ) (hs : ∀ j, s j ≠ 0)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate1_Word (cvqcPrivate1_W d width k)) (ready : ℕ → Bool)
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0) (fault : Fin jobs → Fin (4^d) → Bool)
    (hF : ∀ j, (F j).SupportBound (fault j)) (hLow : ∀ j, (Finset.univ.filter fun i => fault j i = true).card < 2^d)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1)
    (readout : (∀ j, cvqcPrivate1_Key (width j)) → Matrix (Qubits ambient) (Qubits ambient) ℂ →ₗ[ℂ] A) :
    let N := jobs*(cvqcPrivate1_Order d).length
    let m := cvqcPrivate1_W d width
    let accept := fourOriginalRosterAccept (d := d) V ready
    let Leaves := ∀ j, Fin (4^d) → cvqcPrivate1_Key (width j)
    let Roots := ∀ j, cvqcPrivate1_Key (width j)
    let book := fourOriginalRosterKeyEquiv d width pattern
    let clearRoot (root : Roots) := (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux
    let Q := ∀ i : Fin N, cvqcPrivate1_Key (m i.val)
    let outer (q : Q) := (fourOriginalRosterFramedHistory step msg raw select G F (cvqcPrivate1_extendPauli q) N (fun _ => 0)).1
    let κ (q : Q) := fourOriginalRosterAcceptedClearWeight ready F q
    (∀ q, 0 ≤ κ q ∧ κ q ≤ F.weight) ∧
      (Fintype.card Leaves : ℂ)⁻¹ • (∑ p : Leaves,
        readout (book p).1 (nativePacketPhysicalSuffix m step msg raw select accept 0 N
          (fourOriginalRosterMeasuredEquiv width (book p).2) (amplitudeDensity (G *ᵥ F.padded (fun j l => p j l.val) aux)))) =
      (Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots, ∑ q : Q,
        (κ q : ℂ) • readout root (amplitudeDensity (outer q *ᵥ clearRoot root))) := by
  intro N m accept Leaves Roots book clearRoot Q outer κ
  obtain ⟨hWeight,hDensity⟩ := nativeFourOriginalRosterFixedRawPath_cleanDensity_allRoots aux hs step msg raw select
    ready G F fault hF hLow hUnit
  let Tape := FutureUseMasks m 0 N
  let value (root : Roots) (key : Tape) := nativePacketPhysicalSuffix m step msg raw select accept 0 N key
    (amplitudeDensity (G *ᵥ F.padded (fourOriginalRosterKeySuffix pattern (fun _ j _ => root j) 0 N key) aux))
  refine ⟨hWeight,?_⟩
  calc
    _ = (Fintype.card Leaves : ℂ)⁻¹ • (∑ p : Leaves, readout (book p).1
        (value (book p).1 (fourOriginalRosterMeasuredEquiv width (book p).2))) := by
      apply congrArg ((Fintype.card Leaves : ℂ)⁻¹ • ·)
      refine Finset.sum_congr rfl (fun p _ => ?_)
      have hKey :
          fourOriginalRosterKeySuffix pattern (fun _ j _ => (book p).1 j) 0 N
            (fourOriginalRosterMeasuredEquiv width (book p).2) = fun j l => p j l.val := by
        rw [fourOriginalRosterMeasuredEquiv_apply]
        exact (fourOriginalRosterKeySuffix_replay width pattern p 0 N (Nat.zero_add N)).trans
          (fourOriginalRosterReplayKeys_zero width pattern p)
      unfold value
      rw [hKey]
    _ = (Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots,
        (Fintype.card Tape : ℂ)⁻¹ • (∑ tape : Tape, readout root (value root tape))) :=
      fourOriginalRosterLeafPads_average width pattern (fun root tape => readout root (value root tape))
    _ = _ := by
      apply congrArg ((Fintype.card Roots : ℂ)⁻¹ • ·)
      refine Finset.sum_congr rfl (fun root _ => ?_)
      rw [← map_sum,← map_smul]
      have hTerm : (Fintype.card Tape : ℂ)⁻¹ • (∑ tape : Tape, value root tape) =
          ∑ q : Q, (κ q : ℂ) • amplitudeDensity (outer q *ᵥ clearRoot root) := hDensity root
      rw [hTerm,map_sum]
      simp only [map_smul]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalRosterRootReference


set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 10300
set_option cleanup.letToHave false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate2_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate2_Key (n : ℕ) := cvqcPrivate2_Word n × cvqcPrivate2_Word n
private abbrev cvqcPrivate2_N (d jobs : ℕ) := jobs*(fourTreeNodeOrder d).length

private theorem cvqcPrivate2_padEntry_mean {n : ℕ} (ψ : cvqcPrivate2_Word n → ℂ) (hUnit : vectorWeight ψ = 1) (u v : cvqcPrivate2_Word n) :
    (Fintype.card (cvqcPrivate2_Key n) : ℂ)⁻¹ *
      ∑ p : cvqcPrivate2_Key n, amplitudeDensity (wordPadMatrix p *ᵥ ψ) u v =
      if u = v then (Fintype.card (cvqcPrivate2_Word n) : ℂ)⁻¹ else 0 := by
  let f (x : cvqcPrivate2_Word n) (z : cvqcPrivate2_Word n) := amplitudeDensity (wordPadMatrix (x,z) *ᵥ ψ) u v
  have hSignReal (z : ZMod 2) : star (PauliBinary.sign z) = PauliBinary.sign z := by
    by_cases hz : z = 0 <;> simp [PauliBinary.sign,hz]
  have hPoint (x z : cvqcPrivate2_Word n) : f x z =
      PauliBinary.sign (z ⬝ᵥ (u+v)) * (ψ (u+x) * star (ψ (v+x))) := by
    have hX : x+x = 0 := by funext j; exact CharTwo.add_eq_zero.mpr rfl
    have hAdd : u+x+(v+x) = u+v := by calc
      _ = u+v+(x+x) := by abel
      _ = _ := by rw [hX,add_zero]
    have hSigns : PauliBinary.sign (z ⬝ᵥ (u+x)) * PauliBinary.sign (z ⬝ᵥ (v+x)) =
        PauliBinary.sign (z ⬝ᵥ (u+v)) := by rw [← PauliBinary.sign_add,← dotProduct_add,hAdd]
    simp only [f,amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,wordPadMatrix_apply,star_mul,hSignReal]
    rw [← hSigns]
    ring
  have hSame : u+v = 0 ↔ u = v := by
    constructor
    · intro h
      funext j
      exact CharTwo.add_eq_zero.mp (congrFun h j)
    · rintro rfl
      funext j
      exact CharTwo.add_eq_zero.mpr rfl
  change (Fintype.card (cvqcPrivate2_Word n × cvqcPrivate2_Word n) : ℂ)⁻¹ * (∑ p : cvqcPrivate2_Word n × cvqcPrivate2_Word n, f p.1 p.2) = _
  rw [Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  simp_rw [hPoint,← Finset.sum_mul,sum_sign_pairing,hSame]
  by_cases h : u = v
  · subst v
    have hReindex : (∑ x : cvqcPrivate2_Word n, ψ (u+x) * star (ψ (u+x))) = ∑ x : cvqcPrivate2_Word n, ψ x * star (ψ x) :=
      Equiv.sum_comp (Equiv.addLeft u) (fun x => ψ x * star (ψ x))
    rw [← Finset.mul_sum,hReindex,if_pos rfl]
    have hTrace : (∑ x, ψ x * star (ψ x)) = 1 := by
      simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum]
      change ((vectorWeight ψ : ℝ) : ℂ) = 1
      rw [hUnit,Complex.ofReal_one]
    rw [hTrace,mul_one]
    have hCard : (Fintype.card (cvqcPrivate2_Word n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [if_true,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hCard,mul_one]
  · simp only [if_neg h,zero_mul,Finset.sum_const_zero,mul_zero]

variable {jobs d : ℕ} (width : Fin jobs → ℕ)

private noncomputable def cvqcPrivate2_finalLive (j : Fin jobs) :
    FourOriginalLiveLeaf ((fourTreeNodeOrder d).take (fourOriginalRosterProgress d (cvqcPrivate2_N d jobs) j)) ≃ Unit :=
  (Equiv.cast (congrArg (fun k => FourOriginalLiveLeaf ((fourTreeNodeOrder d).take k))
    (fourOriginalRosterProgress_end d j))).trans (fourOriginalClearTerminalRoot d)

/-- The last Four chart contains one surviving word at each original
roster job, with its own physical width. -/
noncomputable def fourOriginalRosterRootWordsEquiv :
    FourOriginalRosterWords d width (cvqcPrivate2_N d jobs) ≃ (∀ j, cvqcPrivate2_Word (width j)) :=
  Equiv.piCongrRight (fun j => ((Equiv.arrowCongr (cvqcPrivate2_finalLive (d := d) j) (Equiv.refl _)).trans
    (Equiv.funUnique Unit (cvqcPrivate2_Word (width j)))))

/-- A uniform average over the genuine kept original root pads gives
the live maximally mixed reference while retaining the exact outside
density. This also covers the depth-zero and empty rosters. -/
theorem fourOriginalRosterIdealRoots_mean {S : Type*} [Fintype S] [DecidableEq S]
    (pattern : ∀ j, Fin (width j) → Bool) (V : ∀ j, AddSubgroup (cvqcPrivate2_Word (width j))) (s : Fin jobs → ℂ) (aux : S → ℂ)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1) :
    let Roots := ∀ j, cvqcPrivate2_Key (width j)
    let L := FourOriginalRosterWords d width (cvqcPrivate2_N d jobs)
    (Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots, amplitudeDensity
      ((fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux)) =
      liveReference L (amplitudeDensity aux) := by
  intro Roots L
  let E := fourOriginalRosterRootWordsEquiv (d := d) width
  let ψ j := mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))
  let ket (root : Roots) := (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux
  have hKet (root : Roots) (u : L) (r : S) :
      ket root (u,r) = (∏ j : Fin jobs, (wordPadMatrix (root j) *ᵥ ψ j) (E u j)) * aux r := by
    unfold ket FourOriginalRosterClear.padded
    apply congrArg (· * aux r)
    apply Finset.prod_congr rfl
    intro j _
    let e := cvqcPrivate2_finalLive (d := d) j
    change (∏ l, (wordPadMatrix (root j) *ᵥ ψ j) (u j l)) * 1 = _
    rw [mul_one,← e.symm.prod_comp,Fintype.prod_unique]
    rfl
  ext ⟨u,r⟩ ⟨v,z⟩
  let f (j : Fin jobs) (p : cvqcPrivate2_Key (width j)) := amplitudeDensity (wordPadMatrix p *ᵥ ψ j) (E u j) (E v j)
  have hEntry (root : Roots) : amplitudeDensity (ket root) (u,r) (v,z) =
      (∏ j : Fin jobs, f j (root j)) * amplitudeDensity aux r z := by
    simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,hKet,star_mul,f]
    rw [show star (∏ j : Fin jobs, (wordPadMatrix (root j) *ᵥ ψ j) (E v j)) =
      ∏ j : Fin jobs, star ((wordPadMatrix (root j) *ᵥ ψ j) (E v j)) from map_prod (starRingEnd ℂ) _ _,
      Finset.prod_mul_distrib]
    ring
  have hCard : (Fintype.card Roots : ℂ)⁻¹ = ∏ j : Fin jobs, (Fintype.card (cvqcPrivate2_Key (width j)) : ℂ)⁻¹ := by
    change (Fintype.card (∀ j, cvqcPrivate2_Key (width j)) : ℂ)⁻¹ = _
    rw [Fintype.card_pi,Nat.cast_prod,← Finset.prod_inv_distrib]
  have hDim : (Fintype.card L : ℂ)⁻¹ = ∏ j : Fin jobs, (Fintype.card (cvqcPrivate2_Word (width j)) : ℂ)⁻¹ := by
    rw [Fintype.card_congr E,Fintype.card_pi,Nat.cast_prod,← Finset.prod_inv_distrib]
  have hTwirl (j : Fin jobs) : (Fintype.card (cvqcPrivate2_Key (width j)) : ℂ)⁻¹ * (∑ p, f j p) =
      if E u j = E v j then (Fintype.card (cvqcPrivate2_Word (width j)) : ℂ)⁻¹ else 0 :=
    cvqcPrivate2_padEntry_mean (ψ j) (hUnit j) (E u j) (E v j)
  change ((_ : ℂ) • (∑ p : Roots, amplitudeDensity (ket p))) (u,r) (v,z) = _
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,hEntry,← Finset.sum_mul]
  rw [← Fintype.prod_sum f,hCard,← mul_assoc,← Finset.prod_mul_distrib]
  simp only [hTwirl,liveReference,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,hDim]
  by_cases h : u = v
  · subst v
    simp only [if_true,mul_one]
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp (fun hEq : E u = E v => h (E.injective hEq))
    rw [if_neg h,Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj),zero_mul,mul_zero,zero_mul]

/-- The kept-root reference is the exact average born mass after any
fixed outer ciphertext map and the same outside ket. -/
theorem fourOriginalRosterIdealRoots_meanMass {S B : Type*} [Fintype S] [DecidableEq S] [Fintype B]
    (pattern : ∀ j, Fin (width j) → Bool) (V : ∀ j, AddSubgroup (cvqcPrivate2_Word (width j))) (s : Fin jobs → ℂ) (aux : S → ℂ)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1)
    (G : Matrix B (FourOriginalRosterWords d width (cvqcPrivate2_N d jobs) × S) ℂ) :
    let Roots := ∀ j, cvqcPrivate2_Key (width j)
    let L := FourOriginalRosterWords d width (cvqcPrivate2_N d jobs)
    (Fintype.card Roots : ℝ)⁻¹ * (∑ root : Roots, bornWeight (G *ᵥ
      (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux)) =
      refMass (liveReference L (amplitudeDensity aux)) G := by
  intro Roots L
  have h := congrArg (fun ρ => refMass ρ G) (fourOriginalRosterIdealRoots_mean (d := d) width pattern V s aux hUnit)
  change refMass ((Fintype.card Roots : ℂ)⁻¹ • (∑ root : Roots, amplitudeDensity
    ((fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux))) G = _ at h
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,refMass_realScale,refMass_sum] at h
  simpa only [amplitudeDensity,refMass_ket,bornWeight] using h

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalRosterCleanMass


set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 10500
set_option cleanup.letToHave false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Classical Matrix

private abbrev cvqcPrivate3_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate3_Key (n : ℕ) := cvqcPrivate3_Word n × cvqcPrivate3_Word n
private abbrev cvqcPrivate3_N (d jobs : ℕ) := jobs*(fourTreeNodeOrder d).length
private abbrev cvqcPrivate3_W {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) := 3*fourOriginalRosterWidth d width k

variable {jobs d ambient : ℕ} {width : Fin jobs → ℕ} {pattern : ∀ j, Fin (width j) → Bool}
    {V : ∀ j, AddSubgroup (cvqcPrivate3_Word (width j))} {s : Fin jobs → ℂ}

/-- All original complete Four histories together spend at most the
entering clear weight times the one shared ciphertext reference. The
count includes the complete raw path and every hidden Pauli label. -/
theorem nativeFourOriginalRosterCleanMass_le {S : Type*} [Fintype S] [DecidableEq S]
    (aux : S → ℂ) (step : ℕ → RoundStep ambient) (next : Transcript → Str) (initial : Transcript)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → cvqcPrivate3_Word (cvqcPrivate3_W d width k))
    (G : Matrix (Qubits ambient) (FourOriginalRosterWords d width 0 × S) ℂ)
    (F : FourOriginalRosterClear d width pattern V s 0)
    (hUnit : ∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (V j) (s j))) = 1) :
    let R := ∀ i : Fin (cvqcPrivate3_N d jobs), Qubits (step i.val).outW.length
    let Q := ∀ i : Fin (cvqcPrivate3_N d jobs), cvqcPrivate3_Key (cvqcPrivate3_W d width i.val)
    let Roots := ∀ j, cvqcPrivate3_Key (width j)
    let clearRoot (root : Roots) := (fourOriginalRosterIdealRoots d width pattern V s).padded (fun j _ => root j) aux
    let outer (raw : R) (q : Q) :=
      let tr := nativePacketTranscriptFromRows step next initial (fourOriginalRosterRawRow raw)
      (fourOriginalRosterFramedHistory step (fun j => next (tr j)) (fourOriginalRosterRawRow raw)
        (fun j => select j (tr j)) G F (fourOriginalRosterPauliRow q) (cvqcPrivate3_N d jobs) (fun _ => 0)).1
    ∀ gain : R → Q → ℝ, (∀ r q, gain r q ≤ F.weight) →
      (∑ r : R, ∑ q : Q, gain r q *
        ((Fintype.card Roots : ℝ)⁻¹ * ∑ root : Roots, bornWeight (outer r q *ᵥ clearRoot root))) ≤
      F.weight * refMass (liveReference (FourOriginalRosterWords d width 0) (amplitudeDensity aux)) G := by
  intro R Q Roots clearRoot outer gain hGain
  let Ω := amplitudeDensity aux
  let ref (r : R) (q : Q) := refMass (liveReference (FourOriginalRosterWords d width (cvqcPrivate3_N d jobs)) Ω) (outer r q)
  have hMean (r : R) (q : Q) :
      (Fintype.card Roots : ℝ)⁻¹ * (∑ root : Roots, bornWeight (outer r q *ᵥ clearRoot root)) = ref r q :=
    fourOriginalRosterIdealRoots_meanMass width pattern V s aux hUnit (outer r q)
  have hNonneg (r : R) (q : Q) : 0 ≤ ref r q := by
    rw [← hMean]
    unfold bornWeight
    positivity
  simp only [hMean]
  calc
    _ ≤ ∑ r : R, ∑ q : Q, F.weight * ref r q :=
      Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_right (hGain r q) (hNonneg r q)))
    _ = F.weight * (∑ r : R, ∑ q : Q, ref r q) := by simp only [Finset.mul_sum]
    _ = _ := congrArg (F.weight * ·)
      (nativeFourOriginalRosterFramedRows_reference step next initial select G F Ω (cvqcPrivate3_N d jobs) le_rfl)

end QSampVerif.Distillation

end


