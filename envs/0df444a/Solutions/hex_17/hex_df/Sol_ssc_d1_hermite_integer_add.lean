-- Prove2me | solution 1 for ssc_d1_hermite_integer_add
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:05.555272+00:00
-- url     : https://prove2.me/submissions/32fcc4c9-9613-4bcd-84f2-480833f3da7c

import Definitions.hex_8c.hex_3f.Def_SscIntegerRecovery
import Theorems.hex_2e.hex_17.Thm_ssc_tm_signed_word_add
import Theorems.hex_17.hex_90.Thm_ssc_d1_hermite_integer_bound
import Mathlib.Tactic.Ring
open Ssc Ssc.D1 Ssc.D1.RationalJet

private theorem decodeSigned (capacity : ℕ) (z : ℤ) (small : z.natAbs≤2^capacity) :
    (z : ZMod (2^(capacity+2))).valMinAbs=z := by
  apply (ZMod.valMinAbs_spec _ _).2
  refine ⟨rfl,?_⟩
  let N : ℕ := 2^capacity
  have smallZ : (z.natAbs : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr small
  have posZ : 0 < (N : ℤ) := by exact_mod_cast (Nat.two_pow_pos capacity)
  have cap : (2^(capacity+2):ℕ)=4*N := by dsimp [N]; rw [pow_add]; ring
  have capZ : ((2^(capacity+2):ℕ):ℤ)=4*(N:ℤ) := by rw [cap]; simp
  change -((2^(capacity+2):ℕ):ℤ)<z*2 ∧ z*2≤((2^(capacity+2):ℕ):ℤ)
  rw [capZ]
  cases z with
  | ofNat v => change (v:ℤ) ≤ (N:ℤ) at smallZ; omega
  | negSucc v => simp only [Int.natAbs_negSucc] at smallZ; omega

theorem solution {a : ℕ} (b : Grid a) (u M p : ℕ) (data : ∀ t : Grid a, ℕ → ZMod (2^nodePrecision u M p t))
    (A : Finset (Grid a × Fin (((3*M+u-1)/u)*u))) (item : Grid a × Fin (((3*M+u-1)/u)*u))
    (fresh : item∉A) (L R : List Symbol) (atPos : ℤ) :
    let w := numeratorBound a u M p+2
    let c := scaled (sharedDen a u M) (gridTerm b u M p data item.1 item.2.val)
    let pairs := residuePairs w c (subtotal b u M p data A)
    let result := addPairs pairs false
    let top := atPos+2*(w:ℤ)
    let last := arithmeticCfg (addRead result.2) ((pairWord result.1).reverse++L) (.sep::R) top
    Segment addMachine atPos top (arithmeticCfg (addRead false) L (pairWord pairs++.sep::R) atPos)
      (3*w) last ∧ Turing.TM0.step addMachine last.1=none ∧
      (bitsValue (result.1.map Prod.snd):ZMod (2^w)).valMinAbs=subtotal b u M p data (insert item A) := by
  let H := numeratorBound a u M p
  let c := scaled (sharedDen a u M) (gridTerm b u M p data item.1 item.2.val)
  have updated : subtotal b u M p data (insert item A)=c+subtotal b u M p data A := by simp [subtotal,c,fresh]
  obtain ⟨run,halt,eq⟩ := ssc_tm_signed_word_add (H+2) c (subtotal b u M p data A) L R atPos
  refine ⟨run,halt,?_⟩
  rw [←updated] at eq
  rw [eq]
  exact decodeSigned H _ (ssc_d1_hermite_integer_bound b u M p data (insert item A))
