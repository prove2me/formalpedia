-- Prove2me | solution 1 for ssc_d1_hermite_accumulator_bits
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:53.561906+00:00
-- url     : https://prove2.me/submissions/144fe1e6-b61e-4292-a3d0-d0e118f2d89b

import Theorems.hex_c6.hex_ca.Thm_ssc_d1_hermite_partial_sums
import Theorems.hex_7e.hex_46.Thm_ssc_d1_hermite_numeric_envelopes
import Theorems.hex_aa.hex_3a.Thm_ssc_d1_hermite_active_sum


theorem solution {a : ℕ} (b : Ssc.D1.Grid a) (u M p : ℕ)
    (data : ∀ t : Ssc.D1.Grid a, ℕ → ZMod (2^Ssc.D1.nodePrecision u M p t)) :
    let h := (3*M+u-1)/u
    let K := h*u
    let N := 2^(a+1)
    let L := N*K
    let V := p+8*h*2^a+8*M*(a+1)
    let d := (a+1)*N*(L+L*K+K)
    let B := d+(a+1)+K+(a+1)*L+K+V+(2+(a+2)*L)*K
    let sumFor := fun A : Finset (Ssc.D1.Grid a × Fin K) =>
      A.sum (fun x => Ssc.D1.RationalJet.gridTerm b u M p data x.1 x.2.val)
    (∀ A, (sumFor A).den≤2^d ∧ (sumFor A).num.natAbs≤2^B) ∧
      Ssc.D1.RationalJet.recover u M p (Ssc.D1.centeredGridRep b) data =
        Ssc.D1.rationalResidue p (sumFor (Ssc.D1.RationalJet.activeTerms u h)) := by
  let h := (3*M+u-1)/u
  let K := h*u
  let N := 2^(a+1)
  let L := N*K
  let J := L+L*K+K
  let d := (a+1)*N*J
  let V := p+8*h*2^a+8*M*(a+1)
  let v := (2+(a+2)*L)*K
  let B := d+(a+1)+K+(a+1)*L+K+V+v
  let term := fun x : Ssc.D1.Grid a × Fin K => Ssc.D1.RationalJet.gridTerm b u M p data x.1 x.2.val
  refine ⟨?_,ssc_d1_hermite_active_sum b u M p data⟩
  intro A
  let q := A.sum term
  obtain ⟨fd,absQ⟩ := ssc_d1_hermite_partial_sums b u M p data A
  have dBound : N.factorial^J≤2^d := by
    simpa only [pow_one,mul_one] using (ssc_d1_hermite_numeric_envelopes a J 1).1
  obtain ⟨_,size,absNum⟩ := ssc_d1_hermite_numeric_envelopes a L K
  have den : q.den≤2^d := (Nat.le_of_dvd (by positivity : 0<N.factorial^J) fd).trans dBound
  refine ⟨den,?_⟩
  have numNodes : A.card≤N*K := by
    apply (Finset.card_le_univ A).trans_eq
    simp [Fintype.card_prod,ZMod.card,N,K,h]
  have kUpper : K≤2^K := K.lt_two_pow_self.le
  have card : (A.card:ℚ)≤(2:ℚ)^((a+1)+K) := by
    have natBound : A.card≤2^((a+1)+K) := by
      rw [pow_add]
      exact numNodes.trans (Nat.mul_le_mul_left N kUpper)
    exact_mod_cast natBound
  have weight : (N:ℚ)^L=(2:ℚ)^((a+1)*L) := by simp [N,pow_mul]
  have geom : (2+((N:ℚ)+1)^L)^K≤(2:ℚ)^v := by exact_mod_cast size
  have highK : (K:ℚ)≤(2:ℚ)^K := by exact_mod_cast kUpper
  have maxDen : (q.den:ℚ)≤(2:ℚ)^d := by exact_mod_cast den
  change |q| ≤ (A.card:ℚ)*((N:ℚ)^L*((K:ℚ)*(2:ℚ)^V*(2+((N:ℚ)+1)^L)^K)) at absQ
  rw [weight] at absQ
  have magnitude : |q|≤(2:ℚ)^((a+1)+K)*(2:ℚ)^((a+1)*L)*((2:ℚ)^K*(2:ℚ)^V*(2:ℚ)^v) := by
    rw [mul_assoc ((2:ℚ)^((a+1)+K)) _ _]
    apply absQ.trans
    gcongr
  have out : (q.num.natAbs:ℚ)≤(2:ℚ)^B := by
    rw [absNum]
    apply (mul_le_mul magnitude maxDen (Nat.cast_nonneg q.den) (by positivity)).trans_eq
    simp only [←pow_add]
    congr 1
    dsimp [B]
    omega
  exact_mod_cast out
