-- Prove2me | solution 1 for MerkleROM.VerifierLowerBound.communication_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:14:44.374925+00:00
-- url     : https://prove2.me/submissions/5dd488e0-48d7-4285-8cff-ecd8a7c10324

import Definitions.hex_18.hex_29.Def_MerkleROM_VerifierLowerBound_protocol
import Definitions.hex_1a.hex_ee.Def_MerkleROM_VerifierLowerBound_product

set_option autoImplicit false
noncomputable section

namespace CBAux
open MerkleROM.VerifierLowerBound

variable {theta lam n m : ℕ}

lemma encode_len (qs : List (Bits theta)) (budget : ℕ) :
    (encodeQueries qs budget).length = max (qs.length * (theta + 1) + 1) budget := by
  unfold encodeQueries
  simp only [List.length_append, List.length_replicate, List.length_flatMap, List.length_cons,
    List.length_ofFn, List.length_singleton, List.map_const', List.sum_replicate, smul_eq_mul, List.length_nil]
  omega

lemma bits_eq (st st' : ProtocolState theta lam n) (h : st'.messages = st.messages) :
    bitsSent st' = bitsSent st := by
  simp only [bitsSent, h]

lemma bits_app (st st' : ProtocolState theta lam n) (msg : StringBits)
    (h : st'.messages = st.messages ++ [msg]) :
    bitsSent st' = bitsSent st + msg.length := by
  simp only [bitsSent, h, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

lemma union_card (W : Fin n → Table (Bits theta) (Bits lam)) (T : Table (Bits theta) (Bits lam))
    (ch : Finset (Fin n)) (k : ℕ) (hW : ∀ i, (W i).length ≤ k) :
    (unionResidual W T ch).card ≤ ch.card * k := by
  unfold unionResidual
  have hb := Finset.card_biUnion_le (s := ch)
    (t := fun i => MerkleROM.VerifierLowerBound.residual (W i) T)
  refine hb.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ k fun i _ => ?_).trans (by simp)
  unfold MerkleROM.VerifierLowerBound.residual tableDomain
  refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
  calc _ ≤ ((W i).map Prod.fst).length := by convert List.toFinset_card_le ((W i).map Prod.fst)
    _ ≤ k := by simpa using hW i

lemma rounds_bound (S : Scheme theta lam n m) (k p : ℕ) (x : Bits n)
    (o : HonestOutput n m) (W : Fin n → Table (Bits theta) (Bits lam))
    (R : Bits theta → Bits lam) (hk : 1 ≤ k) (ht : 1 ≤ theta) (hW : ∀ i, (W i).length ≤ k) :
    ∀ fuel round (st : ProtocolState theta lam n),
      bitsSent (protocolRounds S k p x o W R fuel round st) + lam ≤
        (3*k*theta)^fuel * (bitsSent st + lam)
  | 0, round, st => by simp [protocolRounds]
  | fuel+1, round, st => by
    have hC : 1 ≤ 3*k*theta := by nlinarith
    have hpow : 1 ≤ (3*k*theta)^(fuel+1) := Nat.one_le_pow _ _ (by omega)
    have hbase : bitsSent st + lam ≤ (3*k*theta)^(fuel+1) * (bitsSent st + lam) :=
      Nat.le_mul_of_pos_left _ (by omega)
    simp only [protocolRounds]
    split
    · rw [bits_eq st _ rfl]; exact hbase
    · rw [bits_eq st _ rfl]; exact hbase
    · set T := (harden S k p o.commitment st.table R).table with hT
      set ch := greedyDisjoint S k o.commitment W T with hch
      set msg := encodeQueries (unionResidual W T ch).toList (2 * k * theta * (bitsSent st + lam))
        with hmsg
      have hlen : ¬ ch.card ≥ bitsSent st + lam →
          msg.length ≤ 2 * k * theta * (bitsSent st + lam) := by
        intro hc
        rw [hmsg, encode_len, Finset.length_toList]
        refine max_le ?_ le_rfl
        have hu := union_card W T ch k hW
        have h2 : (unionResidual W T ch).card * (theta + 1) ≤ ch.card * k * (2 * theta) :=
          Nat.mul_le_mul hu (by omega)
        have h3 : 2 * k * theta * (ch.card + 1) ≤ 2 * k * theta * (bitsSent st + lam) :=
          Nat.mul_le_mul_left _ (by omega)
        have h4 : 1 ≤ 2 * k * theta := by nlinarith
        nlinarith
      have hstep : ¬ ch.card ≥ bitsSent st + lam →
          bitsSent st + msg.length + lam ≤ (3 * k * theta) * (bitsSent st + lam) := by
        intro hc
        have := hlen hc
        have h5 : bitsSent st + lam ≤ k * theta * (bitsSent st + lam) :=
          Nat.le_mul_of_pos_left _ (by nlinarith)
        nlinarith
      split_ifs with h1 h2 h3
      · rw [bits_eq st _ rfl]; exact hbase
      · rw [bits_app st _ msg rfl]
        exact (hstep h1).trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
      · rw [bits_app st _ msg rfl]
        exact (hstep h1).trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
      · split
        · rw [bits_app st _ msg rfl]
          exact (hstep h1).trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
        · refine (rounds_bound S k p x o W R hk ht hW fuel (round+1) _).trans ?_
          rw [bits_app st _ msg rfl, pow_succ, mul_assoc ((3*k*theta)^fuel)]
          exact Nat.mul_le_mul_left _ (hstep h1)

theorem main_cb (S : Scheme theta lam n m) (Q k : ℕ) (hS : QueryBounds S Q k)
    (htheta : 0 < theta) (x : Bits n)
    (a : Tree (Bits theta) (Bits lam) (HonestOutput n m)) (R : Bits theta → Bits lam) :
    bitsSent (protocolRun S Q k x a R) ≤ (3*k*theta)^k*(m+lam) := by
  have hW : ∀ i, (honestTables S x (a.run R) R i).length ≤ k := fun i => hS.2 _ _ _ _ R
  unfold protocolRun
  simp only []
  split_ifs with h
  · simp [bitsSent]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [protocolRounds, bitsSent]
    · refine le_trans (Nat.le_add_right _ lam) ((rounds_bound S k (Q + 2*k*n + n^3) x (a.run R)
        (honestTables S x (a.run R) R) R hk htheta hW k 1 _).trans (le_of_eq ?_))
      simp [bitsSent]

end CBAux

open MerkleROM.VerifierLowerBound in
theorem solution {theta lam n m : ℕ}
    (S : Scheme theta lam n m) (Q k : ℕ) (hS : QueryBounds S Q k)
    (htheta : 0 < theta) (hlam : 0 < lam) (x : Bits n)
    (a : Tree (Bits theta) (Bits lam) (HonestOutput n m))
    (ha : a ∈ (S.commit x).support) (R : Bits theta → Bits lam) :
    bitsSent (protocolRun S Q k x a R) ≤ (3*k*theta)^k*(m+lam) :=
  CBAux.main_cb S Q k hS htheta x a R

