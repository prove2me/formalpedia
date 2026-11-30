-- Prove2me | Definitions.hex_9e.hex_c8.Def_KCF_Norm_A
-- name    : KCF_Norm_A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T19:44:44.836084+00:00
-- url     : https://prove2.me/theorems/9ec8bf74-68b4-420c-92c7-96a389cb3e12
-- title:
--   Normalization program: memory layout and representation invariant
-- statement:
--   Memory layout of the polynomial-time normalization algorithm of Lemma 3.2 (ii), the program text of its initialization phase, and the representation invariant $\mathrm{Rep}(t, \sigma)$ relating a state $t$ of the singleton-propagation process to the machine memory (arrays of deleted vertices, list sizes and per-entry deletion flags, and an empty-list flag).
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3, Lemma 3.2 (Normalization), part (ii), p. 8.

import Mathlib
import Definitions.hex_58.hex_f6.Def_KCF_RAM_Lib
import Definitions.hex_ad.hex_c8.Def_KCF_RAM_Top
import Definitions.hex_6b.hex_32.Def_KCF_Enc
import Definitions.hex_e0.hex_8e.Def_KColoringFaster_ListBootstrap_Normalization

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU

variable (I : ListInstance)

noncomputable def LL : ℕ := (encList I).length
noncomputable def iB : ℕ := inBase (LL I)
noncomputable def EE : ℕ := iB I + LL I
noncomputable def σx : ℕ := bitSize (encList I)

theorem offN_mono {v w : ℕ} (h : v ≤ w) : offN I v ≤ offN I w := by
  unfold offN
  have := Finset.sum_le_sum_of_subset (f := fun u => 1 + szN I u) (Finset.range_subset_range.mpr h)
  omega

theorem offN_n : offN I I.n = LL I := (encList_length I).symm

theorem n_le_LL : I.n ≤ LL I := by
  rw [← offN_n]; unfold offN; nlinarith [Nat.zero_le (∑ u ∈ Finset.range I.n, (1 + szN I u))]

theorem entry_lt (v k : ℕ) (hv : v < I.n) (hk : k < szN I v) : offN I v + 1 + k < LL I := by
  have := offN_mono I (show v + 1 ≤ I.n by omega)
  rw [offN_succ, offN_n] at this; omega

theorem LL_le_σ : LL I ≤ σx I := length_le_bitSize _

theorem one_le_LL : 1 ≤ LL I := by unfold LL; rw [encList_eq]; simp

theorem iB_eq : iB I = 16 * LL I + 64 := rfl

/-- Global value bound. -/
noncomputable def Bg : ℕ := 2 ^ (2 * σx I + 20)

theorem lin_le_Bg (c : ℕ) (hc : c ≤ 1000) : c * (σx I + 1) ≤ Bg I := by
  unfold Bg
  have h1 : σx I + 1 ≤ 2 ^ (σx I) := Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * σx I + 20) = 2 ^ σx I * 2 ^ σx I * 2 ^ 20 := by rw [pow_add, two_mul, pow_add]
  have h3 : 1 ≤ 2 ^ σx I := Nat.one_le_two_pow
  rw [h2]; nlinarith

theorem sq_le_Bg (c : ℕ) (hc : c ≤ 1000) : c * ((σx I + 1) * (σx I + 1)) ≤ Bg I := by
  unfold Bg
  have h1 : σx I + 1 ≤ 2 ^ (σx I) := Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * σx I + 20) = 2 ^ σx I * 2 ^ σx I * 2 ^ 20 := by rw [pow_add, two_mul, pow_add]
  rw [h2]
  have : (σx I + 1) * (σx I + 1) ≤ 2 ^ σx I * 2 ^ σx I := Nat.mul_le_mul h1 h1
  nlinarith

theorem natAbs_lt_W {W : ℕ} (z : ℤ) (B : ℕ) (hB : B < 2 ^ W) (h1 : 0 ≤ z) (h2 : z ≤ B) :
    z.natAbs < 2 ^ W := by omega

theorem input_le_Bg (j : ℕ) : ((encList I).getD j 0).natAbs < Bg I := by
  unfold Bg
  rcases Nat.lt_or_ge j (encList I).length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    have h1 := size_le_bitSize_of_mem (encList I) _ (List.getElem_mem h)
    have h2 := Nat.lt_size_self ((encList I)[j]).natAbs
    exact h2.trans_le (Nat.pow_le_pow_right (by norm_num) (by unfold σx; omega))
  · rw [List.getD_eq_default _ _ h]; simp


/-! ## Program -/

def eIN (e : Ex) : Ex := .rd (.add (.v 17) e)
def eOFF (e : Ex) : Ex := .rd (.add (.v 18) e)
def eDEAD (e : Ex) : Ex := .rd (.add (.v 30) e)
def eCNT (e : Ex) : Ex := .rd (.add (.v 31) e)
def eDEL (e : Ex) : Ex := .rd (.add (.v 32) e)
/-- `o + 1 + k` -/
def kIdx : Ex := .add (.add (.v 33) (.c 1)) (.v 23)

def initBody : St := St.seqs [
  .wr (.add (.v 18) (.v 21)) (.v 33),
  .asg 34 (eIN (.v 33)),
  .wr (.add (.v 31) (.v 21)) (.v 34),
  .ite (.v 34) (.c 0) (.asg 25 (.c 1)) .skip,
  .asg 33 (.add (.add (.v 33) (.c 1)) (.v 34))]

def phase0pre : St := St.seqs [
  .asg 20 (.rd (.v 17)),
  .asg 30 (.add (.v 18) (.v 20)),
  .asg 31 (.add (.v 30) (.v 20)),
  .asg 32 (.add (.v 31) (.v 20)),
  .asg 25 (.c 0),
  .asg 33 (.add (.c 1) (.mul (.v 20) (.v 20)))]

def phase0 : St := .seq phase0pre (St.forL 21 (.v 20) initBody)

/-! ## Invariants -/

/-- Fixed registers and the input. -/
def F0 (σ : ℕ → ℤ) : Prop :=
  σ 16 = LL I ∧ σ 17 = iB I ∧ σ 18 = EE I ∧ σ 20 = I.n ∧ σ 30 = EE I + I.n ∧
  σ 31 = EE I + I.n + I.n ∧ σ 32 = EE I + I.n + I.n + I.n ∧
  ∀ j, j < LL I → σ (iB I + j) = (encList I).getD j 0

/-- Base address of the backup region (and of the output buffer). -/
noncomputable def BB : ℕ := EE I + I.n + I.n + I.n + LL I + 16

theorem BB_ge64 : 64 ≤ BB I := by unfold BB EE iB inBase; omega

/-- No backup constraint. -/
def noBk : ℕ → Option ℤ := fun _ => none

/-- The backup region holds the ghost values `bk`. -/
def BKok (bk : ℕ → Option ℤ) (σ : ℕ → ℤ) : Prop := ∀ i z, bk i = some z → σ (BB I + i) = z

/-- Frame: `F0`, the offset table, and the backup region. -/
def Frame (bk : ℕ → Option ℤ) (σ : ℕ → ℤ) : Prop :=
  F0 I σ ∧ (∀ v, v < I.n → σ (EE I + v) = offN I v) ∧ BKok I bk σ

/-- The current list of `v` read through the deletion flags. -/
noncomputable def curSet (σ : ℕ → ℤ) (v : ℕ) : Finset ℕ :=
  ((Finset.range (szN I v)).filter
    (fun k => σ (EE I + I.n + I.n + I.n + (offN I v + 1 + k)) = 0)).image (colN I v)

/-- Representation of a propagation state. -/
def Rep (t : PropState I.n) (σ : ℕ → ℤ) : Prop :=
  (∀ v (hv : v < I.n), σ (EE I + I.n + v) = if (⟨v, hv⟩ : Fin I.n) ∈ t.S then 0 else 1) ∧
  (∀ v (hv : v < I.n), (⟨v, hv⟩ : Fin I.n) ∈ t.S →
    t.L ⟨v, hv⟩ = curSet I σ v ∧ σ (EE I + I.n + I.n + v) = (t.L ⟨v, hv⟩).card) ∧
  σ 25 = (if t.HasEmpty then 1 else 0) ∧
  ∀ v, v < I.n → ∀ k, k < szN I v →
    (σ (EE I + I.n + I.n + I.n + (offN I v + 1 + k)) = 0 ∨
     σ (EE I + I.n + I.n + I.n + (offN I v + 1 + k)) = 1)

end KColoringFaster.ListBootstrap.Norm


