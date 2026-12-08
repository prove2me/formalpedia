-- Prove2me | solution 1 for AsymptoticMMSCore.abel_summation_by_parts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:46:09.778543+00:00
-- url     : https://prove2.me/submissions/2c1b6d73-3cc1-4b35-8d13-31345a5f0c07

import Definitions.hex_ed.hex_80.Def_AsymptoticMMSCore_94RA75

open AsymptoticMMSCore

theorem solution :
    ∀ (n : Nat) (a : Fin n → Int) (b : Fin (n + 1) → Int),
      sumFin (fun i : Fin n => a i * b i.castSucc) +
      sumFin (fun i : Fin n => prefSum a (i.val + 1) * (b i.succ - b i.castSucc)) =
      prefSum a n * b (Fin.last n) := by
  intro n
  induction n with
  | zero =>
    intro a b
    unfold sumFin prefSum
    simp
  | succ n ih =>
    intro a b
    let a' : Fin n → Int := fun j => a j.castSucc
    let b' : Fin (n + 1) → Int := fun j => b j.castSucc
    have hpref_eq : ∀ k : Nat, k ≤ n → prefSum a' k = prefSum a k := by
      intro k
      induction k with
      | zero => intros; rfl
      | succ k ihk =>
        intro hkn
        have hlt1 : k < n := by omega
        have hlt2 : k < n + 1 := by omega
        unfold prefSum
        simp only [hlt1, hlt2, ↓reduceDIte]
        rw [ihk (by omega)]
        rfl
    have hih := ih a' b'
    unfold sumFin
    dsimp only
    have h1 : sumFin (fun i : Fin n => a i.castSucc * b i.castSucc.castSucc) =
              sumFin (fun i : Fin n => a' i * b' i.castSucc) := rfl
    have h2 : sumFin (fun i : Fin n => prefSum a (i.castSucc.val + 1) *
                (b i.castSucc.succ - b i.castSucc.castSucc)) =
              sumFin (fun i : Fin n => prefSum a' (i.val + 1) * (b' i.succ - b' i.castSucc)) := by
      congr 1; funext i
      have hpeq := (hpref_eq (i.val + 1) i.isLt).symm
      have hval : i.castSucc.val = i.val := rfl
      have hsucc : i.castSucc.succ = i.succ.castSucc := by apply Fin.ext; rfl
      rw [hval, hsucc, hpeq]
    rw [h1, h2]
    have hlast_p : prefSum a (n + 1) = prefSum a n + a (Fin.last n) := by
      change (if hk : n < n + 1 then prefSum a n + a ⟨n, hk⟩ else prefSum a n) = _
      have hlt : n < n + 1 := Nat.lt_succ_self n
      simp only [hlt, ↓reduceDIte]
      rfl
    have hpn_eq : prefSum a' n = prefSum a n := hpref_eq n (Nat.le_refl n)
    have hlast_b : b' (Fin.last n) = b (Fin.last n).castSucc := rfl
    have hlast_s : (Fin.last n).succ = Fin.last (n + 1) := by apply Fin.ext; rfl
    have hlast_v : (Fin.last n).val + 1 = n + 1 := rfl
    rw [hpn_eq, hlast_b] at hih
    rw [hlast_v, hlast_s]
    have hdist : prefSum a (n + 1) * (b (Fin.last (n + 1)) - b (Fin.last n).castSucc) =
        prefSum a (n + 1) * b (Fin.last (n + 1)) - prefSum a (n + 1) * b (Fin.last n).castSucc :=
      Int.mul_sub _ _ _
    have hdist2 : prefSum a (n + 1) * b (Fin.last n).castSucc =
        prefSum a n * b (Fin.last n).castSucc + a (Fin.last n) * b (Fin.last n).castSucc := by
      rw [hlast_p, Int.add_mul]
    rw [hdist, hdist2]
    omega
