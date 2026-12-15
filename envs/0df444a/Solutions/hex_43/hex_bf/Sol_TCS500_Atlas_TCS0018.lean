-- Prove2me | solution 1 for TCS500.Atlas.TCS0018
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:14:20.845399+00:00
-- url     : https://prove2.me/submissions/fa5c1cff-87e8-4fd1-99ad-92905f19259a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6c.hex_bf.Def_AtlasPrattFactorThreshold
import Theorems.hex_10.hex_98.Thm_TCS500_Atlas_pratt_threshold_binary_certificates
import Theorems.hex_83.hex_5e.Thm_TCS500_Atlas_pratt_threshold_branch_checker_polytime
import Theorems.hex_a8.hex_50.Thm_TCS500_Atlas_bounded_prime_factor_not_in_P

open AtlasPratt AtlasA

/-- More fuel never changes a halting answer. -/
private theorem exec_mono {M : TM} (x : Bits) (o : Nat → Bool) :
    ∀ (fuel : ℕ) (s : Config M) (r : Result), M.exec x o fuel s = some r →
      M.exec x o (fuel + 1) s = some r := by
  intro fuel
  induction fuel with
  | zero => intro s r h; rw [TM.exec] at h; exact absurd h.symm (Option.some_ne_none r)
  | succ n ih =>
    intro s r h
    rw [TM.exec] at h ⊢
    cases hsel : M.table s.q (symbolAt x s.p) (fun i => s.tape i (s.head i)) with
    | one op =>
      rw [hsel] at h
      cases op with
      | halt b => simpa using h
      | step q idir write move emit => dsimp only; exact ih _ _ h
    | two a b =>
      rw [hsel] at h
      by_cases hp : o s.trail.length
      · simp only [hp, if_pos] at h ⊢
        cases b with
        | halt c => simpa using h
        | step q idir write move emit => dsimp only; exact ih _ _ h
      · simp only [hp, Bool.false_eq_true, if_false] at h ⊢
        cases a with
        | halt c => simpa using h
        | step q idir write move emit => dsimp only; exact ih _ _ h

private theorem exec_mono_le {M : TM} (x : Bits) (o : Nat → Bool) {s : Config M} {r : Result}
    {t t' : ℕ} (hle : t ≤ t') (h : M.exec x o t s = some r) : M.exec x o t' s = some r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simpa using h
  | succ m ih => rw [← Nat.add_assoc]; exact exec_mono x o _ _ _ ih

private theorem guess_all (k : Nat) (w : Bits) (size : w.length ≤ k) :
    ∃ ch : Nat → Bool, guess k ch = w := by
  induction k generalizing w with
  | zero => have : w = [] := List.length_eq_zero_iff.mp (by omega); exact ⟨fun _ => false,this.symm⟩
  | succ k ih =>
    cases w with
    | nil => exact ⟨fun _ => false,rfl⟩
    | cons b w =>
      obtain ⟨rest,hr⟩ := ih w (by simpa using size)
      let ch : Nat → Bool
        | 0 => true
        | 1 => b
        | i+2 => rest i
      exact ⟨ch,by simpa [guess,ch] using hr⟩

theorem solution : AtlasA.TCS0018 := by
  have both (side : Bool) : NP (fun x => (threshold x ↔ side = true)) := by
    obtain ⟨M,c,d,steps⟩ := TCS500.Atlas.pratt_threshold_branch_checker_polytime side
    refine ⟨c,d,M,by simp,?_⟩
    intro x
    constructor
    · intro ch
      obtain ⟨r,hr,_⟩ := steps x ch
      exact ⟨_,r,hr,by simp [within],by simp [within]⟩
    · constructor
      · intro correct
        obtain ⟨w,hw,label,ok⟩ := TCS500.Atlas.pratt_threshold_binary_certificates.2.1 x
        have lab := TCS500.Atlas.pratt_threshold_binary_certificates.1 x w label ok
        have eq : label = side := by cases label <;> cases side <;> simp_all
        obtain ⟨ch,g⟩ := guess_all _ w hw
        obtain ⟨r,hr,yes⟩ := steps x ch
        exact ⟨ch,_,r,hr,yes.mpr (by simpa [g,eq] using ok)⟩
      · rintro ⟨ch,t,s,hs,hy⟩
        obtain ⟨r,hr,yes⟩ := steps x ch
        have eq : s = r := by
          rcases le_total t (poly c d x.length) with le | le
          · exact Option.some.inj ((exec_mono_le x ch le hs).symm.trans hr)
          · exact Option.some.inj (hs.symm.trans (exec_mono_le x ch le hr))
        exact TCS500.Atlas.pratt_threshold_binary_certificates.1 x _ side (yes.mp (eq ▸ hy))
  refine ⟨threshold,?_,?_,TCS500.Atlas.bounded_prime_factor_not_in_P⟩
  · simpa using both true
  · change NP (fun x => ¬ threshold x)
    simpa using both false
