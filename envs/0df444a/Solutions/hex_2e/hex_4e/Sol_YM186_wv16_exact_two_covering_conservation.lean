-- Prove2me | solution 1 for YM186.wv16_exact_two_covering_conservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:09:48.248577+00:00
-- url     : https://prove2.me/submissions/ab4c92c5-53d2-4607-a6ec-ac051c4649a2

theorem solution (V : Nat) :
    (4 * V + 8 * V = 12 * V) ∧
    (16 * V = 2 * (8 * V)) ∧
    (32 * V = 4 * (8 * V)) := by
  refine ⟨?_, ?_, ?_⟩
  · induction V with
    | zero => rfl
    | succ k ih =>
      have h4 : 4 * (k + 1) = 4 * k + 4 := rfl
      have h8 : 8 * (k + 1) = 8 * k + 8 := rfl
      have h12 : 12 * (k + 1) = 12 * k + 12 := rfl
      have hassoc : ∀ a b c : Nat, (a + b) + c = a + (b + c) := by
        intro a b c
        induction c with
        | zero => rfl
        | succ m ihm => exact congrArg Nat.succ ihm
      have hcomm4 : ∀ x : Nat, 4 + x = x + 4 := by
        intro x
        induction x with
        | zero => rfl
        | succ m ihm => exact congrArg Nat.succ ihm
      calc
        4 * (k + 1) + 8 * (k + 1) = (4 * k + 4) + (8 * k + 8) := rfl
        _ = ((4 * k + 4) + 8 * k) + 8 := (hassoc (4 * k + 4) (8 * k) 8).symm
        _ = (4 * k + (4 + 8 * k)) + 8 := congrArg (fun z => z + 8) (hassoc (4 * k) 4 (8 * k))
        _ = (4 * k + (8 * k + 4)) + 8 := congrArg (fun z => (4 * k + z) + 8) (hcomm4 (8 * k))
        _ = ((4 * k + 8 * k) + 4) + 8 := congrArg (fun z => z + 8) (hassoc (4 * k) (8 * k) 4).symm
        _ = (4 * k + 8 * k) + 12 := hassoc (4 * k + 8 * k) 4 8
        _ = 12 * k + 12 := congrArg (fun z => z + 12) ih
        _ = 12 * (k + 1) := rfl
  · induction V with
    | zero => rfl
    | succ k ih =>
      calc
        16 * (k + 1) = 16 * k + 16 := rfl
        _ = 2 * (8 * k) + 16 := congrArg (fun z => z + 16) ih
        _ = 2 * (8 * k + 8) := rfl
        _ = 2 * (8 * (k + 1)) := rfl
  · induction V with
    | zero => rfl
    | succ k ih =>
      calc
        32 * (k + 1) = 32 * k + 32 := rfl
        _ = 4 * (8 * k) + 32 := congrArg (fun z => z + 32) ih
        _ = 4 * (8 * k + 8) := rfl
        _ = 4 * (8 * (k + 1)) := rfl
