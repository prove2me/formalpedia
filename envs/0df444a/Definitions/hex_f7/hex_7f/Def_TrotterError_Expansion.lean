-- Prove2me | Definitions.hex_f7.hex_7f.Def_TrotterError_Expansion
-- name    : TrotterError_Expansion
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:48.277624+00:00
-- url     : https://prove2.me/theorems/f77f2cad-47fc-5a6f-a48b-db21183548f6
-- title:
--   The conjugation e^{τA_s}⋯e^{τA_1}Be^{−τA_1}⋯e^{−τA_s} and the remainder C(τ) of (47)
-- statement:
--   `conj A B τ` $=e^{\tau A_s}\cdots e^{\tau A_1}Be^{-\tau A_1}\cdots e^{-\tau A_s}$ and `remC p A B τ` is
--   $$\mathscr C(\tau)=\sum_{k=1}^{s}\sum_{\substack{q_1+\dots+q_k=p\\ q_k\ne0}}e^{\tau A_s}\cdots e^{\tau A_{k+1}}\int_0^\tau d\tau_2\,e^{\tau_2A_k}\mathrm{ad}^{q_k}_{A_k}\cdots\mathrm{ad}^{q_1}_{A_1}(B)e^{-\tau_2A_k}\frac{(\tau-\tau_2)^{q_k-1}\tau^{q_1+\dots+q_{k-1}}}{(q_k-1)!\,q_{k-1}!\cdots q_1!}\,e^{-\tau A_{k+1}}\cdots e^{-\tau A_s}.$$
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Theorem 10 (46)-(47), p. 21

import Definitions.hex_a9.hex_6f.Def_TrotterError_Basic

open scoped Matrix.Norms.L2Operator

namespace TrotterError

noncomputable section

/-- The conjugation `e^{τA_s} ⋯ e^{τA_1} B e^{−τA_1} ⋯ e^{−τA_s}` of Theorem 10, p. 21
(`A 0` is the paper's `A_1`). -/
def conj {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ} (A : Fin s → Op ι) (B : Op ι) (τ : ℝ) :
    Op ι :=
  lprod (fun k => eT τ (A k)) * B * rprod (fun k => eT (-τ) (A k))

/-- The remainder `C(τ)` of (47), p. 21:
`C(τ) = Σ_{k=1}^{s} Σ_{q_1+⋯+q_k=p, q_k≠0} e^{τA_s} ⋯ e^{τA_{k+1}}
  · ∫_0^τ dτ_2 e^{τ_2 A_k} ad_{A_k}^{q_k} ⋯ ad_{A_1}^{q_1}(B) e^{−τ_2 A_k}
     · (τ − τ_2)^{q_k − 1} τ^{q_1+⋯+q_{k−1}} / ((q_k − 1)! q_{k−1}! ⋯ q_1!)
  · e^{−τA_{k+1}} ⋯ e^{−τA_s}`.
Here `k : Fin s` is the paper's `k + 1`, `q : Fin (k+1) → ℕ` lists `q_1, …, q_{k+1}`. -/
def remC {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ} (p : ℕ) (A : Fin s → Op ι) (B : Op ι)
    (τ : ℝ) : Op ι :=
  ∑ k : Fin s, ∑ q ∈ (Finset.Nat.antidiagonalTuple (k.val + 1) p).filter
      (fun q => q (Fin.last k.val) ≠ 0),
    ((List.ofFn (fun l : Fin s => eT τ (A l))).drop (k.val + 1)).reverse.prod *
      (∫ τ₂ in (0 : ℝ)..τ,
        (((τ - τ₂) ^ (q (Fin.last k.val) - 1) * τ ^ (∑ j : Fin k.val, q j.castSucc) /
            (((q (Fin.last k.val) - 1).factorial : ℝ) * ∏ j : Fin k.val, ((q j.castSucc).factorial : ℝ)) : ℝ) : ℂ) •
          (eT τ₂ (A k) *
            nestedAd (fun j : Fin (k.val + 1) => A (Fin.castLE k.isLt j)) q B * eT (-τ₂) (A k))) *
      ((List.ofFn (fun l : Fin s => eT (-τ) (A l))).drop (k.val + 1)).prod

end

end TrotterError


