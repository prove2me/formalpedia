-- Prove2me | Definitions.hex_26.hex_2c.Def_MLF_Validation
-- name    : MLF_Validation
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:12:07.51011+00:00
-- url     : https://prove2.me/theorems/262c8764-ab3e-54d3-8f16-37b21ac40d15
-- title:
--   Training information and average accuracy on a finite participant set
-- statement:
--   We average uniformly over all binary label assignments to $n$ participants. A predictor depends only on the labels of the training set $T$ if it returns the same prediction for assignments agreeing on $T$. The average accuracy for participant $u$ is the proportion, over all $2^n$ assignments, in which the prediction agrees with the true label. The memorizing predictor returns that label if $u\in T$, and false otherwise.
-- source:
--   追加定式化 MLF02。動機：Pandilova et al. (2026), Participant identity and evaluation leakage in EEG-based emotion recognition, §6.3–6.4, pp.16–19, https://doi.org/10.3389/fninf.2026.1953177 。独立公平な被験者ラベルを用いる有限モデルは今回追加した仕様です。

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open scoped BigOperators
namespace MindUploadLiterature.Validation
def DependsOn {n : ℕ} (T : Finset (Fin n)) (p : (Fin n → Bool) → Bool) : Prop :=
  ∀ y z : Fin n → Bool, (∀ u ∈ T, y u = z u) → p y = p z
noncomputable def Accuracy {n : ℕ} (p : (Fin n → Bool) → Bool) (u : Fin n) : ℝ :=
  (∑ y : Fin n → Bool, if p y = y u then (1 : ℝ) else 0) / (2 : ℝ) ^ n
def Memorize {n : ℕ} (T : Finset (Fin n)) (u : Fin n) (y : Fin n → Bool) : Bool :=
  if u ∈ T then y u else false
end MindUploadLiterature.Validation


